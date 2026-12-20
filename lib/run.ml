(* Spec preparation, generation, execution and reports over checked core
   files. Command-line integration is a separate runner sub-step. *)

let invariant fmt =
  Printf.ksprintf (fun message -> invalid_arg ("Run: " ^ message)) fmt

let default_seed = 0L

module Random = struct
  type t = { mutable state : int64 }

  let gamma = 0x9e3779b97f4a7c15L

  (* SplitMix64's finalizer. Every operation has explicit 64-bit wraparound,
     including on hosts whose native integers are 31 bits. *)
  let mix value =
    let open Int64 in
    let value = mul (logxor value (shift_right_logical value 30)) 0xbf58476d1ce4e5b9L in
    let value = mul (logxor value (shift_right_logical value 27)) 0x94d049bb133111ebL in
    logxor value (shift_right_logical value 31)

  let create seed = { state = seed }

  let next random =
    random.state <- Int64.add random.state gamma;
    mix random.state

  let bounded random bound =
    if bound <= 0 then invalid_arg "Run.Random.bounded: non-positive bound";
    let bound = Int64.of_int bound in
    (* Use 63 unsigned bits. Reject the first 2^63 mod bound values, so
       the accepted interval contains a whole number of equally sized bins.
       Computing the remainder this way never needs to represent 2^63. *)
    let threshold = Int64.rem (Int64.succ (Int64.rem Int64.max_int bound)) bound in
    let rec draw () =
      let value = Int64.shift_right_logical (next random) 1 in
      if Int64.compare value threshold < 0 then draw ()
      else Int64.to_int (Int64.rem value bound)
    in
    draw ()

  (* With M = mix and G = gamma, the initial state for spec i, case c is
       M(M(seed + G * (i + 1)) + G * c).
     Specs are zero-based, cases one-based. No mutable master stream is
     consumed, so other cases' lengths and early failures cannot affect it. *)
  let case_seed ~seed ~spec_index ~case_number =
    if spec_index < 0 || case_number <= 0 then
      invalid_arg "Run.Random.case_seed: invalid spec index or case number";
    let open Int64 in
    let spec_seed = mix (add seed (mul gamma (succ (of_int spec_index)))) in
    mix (add spec_seed (mul gamma (of_int case_number)))

  let for_case ~seed ~spec_index ~case_number =
    create (case_seed ~seed ~spec_index ~case_number)

  (* A tagged, length-delimited traversal of the canonical instantiation.
     Do not use host hashing, printed types, discovery rounds or queue ranks.
     Recipe IDs identify retained values within one catalogue lineage. *)
  let instantiation_case_seed ~seed ~spec_index ~case_number (i : Recipe.instantiation) =
    if Recipe.compare_instantiation i Recipe.no_inputs = 0 then
      case_seed ~seed ~spec_index ~case_number
    else begin
      let state = ref (mix (Int64.add seed 0x726563697065L)) in
      let integer n = state := mix (Int64.add !state (Int64.add gamma (Int64.of_int n))) in
      let list f xs = integer (List.length xs); List.iter f xs in
      let string s = integer (String.length s); String.iter (fun c -> integer (Char.code c)) s in
      let rec ty = function
        | Scheme.Num -> integer 0
        | Scheme.String -> integer 1
        | Scheme.Never -> integer 2
        | Scheme.Labels labels -> integer 3; list string labels
        | Scheme.List t -> integer 4; ty t
        | Scheme.Record (fields, Scheme.Closed) -> integer 5; list field fields
        | Scheme.Function (params, result) -> integer 6; list ty params; ty result
        | Scheme.Var _ | Scheme.Record (_, Scheme.Row_var _) ->
            invariant "non-concrete instantiation key"
      and field (name, t) = string name; ty t in
      list (fun (id, t) -> integer id; ty (Recipe.Type.to_scheme t)) (List.sort compare i.types);
      list (fun (id, fields) ->
        integer id;
        list (fun (name, t) -> field (name, Recipe.Type.to_scheme t)) (List.sort compare fields))
        (List.sort compare i.rows);
      list (fun (draw : Recipe.draw) -> integer draw.binding.id; integer (draw.recipe :> int))
        (List.sort (fun (a : Recipe.draw) b -> compare a.binding.id b.binding.id) i.draws);
      case_seed ~seed:!state ~spec_index ~case_number
    end
end

type some_value = {
  var : Core.var;
  ty : Scheme.ty;
  loc : Core.location;
}

type row = {
  id : int;
  name : string option;
  lacks : Ty.Names.t;
}

type prepared_spec = {
  core : Core.spec;
  index : int;
  case_count : int;
  some_values : some_value list;
  type_variables : (int * string) list;
  rows : row list;
}

let prepare_generated ~index (core : Core.spec) some_values =
  let lacks = Spec.row_lacks core in
  let type_variables = ref [] and rows = ref [] in
  let rec collect = function
    | Scheme.Num | Scheme.String | Scheme.Never | Scheme.Labels _ -> ()
    | Scheme.Var id ->
        if not (List.mem_assoc id !type_variables) then begin
          let name =
            match List.assoc_opt id core.type_var_names with
            | Some name -> name
            | None -> invariant "type variable %d has no display name" id
          in
          type_variables := (id, name) :: !type_variables
        end
    | Scheme.List ty -> collect ty
    | Scheme.Record (fields, tail) ->
        List.iter (fun (_, ty) -> collect ty) fields;
        (match tail with
         | Scheme.Closed -> ()
         | Scheme.Row_var id ->
             if not (List.exists (fun row -> row.id = id) !rows) then
               rows := { id; name = List.assoc_opt id core.row_var_names; lacks = lacks id } :: !rows)
    | Scheme.Function _ -> invariant "function type reached the generator"
  in
  List.iter (fun (some : some_value) -> collect some.ty) some_values;
  {
    core;
    index;
    case_count = (if some_values = [] then 1 else 100);
    some_values;
    type_variables = List.rev !type_variables;
    rows = List.rev !rows;
  }

let prepare_spec ~index (core : Core.spec) =
  if index < 0 then invalid_arg "Run.prepare_spec: negative spec index";
  (* Keep the public source gate until complete law obligations/outcomes. *)
  let unsupported feature (loc : Core.location) =
    raise (Diagnostic.Error (Diagnostic.Unsupported_spec_execution {
      feature; position = loc.start_pos })) in
  List.iter (function
    | Core.Every_value (_, _, _, loc) -> unsupported "Law subjects ('every')" loc
    | Core.Some_value (_, ty, loc) when Scheme.contains_function ty ->
        unsupported "Recipe draws ('some' of a function-carrying type)" loc
    | _ -> ()) core.entries;
  let some_values = List.filter_map (function
    | Core.Some_value (var, ty, loc) -> Some { var; ty; loc }
    | _ -> None) core.entries in
  prepare_generated ~index core some_values

module Generator = struct
  (* One allocator belongs to a run, not to the process or an individual
     case. All variable and row-field pools use this same allocator. *)
  type namespaces = { mutable next : int }

  let create_namespaces () = { next = 0 }

  let fresh_namespace namespaces =
    if namespaces.next = max_int then invariant "opaque namespaces exhausted";
    let namespace = namespaces.next in
    namespaces.next <- namespace + 1;
    namespace

  type error = {
    spec_title : string;
    spec_loc : Core.location;
    binding : Core.var;
    some_loc : Core.location;
    ty : Scheme.ty;
    (* Required record fields from the root to the first uninhabited type.
       [] means the some type itself. Lists never make a type uninhabited. *)
    path : string list;
  }

  type t = {
    prepared : prepared_spec;
    random : Random.t;
    namespaces : namespaces;
    variables : (int, int) Hashtbl.t;
    rows : (int, (string * int) list) Hashtbl.t;
  }

  let create ~namespaces ?(seed = default_seed) ?(instantiation = Recipe.no_inputs) ~case_number prepared =
    {
      prepared;
      random = Random.create (Random.instantiation_case_seed
        ~seed ~spec_index:prepared.index ~case_number instantiation);
      namespaces;
      variables = Hashtbl.create 8;
      rows = Hashtbl.create 8;
    }

  let uninhabited_path = Scheme.uninhabited_path

  let variable context id =
    match Hashtbl.find_opt context.variables id with
    | Some namespace -> namespace
    | None ->
        let namespace = fresh_namespace context.namespaces in
        Hashtbl.add context.variables id namespace;
        namespace

  let row context id =
    match Hashtbl.find_opt context.rows id with
    | Some fields -> fields
    | None ->
        let descriptor = List.find (fun row -> row.id = id) context.prepared.rows in
        let count = Random.bounded context.random 3 in
        (* Ascending numeric suffixes, skipping the whole spec's lacks set.
           Only the shape and pools are memoized; values are sampled anew. *)
        let rec fields suffix remaining =
          if remaining = 0 then []
          else
            let name = "extra_" ^ string_of_int suffix in
            if Ty.Names.mem name descriptor.lacks then fields (suffix + 1) remaining
            else
              let namespace = fresh_namespace context.namespaces in
              let rest = fields (suffix + 1) (remaining - 1) in
              (name, namespace) :: rest
        in
        let fields = fields 0 count in
        Hashtbl.add context.rows id fields;
        fields

  let token context namespace =
    Eval.Opaque { namespace; member = Random.bounded context.random 3 }

  let rec value context = function
    | Scheme.Num ->
        let number =
          match Random.bounded context.random 4 with
          | 0 -> Num.of_ints 0 1
          | 1 -> Num.of_ints 1 1
          | 2 -> Num.of_ints (2 + Random.bounded context.random 99) 1
          | _ -> Num.of_ints 1 2
        in
        Eval.Num number
    | Scheme.String ->
        let length = Random.bounded context.random 6 in
        let alphabet = "abc" in
        Eval.String (String.init length (fun _ -> alphabet.[Random.bounded context.random 3]))
    | Scheme.Labels (_ :: _ as labels) ->
        Eval.Label (List.nth labels (Random.bounded context.random (List.length labels)))
    | Scheme.List element ->
        (match uninhabited_path element with
         | Some _ -> Eval.List []
         | None ->
             let length = Random.bounded context.random 6 in
             Eval.List (List.init length (fun _ -> value context element)))
    | Scheme.Record (fields, tail) ->
        let fields =
          List.fold_left
            (fun fields (name, ty) ->
              let item = value context ty in
              Eval.Fields.add name item fields)
            Eval.Fields.empty fields
        in
        let fields =
          match tail with
          | Scheme.Closed -> fields
          | Scheme.Row_var id ->
              let extra = row context id in
              List.fold_left
                (fun fields (name, namespace) ->
                  let item = token context namespace in
                  Eval.Fields.add name item fields)
                fields extra
        in
        Eval.Record fields
    | Scheme.Var id ->
        let namespace = variable context id in
        token context namespace
    | Scheme.Never | Scheme.Labels [] -> invariant "sampling an uninhabited type"
    | Scheme.Function _ -> invariant "function type reached the generator"

  let generate context (some : some_value) =
    match uninhabited_path some.ty with
    | Some path ->
        Error {
          spec_title = context.prepared.core.title;
          spec_loc = context.prepared.core.loc;
          binding = some.var;
          some_loc = some.loc;
          ty = some.ty;
          path;
        }
    | None -> Ok (value context some.ty)
end

type input = {
  var : Core.var;
  loc : Core.location;
  ty : Scheme.ty;
  value : Eval.value;
}

type problem =
  | Ensure_failed of Core.location
  | Generation_error of Generator.error
  | Runtime_error of Diagnostic.error

type failure = {
  case_number : int;
  inputs : input list;
  problem : problem;
}

type outcome = Passed | Failed of failure

type spec_result = {
  spec : Core.spec;
  case_count : int;
  attempted_cases : int;
  completed_cases : int;
  outcome : outcome;
}

type result = {
  seed : int64;
  specs : spec_result list;
}

(* Compile scope operations once per spec. Entry order stays intact, while
   the complete local/lambda lists allow hoisting before the first entry. *)
type execution_entry =
  | Binding of Core.binding
  | Generate of some_value
  | Draw of Core.var * Eval.value
  | Ensure of Core.expr * Core.location

type execution_spec = {
  prepared : prepared_spec;
  entries : execution_entry list;
  locals : Core.var list;
  bindings : Core.binding list;
}

let prepare_execution ?(draws = []) prepared =
  let some_values =
    List.fold_left
      (fun vars (some : some_value) -> Eval.Vars.add some.var.id some vars)
      Eval.Vars.empty prepared.some_values
  in
  let entries =
    List.map
      (function
        | Core.Let (var, value) -> Binding { Core.var; value; is_field = false }
        | Core.Some_value (var, _, _) | Core.Every_value (var, _, _, _) ->
            (match List.assoc_opt var.id draws with
             | Some value -> Draw (var, value)
             | None -> Generate (Eval.Vars.find var.id some_values))
        | Core.Ensure (expr, loc) -> Ensure (expr, loc))
      prepared.core.entries
  in
  let locals = List.filter_map
      (function
        | Binding binding -> Some binding.Core.var
        | Generate some -> Some some.var
        | Draw (var, _) -> Some var
        | Ensure _ -> None)
      entries
  in
  let bindings = List.filter_map (function Binding binding -> Some binding | _ -> None) entries in
  { prepared; entries; locals; bindings }

let run_case ?(instantiation = Recipe.no_inputs) program outer ~namespaces ~seed ~case_number executable =
  let inputs = ref [] in
  let fail problem = Error { case_number; inputs = List.rev !inputs; problem } in
  try
    let env = Eval.Env.allocate outer executable.locals in
    Eval.install_lambdas program env executable.bindings;
    let generator = Generator.create ~namespaces ~seed ~instantiation ~case_number executable.prepared in
    let rec entries = function
      | [] -> Ok (env, List.rev !inputs)
      | Binding binding :: rest ->
          Eval.initialize_binding program env binding;
          entries rest
      | Draw (var, value) :: rest ->
          Eval.Env.initialize env var value;
          entries rest
      | Generate some :: rest ->
          (match Generator.generate generator some with
           | Error error -> fail (Generation_error error)
           | Ok value ->
               Eval.Env.initialize env some.var value;
               inputs := { var = some.var; loc = some.loc; ty = some.ty; value } :: !inputs;
               entries rest)
      | Ensure (expr, loc) :: rest ->
          (match Eval.expr program env expr with
           | Eval.Label "true" -> entries rest
           | Eval.Label "false" -> fail (Ensure_failed loc)
           | _ -> invariant "ensure at %s did not return 'true or 'false"
                    (Position.to_string loc.start_pos))
    in
    entries executable.entries
  with Diagnostic.Error error -> fail (Runtime_error error)

let run_spec program outer ~namespaces ~seed executable =
  let prepared = executable.prepared in
  let result attempted_cases completed_cases outcome =
    { spec = prepared.core; case_count = prepared.case_count; attempted_cases; completed_cases; outcome }
  in
  let rec cases case_number =
    match run_case program outer ~namespaces ~seed ~case_number executable with
    | Ok _ ->
        if case_number = prepared.case_count then result case_number case_number Passed
        else cases (case_number + 1)
    | Error failure -> result case_number (case_number - 1) (Failed failure)
  in
  cases 1

let file ?(seed = default_seed) (core : Core.file) =
  let executables = List.mapi (fun index spec ->
    prepare_execution (prepare_spec ~index spec)) core.specs in
  let program = Eval.prepare core in
  (* This boundary is outside case error handling: a failure here prevents
     every spec from running and retains the evaluator's file-level error. *)
  let instance = Eval.file program in
  let namespaces = Generator.create_namespaces () in
  let specs =
    List.map (run_spec program instance.env ~namespaces ~seed) executables
  in
  { seed; specs }

type source_result = {
  run : result;
  warnings : Diagnostic.warning list;
}

let source ?seed ?(on_warnings = fun _ -> ()) lexbuf =
  let core, lowering_warnings = Lower.file (Parse.parse lexbuf) in
  let checked = Check.file core in
  let warnings = lowering_warnings @ checked.warnings in
  on_warnings warnings;
  let run = file ?seed core in
  { run; warnings }

module Rounds = struct
  type execution = {
    checked : Spec.checked;
    plan : Recipe.plan;
    result : spec_result;
  }
  type round = {
    number : int;
    snapshot : Recipe.t;
    executions : execution list;
    changes : Recipe.changes;
  }
  type result = {
    seed : int64;
    max_depth : int;
    grounding : Recipe.Grounding.result;
    catalogue : Recipe.t;
    rounds : round list;
    deferred : Recipe.successful_batch list;
  }

  module Completed = Set.Make (struct
    type t = int * Recipe.instantiation
    let compare (a, x) (b, y) =
      let c = Int.compare a b in
      if c = 0 then Recipe.compare_instantiation x y else c
  end)

  let execute ?(admit = true) program outer ~namespaces ~seed ~snapshot (checked : Spec.checked) (plan : Recipe.plan) =
    let some_values = List.map (fun ((r : Spec.request), ty) ->
      { var = r.binding; loc = r.loc; ty }) plan.generated in
    let prepared = prepare_generated ~index:checked.index checked.core some_values in
    let draws = List.map (fun (draw : Recipe.draw) ->
      let entry = Option.get (Recipe.find snapshot draw.recipe) in
      draw.binding.id, entry.value) plan.instantiation.draws in
    let executable = prepare_execution ~draws prepared in
    let batch = Recipe.begin_batch ~snapshot ~spec:checked
        ~instantiation:plan.instantiation ~case_count:plan.case_count in
    let result attempted_cases completed_cases outcome =
      { checked; plan; result = { spec = checked.core; case_count = plan.case_count;
                                 attempted_cases; completed_cases; outcome } } in
    let rec cases case_number batch =
      let outcome = run_case ~instantiation:plan.instantiation program outer
          ~namespaces ~seed ~case_number executable in
      let outcome = match outcome with
        | Error failure -> Error failure
        | Ok _ when not admit -> Ok batch
        | Ok (env, inputs) ->
            let values = List.map (fun (var, ty) ->
              var, Recipe.binding_type checked plan.instantiation ty, Eval.Env.find env var)
              checked.bindings in
            let generated = List.map (fun (input : input) ->
              { Recipe.binding = input.var; ty = input.ty; value = input.value }) inputs in
            (try Ok (fst (Recipe.pass_case batch ~inputs:generated ~values))
             with Diagnostic.Error error ->
               Error { case_number; inputs; problem = Runtime_error error }) in
      match outcome with
      | Error failure ->
          ignore (Recipe.fail batch);
          result case_number (case_number - 1) (Failed failure), None
      | Ok _ when case_number = plan.case_count && not admit ->
          result case_number case_number Passed, None
      | Ok batch when case_number = plan.case_count ->
          (match Recipe.finish batch with
           | Ok successful -> result case_number case_number Passed, Some successful
           | Error _ -> invariant "completed instantiation has an unfinished batch")
      | Ok batch -> cases (case_number + 1) batch in
    cases 1 batch

  let validate ~max_depth (core : Core.file) checked =
    if max_depth < 0 then invalid_arg "Run.Rounds.file: negative depth limit";
    if List.length checked <> List.length core.specs
       || not (List.for_all2 (fun (spec : Spec.checked) (index, core) ->
         spec.index = index && spec.core = core) checked (List.mapi (fun i s -> i, s) core.specs)) then
      invalid_arg "Run.Rounds.file: checked metadata does not match the file"

  let run ~seed ~max_depth ~grounding (core : Core.file) checked =
    let program = Eval.prepare core in
    let instance = Eval.file program in
    let namespaces = Generator.create_namespaces () in
    (* Laws first, then source order; never gate consumers on law results. *)
    let ordered = List.stable_sort (fun (a : Spec.checked) b ->
      Bool.compare (a.subjects = []) (b.subjects = [])) checked in
    let rec rounds number snapshot completed deferred history =
      let executions = ref [] and successful = ref [] and completed = ref completed in
      List.iter (fun (spec : Spec.checked) ->
        match Recipe.plan snapshot spec with
        | Recipe.Missing _ | Recipe.Incompatible _ -> ()
        | Recipe.Plans plans ->
            List.iter (fun (plan : Recipe.plan) ->
              let key = spec.index, plan.instantiation in
              if not (Completed.mem key !completed) then begin
                let execution, batch = execute program instance.env
                    ~namespaces ~seed ~snapshot spec plan in
                completed := Completed.add key !completed;
                executions := execution :: !executions;
                Option.iter (fun batch -> successful := batch :: !successful) batch
              end) plans) ordered;
      let catalogue, changes, deferred =
        Recipe.admit ~max_depth snapshot (deferred @ List.rev !successful) in
      let round = { number; snapshot; executions = List.rev !executions; changes } in
      let history = round :: history in
      if changes.added = [] && changes.depths_lowered = [] then
        { seed; max_depth; grounding; catalogue; rounds = List.rev history; deferred }
      else rounds (number + 1) catalogue !completed deferred history in
    let result = rounds 0 Recipe.empty Completed.empty [] [] in
    result, (program, instance, namespaces)

  let file ?(seed = default_seed) ~max_depth core checked =
    validate ~max_depth core checked;
    let grounding = Recipe.Grounding.analyze checked in
    fst (run ~seed ~max_depth ~grounding core checked)
end

module Catalogue = struct
  type outcome = Pass | Fail | Inconclusive
  type subject = { request : Spec.request; recipes : Recipe.id list }
  type obligation = {
    subjects : Recipe.draw list;
    plans : Recipe.plans;
    executions : Rounds.execution list;
  }
  type coverage = {
    subjects : subject list;
    obligations : obligation list;
    unmatched : Recipe.draw list;
    vacuous : bool;
  }
  type assumption = { recipe : Recipe.id; law : int }
  type spec_result = {
    checked : Spec.checked;
    executions : Rounds.execution list;
    plans : Recipe.plans;
    missing : Recipe.plan list;
    coverage : coverage option;
    assumptions : assumption list;
    outcome : outcome;
  }
  type result = {
    admission : Rounds.result;
    final_executions : Rounds.execution list;
    specs : spec_result list;
    warnings : Diagnostic.warning list;
    outcome : outcome;
  }

  let same_execution (plan : Recipe.plan) (execution : Rounds.execution) =
    Recipe.compare_instantiation plan.instantiation execution.plan.instantiation = 0

  let complete (obligation : obligation) = match obligation.plans with
    | Recipe.Plans plans -> List.for_all (fun plan ->
        List.exists (same_execution plan) obligation.executions) plans
    | Recipe.Missing _ | Recipe.Incompatible _ -> false

  let coverage catalogue (spec : Spec.checked) executions =
    let subjects = List.map (fun request ->
      { request; recipes = List.map (fun (entry : Recipe.entry) -> entry.id)
          (Recipe.candidates catalogue spec request) }) spec.subjects in
    let combinations = Recipe.subject_combinations catalogue spec in
    let obligations = List.map (fun subjects ->
      let plans = Recipe.plan ~fixed:subjects catalogue spec in
      let executions = match plans with
        | Recipe.Plans plans -> List.filter (fun execution ->
            List.exists (fun plan -> same_execution plan execution) plans) executions
        | Recipe.Missing _ | Recipe.Incompatible _ -> [] in
      { subjects; plans; executions }) combinations in
    let unmatched = List.concat_map (fun subject ->
      List.filter_map (fun recipe ->
        let draw = { Recipe.binding = subject.request.binding; recipe } in
        if List.exists (fun draws -> List.mem draw draws) combinations then None else Some draw)
        subject.recipes) subjects in
    { subjects; obligations; unmatched;
      vacuous = List.for_all (fun subject -> subject.recipes = []) subjects }

  let unchecked (coverage : coverage) =
    coverage.unmatched @ List.concat_map (fun obligation ->
      if complete obligation then [] else obligation.subjects) coverage.obligations

  let assess checked (admission : Rounds.result) final_executions =
    let executions = List.concat_map (fun (round : Rounds.round) -> round.executions)
        admission.rounds @ final_executions in
    let specs = List.map (fun (spec : Spec.checked) ->
      let executions = List.filter (fun (e : Rounds.execution) -> e.checked.index = spec.index) executions in
      let plans = Recipe.plan admission.catalogue spec in
      let missing = match plans with
        | Recipe.Plans plans -> List.filter (fun plan ->
            not (List.exists (same_execution plan) executions)) plans
        | Recipe.Missing _ | Recipe.Incompatible _ -> [] in
      let coverage = if spec.subjects = [] then None
        else Some (coverage admission.catalogue spec executions) in
      let failed = List.exists (fun (e : Rounds.execution) ->
        match e.result.outcome with Failed _ -> true | Passed -> false) executions in
      let sufficient = match coverage with
        | None -> executions <> [] && missing = []
        | Some c -> c.vacuous || (c.unmatched = [] && List.for_all complete c.obligations) in
      { checked = spec; executions; plans; missing; coverage; assumptions = [];
        outcome = if failed then Fail else if sufficient then Pass else Inconclusive }) checked in
    let unchecked = List.concat_map (fun spec -> match spec.coverage with
      | None -> []
      | Some coverage -> List.map (fun (draw : Recipe.draw) ->
          { recipe = draw.recipe; law = spec.checked.index }) (unchecked coverage)) specs
      |> List.sort_uniq compare in
    let specs = List.map (fun spec ->
      let assumptions = List.filter (fun assumption ->
        List.exists (fun (execution : Rounds.execution) ->
          List.exists (fun (draw : Recipe.draw) -> draw.recipe = assumption.recipe)
            execution.plan.instantiation.draws) spec.executions) unchecked in
      { spec with assumptions }) specs in
    let warnings = List.filter_map (fun spec -> match spec.coverage with
      | Some { vacuous = true; _ } -> Some (Diagnostic.Vacuous_law {
          title = spec.checked.core.title; position = spec.checked.core.loc.start_pos })
      | _ -> None) specs in
    let outcome = if List.exists (fun (spec : spec_result) -> spec.outcome = Fail) specs then Fail
      else if List.exists (fun (spec : spec_result) -> spec.outcome = Inconclusive) specs then Inconclusive else Pass in
    { admission; final_executions; specs; warnings; outcome }

  let check_grounding (grounding : Recipe.Grounding.result) =
    (* Law gaps are obligations, not preparation errors. This includes a
       law with one missing interface or a missing auxiliary recipe: its
       actual subject sets decide vacuity/inconclusive after admission.
       Ordinary specs still reject proven impossible producer graphs. *)
    match List.find_opt (fun (gap : Recipe.Grounding.gap) -> gap.spec.subjects = []) grounding.blocked with
    | None -> ()
    | Some gap ->
        let spec = gap.spec in
        let ty = Scheme.to_strings
            ~type_name:(fun id -> List.assoc_opt id spec.core.type_var_names)
            ~row_name:(fun id -> List.assoc_opt id spec.core.row_var_names)
            [Scheme.of_ty gap.need.request.ty] |> List.hd in
        let producers = List.map (fun (output : Recipe.Grounding.output) ->
          { Diagnostic.spec = output.spec.core.title; at = output.binding.loc.start_pos }) gap.need.producers in
        raise (Diagnostic.Error (Diagnostic.Ungrounded_recipe {
          spec_title = spec.core.title; ty; position = gap.need.request.loc.start_pos; producers }))

  let final_pass ~seed ~catalogue ~previous ~namespaces program outer checked =
    let completed = List.fold_left (fun completed (e : Rounds.execution) ->
      Rounds.Completed.add (e.checked.index, e.plan.instantiation) completed)
      Rounds.Completed.empty previous in
    let completed = ref completed in
    List.concat_map (fun (spec : Spec.checked) ->
      if spec.subjects = [] then [] else
      match Recipe.plan catalogue spec with
      | Recipe.Missing _ | Recipe.Incompatible _ -> []
      | Recipe.Plans plans -> List.filter_map (fun (plan : Recipe.plan) ->
          let key = spec.index, plan.instantiation in
          if Rounds.Completed.mem key !completed then None else begin
            let execution, _ = Rounds.execute ~admit:false program outer
                ~namespaces ~seed ~snapshot:catalogue spec plan in
            completed := Rounds.Completed.add key !completed;
            Some execution
          end) plans) checked

  let file ?(seed = default_seed) ~max_depth core checked =
    Rounds.validate ~max_depth core checked;
    let grounding = Recipe.Grounding.analyze checked in
    check_grounding grounding;
    let admission, (program, instance, namespaces) = Rounds.run ~seed ~max_depth ~grounding core checked in
    let previous = List.concat_map (fun (r : Rounds.round) -> r.executions) admission.rounds in
    let final_executions = final_pass ~seed ~catalogue:admission.catalogue ~previous
        ~namespaces program instance.env checked in
    assess checked admission final_executions

  type source_result = { run : result; warnings : Diagnostic.warning list }

  let source ?seed ~max_depth lexbuf =
    let core, lowering_warnings = Lower.file (Parse.parse lexbuf) in
    let checked = Check.file core in
    let run = file ?seed ~max_depth core checked.specs in
    { run; warnings = lowering_warnings @ checked.warnings @ run.warnings }
end

module Report = struct
  (* Names belong to a single case, never to raw namespace numbers or to
     process state. Ordered traversal allocates generic names only when no
     source variable or row-field name is available. *)
  type names = {
    tokens : (int, string) Hashtbl.t;
    used : (string, unit) Hashtbl.t;
    rows : (int, string) Hashtbl.t;
    mutable next_token : int;
    mutable next_row : int;
  }

  let names () = {
    tokens = Hashtbl.create 8;
    used = Hashtbl.create 8;
    rows = Hashtbl.create 8;
    next_token = 0;
    next_row = 0;
  }

  let token_name names ?preferred namespace =
    match Hashtbl.find_opt names.tokens namespace with
    | Some name -> name
    | None ->
        let preferred = match preferred with
          | Some name -> name
          | None ->
              names.next_token <- names.next_token + 1;
              "opaque" ^ string_of_int names.next_token
        in
        let rec unused suffix =
          let candidate = if suffix = 1 then preferred else preferred ^ "_" ^ string_of_int suffix in
          if Hashtbl.mem names.used candidate then unused (suffix + 1) else candidate
        in
        let name = unused 1 in
        Hashtbl.add names.tokens namespace name;
        Hashtbl.add names.used name ();
        name

  let row_name names (spec : Core.spec) id =
    match List.assoc_opt id spec.row_var_names with
    | Some name -> name
    | None ->
        (match Hashtbl.find_opt names.rows id with
         | Some name -> name
         | None ->
             names.next_row <- names.next_row + 1;
             let name = "row" ^ string_of_int names.next_row in
             Hashtbl.add names.rows id name;
             name)

  (* Identify pools from all logged types before rendering any values. The
     same pool can first appear nested in a list or record. Hidden row
     fields use separate names even when their member numbers are equal. *)
  let rec identify names (spec : Core.spec) ty value =
    match ty, value with
    | Scheme.Var id, Eval.Opaque token ->
        ignore (token_name names ~preferred:(List.assoc id spec.type_var_names) token.namespace)
    | Scheme.List element, Eval.List items -> List.iter (identify names spec element) items
    | Scheme.Record (fields, row), Eval.Record values ->
        List.iter (fun (name, ty) -> identify names spec ty (Eval.Fields.find name values)) fields;
        (match row with
         | Scheme.Closed -> ()
         | Scheme.Row_var id ->
             Eval.Fields.iter (fun field value ->
               if not (List.mem_assoc field fields) then
                 match value with
                 | Eval.Opaque token ->
                     let preferred = row_name names spec id ^ "." ^ field in
                     ignore (token_name names ~preferred token.namespace)
                 | _ -> invariant "non-opaque value in a generated row") values)
    | _ -> ()

  let string_literal text =
    let buffer = Buffer.create (String.length text + 2) in
    Buffer.add_char buffer '"';
    String.iter
      (function
        | '"' -> Buffer.add_string buffer "\\\""
        | '\\' -> Buffer.add_string buffer "\\\\"
        | '\n' -> Buffer.add_string buffer "\\n"
        | '\t' -> Buffer.add_string buffer "\\t"
        | character -> Buffer.add_char buffer character)
      text;
    Buffer.add_char buffer '"';
    Buffer.contents buffer

  let render names root =
    let buffer = Buffer.create 64 in
    let add = Buffer.add_string buffer in
    let separated f items =
      List.iteri (fun i item -> if i > 0 then add ", "; f item) items
    in
    let rec value = function
      | Eval.Num number ->
          (* Num.to_string's overlined decimals, infinity and bottom are
             display notation. Division expressions round-trip every exact
             number through Duetto's existing parser and evaluator. *)
          (match String.split_on_char '/' (Num.to_fraction_string number) with
           | [ numerator; "1" ] -> add numerator
           | [ numerator; denominator ] ->
               add "("; add numerator; add " / "; add denominator; add ")"
           | _ -> invariant "invalid fraction in a report")
      | Eval.String text -> add (string_literal text)
      | Eval.Label label -> add "'"; add label
      | Eval.List items -> add "["; separated value items; add "]"
      | Eval.Record fields ->
          if Eval.Fields.is_empty fields then add "{}"
          else begin
            add "{ ";
            separated (fun (name, item) -> add name; add ": "; value item) (Eval.Fields.bindings fields);
            add " }"
          end
      | Eval.Opaque token ->
          let name = token_name names token.namespace in
          add (Printf.sprintf "<?%s:%Ld>" name (Int64.succ (Int64.of_int token.member)))
      | Eval.Closure _ | Eval.Builtin _ -> invariant "function value reached the report"
    in
    value root;
    Buffer.contents buffer

  let values values =
    let names = names () in
    List.map (render names) values

  let value value = render (names ()) value

  let type_text (spec : Core.spec) ty =
    Scheme.print ty
      ~type_var:(fun id -> List.assoc id spec.type_var_names)
      ~row_var:(fun id -> Option.value ~default:"" (List.assoc_opt id spec.row_var_names))

  let to_string (result : result) =
    let buffer = Buffer.create 256 in
    let line fmt = Printf.ksprintf (fun text -> Buffer.add_string buffer text; Buffer.add_char buffer '\n') fmt in
    let position (loc : Core.location) = Position.to_string loc.start_pos in
    line "Seed: %Ld" result.seed;
    if result.specs = [] then line "0 specs";
    List.iter (fun (spec_result : spec_result) ->
      let spec = spec_result.spec in
      let title = string_literal spec.title in
      match spec_result.outcome with
      | Passed ->
          let count = spec_result.completed_cases in
          line "PASS spec %s at %s (%d %s)" title (position spec.loc) count
            (if count = 1 then "case" else "cases")
      | Failed failure ->
          let status = match failure.problem with Ensure_failed _ -> "FAIL" | _ -> "ERROR" in
          line "%s spec %s at %s (case %d/%d; %d completed)" status title (position spec.loc)
            failure.case_number spec_result.case_count spec_result.completed_cases;
          (match failure.problem with
           | Ensure_failed loc -> line "  ensure at %s returned 'false" (position loc)
           | Generation_error error ->
               let path = String.concat "." (error.binding.name :: error.path) in
               line "  generation error at %s: uninhabited type at %s" (position error.some_loc) path;
               line "  type: %s" (type_text spec error.ty)
           | Runtime_error error ->
               (match String.split_on_char '\n' (Diagnostic.string_of_error error) with
                | first :: rest ->
                    line "  runtime error: %s" first;
                    List.iter (line "    %s") rest
                | [] -> assert false));
          if failure.inputs = [] then line "  inputs: none"
          else begin
            let names = names () in
            List.iter (fun (input : input) -> identify names spec input.ty input.value) failure.inputs;
            line "  inputs:";
            List.iter (fun (input : input) ->
              line "    %s = %s (some at %s)" input.var.name (render names input.value) (position input.loc))
              failure.inputs
          end)
      result.specs;
    Buffer.contents buffer
end
