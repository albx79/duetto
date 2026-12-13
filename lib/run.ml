(* Spec preparation, generation and execution over checked core files.
   Formatting and command-line integration are separate runner sub-steps. *)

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

let prepare_spec ~index (core : Core.spec) =
  if index < 0 then invalid_arg "Run.prepare_spec: negative spec index";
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
  let some_values =
    List.filter_map
      (function
        | Core.Some_value (var, ty, loc) -> collect ty; Some { var; ty; loc }
        | Core.Let _ | Core.Ensure _ -> None)
      core.entries
  in
  {
    core;
    index;
    case_count = (if some_values = [] then 1 else 100);
    some_values;
    type_variables = List.rev !type_variables;
    rows = List.rev !rows;
  }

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

  let create ~namespaces ?(seed = default_seed) ~case_number prepared =
    {
      prepared;
      random = Random.for_case ~seed ~spec_index:prepared.index ~case_number;
      namespaces;
      variables = Hashtbl.create 8;
      rows = Hashtbl.create 8;
    }

  let rec uninhabited_path = function
    | Scheme.Never | Scheme.Labels [] -> Some []
    | Scheme.Record (fields, _) ->
        let rec first = function
          | [] -> None
          | (name, ty) :: rest ->
              (match uninhabited_path ty with
               | Some path -> Some (name :: path)
               | None -> first rest)
        in
        first fields
    | Scheme.Num | Scheme.String | Scheme.Var _ | Scheme.Labels _ | Scheme.List _ -> None
    | Scheme.Function _ -> invariant "function type reached the generator"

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
  | Ensure of Core.expr * Core.location

type execution_spec = {
  prepared : prepared_spec;
  entries : execution_entry list;
  locals : Core.var list;
  bindings : Core.binding list;
}

let prepare_execution prepared =
  let some_values =
    List.fold_left
      (fun vars (some : some_value) -> Eval.Vars.add some.var.id some vars)
      Eval.Vars.empty prepared.some_values
  in
  let entries =
    List.map
      (function
        | Core.Let (var, value) -> Binding { Core.var; value; is_field = false }
        | Core.Some_value (var, _, _) -> Generate (Eval.Vars.find var.id some_values)
        | Core.Ensure (expr, loc) -> Ensure (expr, loc))
      prepared.core.entries
  in
  let locals = List.filter_map
      (function
        | Binding binding -> Some binding.Core.var
        | Generate some -> Some some.var
        | Ensure _ -> None)
      entries
  in
  let bindings = List.filter_map (function Binding binding -> Some binding | _ -> None) entries in
  { prepared; entries; locals; bindings }

let run_case program outer ~namespaces ~seed ~case_number executable =
  let inputs = ref [] in
  let fail problem = Error { case_number; inputs = List.rev !inputs; problem } in
  try
    let env = Eval.Env.allocate outer executable.locals in
    Eval.install_lambdas program env executable.bindings;
    let generator = Generator.create ~namespaces ~seed ~case_number executable.prepared in
    let rec entries = function
      | [] -> Ok ()
      | Binding binding :: rest ->
          Eval.initialize_binding program env binding;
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
    | Ok () ->
        if case_number = prepared.case_count then result case_number case_number Passed
        else cases (case_number + 1)
    | Error failure -> result case_number (case_number - 1) (Failed failure)
  in
  cases 1

let file ?(seed = default_seed) (core : Core.file) =
  let program = Eval.prepare core in
  (* This boundary is outside case error handling: a failure here prevents
     every spec from running and retains the evaluator's file-level error. *)
  let instance = Eval.file program in
  let namespaces = Generator.create_namespaces () in
  let specs =
    List.mapi
      (fun index spec ->
        let executable = prepare_execution (prepare_spec ~index spec) in
        run_spec program instance.env ~namespaces ~seed executable)
      core.specs
  in
  { seed; specs }
