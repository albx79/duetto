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
  (* Checking metadata is available before catalogue execution. Refuse the
     entire run during preparation, before evaluating even the file. *)
  let unsupported feature (loc : Core.location) =
    raise (Diagnostic.Error (Diagnostic.Unsupported_spec_execution {
      feature; position = loc.start_pos })) in
  List.iter (function
    | Core.Every_value (_, _, _, loc) -> unsupported "Law subjects ('every')" loc
    | Core.Some_value (_, ty, loc) when Scheme.contains_function ty ->
        unsupported "Recipe draws ('some' of a function-carrying type)" loc
    | _ -> ()) core.entries;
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
        | Core.Let _ | Core.Ensure _ | Core.Every_value _ -> None)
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
        | Core.Every_value _ -> invariant "law subject passed runner preparation"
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
