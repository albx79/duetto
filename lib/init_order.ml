(* Initialization order (design draft, section 3.5).

   Computed bindings, ensures and block results are checked against the
   lambdas they mention, transitively. Each evaluation site's context
   records the entry being initialized in every enclosing eager scope.
   Lambda bodies start a fresh context: their outer dependencies are
   checked at the lambda's uses. Specs start after file initialization.
   Check.file runs this pass before elaborating specs.

   The binding index and direct references are built separately from
   validation. Neither the core nor inference's constraint graphs are
   mutated. *)

type reference = {
  var : Core.var;
  loc : Core.location;
  called : bool;
}

(* Source-ordered free occurrences, including beneath lambdas: a lambda
   passed as a value may be called by its recipient. Declarations inside
   the expression are not prerequisites of evaluating it; initialization
   within those scopes is checked separately. Unique ids make collecting
   the bound names independently of traversal order safe under shadowing.
   Only a reference in callee position is described as a call. *)
let references expr =
  let bound = Hashtbl.create 8 in
  let rec walk called acc (e : Core.expr) =
    match e.node with
    | Core.Var var | Core.Field var -> { var; loc = e.loc; called } :: acc
    | Core.Num _ | Core.String _ | Core.Label _ | Core.Builtin _ -> acc
    | Core.List items -> List.fold_left (walk false) acc items
    | Core.Proj (e, _) -> walk false acc e
    | Core.Lambda (params, body) ->
        List.iter (fun (v : Core.var) -> Hashtbl.replace bound v.id ()) params;
        walk false acc body
    | Core.Apply (f, args) -> List.fold_left (walk false) (walk true acc f) args
    | Core.Eq (a, b) -> walk false (walk false acc a) b
    | Core.Case (scrutinee, branches) ->
        List.fold_left (fun acc (_, body) -> walk false acc body)
          (walk false acc scrutinee) branches
    | Core.Struct { bindings; result } ->
        List.iter (fun (b : Core.binding) -> Hashtbl.replace bound b.var.id ()) bindings;
        let acc =
          List.fold_left (fun acc (b : Core.binding) -> walk false acc b.value) acc bindings
        in
        Option.fold ~none:acc ~some:(walk false acc) result
  in
  let occurrences = List.rev (walk false [] expr) in
  List.filter (fun reference -> not (Hashtbl.mem bound reference.var.id)) occurrences

(* The current entry in a struct or spec. A context lists the innermost
   cursor first and ends at a lambda boundary (or the file/spec root). *)
type cursor = { scope : int; index : int }

type binding_info = {
  var : Core.var;
  scope : int;
  index : int;
  is_lambda : bool;
  references : reference list;
}

type site = {
  initializing : Diagnostic.initialization_site;
  context : cursor list;
  references : reference list;
}

type analysis = {
  bindings : binding_info list;
  sites : site list;
  by_id : (int, binding_info) Hashtbl.t;
}

let endpoint (var : Core.var) : Diagnostic.initialization_binding =
  { name = var.name; position = var.loc.start_pos }

let analyze (file : Core.file) =
  let next_scope = ref 0 and bindings = ref [] and sites = ref [] in
  let by_id = Hashtbl.create 16 in
  let new_scope () =
    let scope = !next_scope in
    incr next_scope;
    scope
  in
  let register scope index var value =
    let is_lambda =
      match value with Some { Core.node = Core.Lambda _; _ } -> true | _ -> false
    in
    let references = Option.fold ~none:[] ~some:references value in
    let info = { var; scope; index; is_lambda; references } in
    bindings := info :: !bindings;
    Hashtbl.add by_id var.id info;
    info
  in
  let add_site initializing context references =
    sites := { initializing; context; references } :: !sites
  in
  let rec expression context (e : Core.expr) =
    match e.node with
    | Core.Var _ | Core.Field _ | Core.Num _ | Core.String _ | Core.Label _ | Core.Builtin _ -> ()
    | Core.List items -> List.iter (expression context) items
    | Core.Proj (e, _) -> expression context e
    | Core.Lambda (_, body) -> expression [] body
    | Core.Apply (f, args) -> expression context f; List.iter (expression context) args
    | Core.Eq (a, b) -> expression context a; expression context b
    | Core.Case (scrutinee, branches) ->
        expression context scrutinee;
        List.iter (fun (_, body) -> expression context body) branches
    | Core.Struct { bindings; result } ->
        let scope = new_scope () in
        struct_bindings scope context bindings;
        Option.iter
          (fun (result : Core.expr) ->
            let context = { scope; index = List.length bindings } :: context in
            add_site (Diagnostic.Result_at result.loc.start_pos) context (references result);
            expression context result)
          result
  and binding context info value =
    let context = { scope = info.scope; index = info.index } :: context in
    if not info.is_lambda then
      add_site (Diagnostic.Binding (endpoint info.var)) context info.references;
    expression context value
  and struct_bindings scope context bindings =
    List.iteri
      (fun index (b : Core.binding) ->
        let info = register scope index b.var (Some b.value) in
        binding context info b.value)
      bindings
  in
  struct_bindings (new_scope ()) [] file.bindings;
  List.iter
    (fun (spec : Core.spec) ->
      let scope = new_scope () in
      List.iteri
        (fun index -> function
          | Core.Let (var, value) ->
              let info = register scope index var (Some value) in
              binding [] info value
          | Core.Some_value (var, _, _) -> ignore (register scope index var None)
          | Core.Ensure (e, loc) ->
              let context = [ { scope; index } ] in
              add_site (Diagnostic.Ensure_at loc.start_pos) context (references e);
              expression context e)
        spec.entries)
    file.specs;
  { bindings = List.rev !bindings; sites = List.rev !sites; by_id }

(* Compare a read with the active entry in the read binding's own scope.
   A missing scope is outside this eager execution context: outer lambda
   dependencies are checked at callers, and file bindings are ready when
   specs run. Scopes created during a call are checked at their own sites. *)
let unavailable context target =
  List.exists (fun (cursor : cursor) -> cursor.scope = target.scope && target.index >= cursor.index)
    context

let check_site analysis site =
  let pending = Queue.create () and visited = Hashtbl.create 8 in
  Queue.add (site.initializing, site.references, []) pending;
  while not (Queue.is_empty pending) do
    let source, references, chain = Queue.take pending in
    List.iter
      (fun (reference : reference) ->
        match Hashtbl.find_opt analysis.by_id reference.var.id with
        (* Parameters are available at the call and have no initializer. *)
        | None -> ()
        | Some target ->
            let action =
              if not target.is_lambda then Diagnostic.Reads
              else if reference.called then Diagnostic.Calls
              else Diagnostic.Mentions
            in
            let step : Diagnostic.initialization_step =
              { source; target = endpoint target.var; action; at = reference.loc.start_pos }
            in
            if target.is_lambda then begin
              if not (Hashtbl.mem visited target.var.id) then begin
                Hashtbl.add visited target.var.id ();
                Queue.add (Diagnostic.Binding step.target, target.references, step :: chain) pending
              end
            end
            else if unavailable site.context target then
              raise
                (Diagnostic.Error
                   (Diagnostic.Initialization_order
                      { binding = step.target; initializing = site.initializing;
                        chain = List.rev (step :: chain) })))
      references
  done

let file core =
  let analysis = analyze core in
  List.iter (check_site analysis) analysis.sites
