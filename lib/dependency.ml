(* Shared analysis of resolved core bindings, free references and eager
   evaluation sites. Initialization checking and function identity use
   this information independently of inference. The analysis only reads
   the core, and contains no initialization diagnostics. *)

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

type site_kind =
  | Binding of Core.var
  | Ensure_at of Position.t
  | Result_at of Position.t

type site = {
  kind : site_kind;
  context : cursor list;
  references : reference list;
}

type lambda = {
  site : Position.t;
  (* Only a syntactic lambda binding belongs to a sibling group. A lambda
     nested in any other expression has no binding of its own. *)
  binding : binding_info option;
  references : reference list;
}

type analysis = {
  bindings : binding_info list;
  sites : site list;
  (* Every lambda, including anonymous and spec lambdas, in traversal
     order: file bindings first, then specs, as in Core.file. *)
  lambdas : lambda list;
  by_id : (int, binding_info) Hashtbl.t;
}

let analyze (file : Core.file) =
  let next_scope = ref 0 and bindings = ref [] and sites = ref [] and lambdas = ref [] in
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
  let add_site kind context references =
    sites := { kind; context; references } :: !sites
  in
  let rec expression ?owner context (e : Core.expr) =
    match e.node with
    | Core.Var _ | Core.Field _ | Core.Num _ | Core.String _ | Core.Label _ | Core.Builtin _ -> ()
    | Core.List items -> List.iter (expression context) items
    | Core.Proj (e, _) -> expression context e
    | Core.Lambda (_, body) ->
        let references =
          match owner with Some (info : binding_info) -> info.references | None -> references e
        in
        lambdas := { site = e.loc.start_pos; binding = owner; references } :: !lambdas;
        expression [] body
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
            add_site (Result_at result.loc.start_pos) context (references result);
            expression context result)
          result
  and binding context info value =
    let context = { scope = info.scope; index = info.index } :: context in
    if not info.is_lambda then
      add_site (Binding info.var) context info.references;
    expression ~owner:info context value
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
          | Core.Some_value (var, _, _) | Core.Every_value (var, _, _, _) ->
              ignore (register scope index var None)
          | Core.Ensure (e, loc) ->
              let context = [ { scope; index } ] in
              add_site (Ensure_at loc.start_pos) context (references e);
              expression context e)
        spec.entries)
    file.specs;
  { bindings = List.rev !bindings; sites = List.rev !sites;
    lambdas = List.rev !lambdas; by_id }
