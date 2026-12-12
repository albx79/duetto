(* Initialization order (design draft, section 3.5).

   Step 8a checks file-level computed bindings against the lambdas they
   mention, transitively. Nested expressions contribute references to
   file bindings, but initialization within nested scopes and specs is
   left to 8b. This pass is not in Check.file until 8c.

   The binding index and direct references are built separately from
   validation. Neither the core nor inference's constraint graphs are
   mutated. *)

type reference = {
  var : Core.var;
  loc : Core.location;
  called : bool;
}

(* Source-ordered occurrences, including beneath lambdas: a lambda
   passed as a value may be called by its recipient. Only a reference in
   callee position is described as a call in the diagnostic. *)
let references expr =
  let rec walk called acc (e : Core.expr) =
    match e.node with
    | Core.Var var | Core.Field var -> { var; loc = e.loc; called } :: acc
    | Core.Num _ | Core.String _ | Core.Label _ | Core.Builtin _ -> acc
    | Core.List items -> List.fold_left (walk false) acc items
    | Core.Proj (e, _) -> walk false acc e
    | Core.Lambda (_, body) -> walk false acc body
    | Core.Apply (f, args) -> List.fold_left (walk false) (walk true acc f) args
    | Core.Eq (a, b) -> walk false (walk false acc a) b
    | Core.Case (scrutinee, branches) ->
        List.fold_left (fun acc (_, body) -> walk false acc body)
          (walk false acc scrutinee) branches
    | Core.Struct { bindings; result } ->
        let acc =
          List.fold_left (fun acc (b : Core.binding) -> walk false acc b.value) acc bindings
        in
        Option.fold ~none:acc ~some:(walk false acc) result
  in
  List.rev (walk false [] expr)

type binding_info = {
  binding : Core.binding;
  index : int;
  is_lambda : bool;
  references : reference list;
}

type analysis = {
  bindings : binding_info list;
  by_id : (int, binding_info) Hashtbl.t;
}

let analyze (file : Core.file) =
  let bindings =
    List.mapi
      (fun index (binding : Core.binding) ->
        let is_lambda = match binding.value.node with Core.Lambda _ -> true | _ -> false in
        { binding; index; is_lambda; references = references binding.value })
      file.bindings
  in
  let by_id = Hashtbl.create (List.length bindings) in
  List.iter (fun info -> Hashtbl.add by_id info.binding.var.id info) bindings;
  { bindings; by_id }

let endpoint (var : Core.var) : Diagnostic.initialization_binding =
  { name = var.name; position = var.loc.start_pos }

let check_binding analysis root =
  let pending = Queue.create () and visited = Hashtbl.create 8 in
  Queue.add (root, []) pending;
  while not (Queue.is_empty pending) do
    let source, chain = Queue.take pending in
    List.iter
      (fun reference ->
        match Hashtbl.find_opt analysis.by_id reference.var.id with
        (* Parameters and bindings created inside a lambda are not file
           prerequisites. Unique ids also distinguish shadowed names. *)
        | None -> ()
        | Some target ->
            let action =
              if not target.is_lambda then Diagnostic.Reads
              else if reference.called then Diagnostic.Calls
              else Diagnostic.Mentions
            in
            let step : Diagnostic.initialization_step =
              { source = endpoint source.binding.var; target = endpoint target.binding.var;
                action; at = reference.loc.start_pos }
            in
            if target.is_lambda then begin
              if not (Hashtbl.mem visited target.binding.var.id) then begin
                Hashtbl.add visited target.binding.var.id ();
                Queue.add (target, step :: chain) pending
              end
            end
            else if target.index >= root.index then
              raise
                (Diagnostic.Error
                   (Diagnostic.Initialization_order
                      { binding = step.target; initializing = endpoint root.binding.var;
                        chain = List.rev (step :: chain) })))
      source.references
  done

let file core =
  let analysis = analyze core in
  List.iter (fun info -> if not info.is_lambda then check_binding analysis info) analysis.bindings
