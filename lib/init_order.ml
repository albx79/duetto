(* Initialization order (design draft, section 3.5).

   Dependency supplies bindings, references and evaluation contexts.
   Validation follows reachable lambdas breadth first, preserving source
   order to choose a short deterministic witness. Check.file runs this
   pass before elaborating specs. *)

let endpoint (var : Core.var) : Diagnostic.initialization_binding =
  { name = var.name; position = var.loc.start_pos }

let initializing = function
  | Dependency.Binding var -> Diagnostic.Binding (endpoint var)
  | Dependency.Ensure_at position -> Diagnostic.Ensure_at position
  | Dependency.Result_at position -> Diagnostic.Result_at position

(* Compare a read with the active entry in the read binding's own scope.
   A missing scope is outside this eager execution context: outer lambda
   dependencies are checked at callers, and file bindings are ready when
   specs run. Scopes created during a call are checked at their own sites. *)
let unavailable context (target : Dependency.binding_info) =
  List.exists (fun (cursor : Dependency.cursor) -> cursor.scope = target.scope && target.index >= cursor.index)
    context

let check_site (analysis : Dependency.analysis) (site : Dependency.site) =
  let pending = Queue.create () and visited = Hashtbl.create 8 in
  let initializing = initializing site.kind in
  Queue.add (initializing, site.references, []) pending;
  while not (Queue.is_empty pending) do
    let source, references, chain = Queue.take pending in
    List.iter
      (fun (reference : Dependency.reference) ->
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
                      { binding = step.target; initializing;
                        chain = List.rev (step :: chain) })))
      references
  done

let file core =
  let analysis = Dependency.analyze core in
  List.iter (check_site analysis) analysis.sites
