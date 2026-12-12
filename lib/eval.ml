(* Preparation for interpreting a checked core file. Runtime values and
   execution follow in step 9b; this pass computes function identity
   without evaluating bindings or reading their eventual values. *)

module Captures = struct
  module Sites = Map.Make (struct
    type t = Position.t
    let compare = Stdlib.compare
  end)

  module Vars = Map.Make (Int)

  (* Source positions identify lambda literals. Captures are sorted by
     resolved binding id, independently of reference or hash-table order. *)
  type t = Core.var list Sites.t

  let of_lambda (analysis : Dependency.analysis) (lambda : Dependency.lambda) =
    let pending = Queue.create () and visited = Hashtbl.create 8 in
    let captures = ref Vars.empty in
    Option.iter
      (fun (binding : Dependency.binding_info) -> Hashtbl.add visited binding.var.id ())
      lambda.binding;
    Queue.add lambda.references pending;
    while not (Queue.is_empty pending) do
      List.iter
        (fun (reference : Dependency.reference) ->
          match lambda.binding, Hashtbl.find_opt analysis.by_id reference.var.id with
          | Some owner, Some target when target.is_lambda && target.scope = owner.scope ->
              (* Siblings contribute their external captures, never their
                 closures: following closure values would re-enter cycles. *)
              if not (Hashtbl.mem visited target.var.id) then begin
                Hashtbl.add visited target.var.id ();
                Queue.add target.references pending
              end
          | _ -> captures := Vars.add reference.var.id reference.var !captures)
        (Queue.take pending)
    done;
    List.map snd (Vars.bindings !captures)

  let analyze (analysis : Dependency.analysis) : t =
    List.fold_left
      (fun captures (lambda : Dependency.lambda) ->
        Sites.add lambda.site (of_lambda analysis lambda) captures)
      Sites.empty analysis.lambdas

  (* A missing site is an internal error: preparation indexes every lambda
     in the file, including those in nested expressions and spec bodies. *)
  let find (captures : t) site = Sites.find site captures
end

type program = {
  core : Core.file;
  captures : Captures.t;
}

(* The caller checks the file first. Neither preparation nor the later
   file initializer runs specs; the runner reuses this metadata per case. *)
let prepare core =
  { core; captures = Captures.analyze (Dependency.analyze core) }
