(* Immutable snapshots of solved spec binding types. Unlike the printable
   Ty.snapshot, these retain both label bounds, unresolved variables and
   empty-list origins. Catalogue eligibility and concrete instantiation
   must not mistake unresolved types for concrete ones.

   Rigid IDs are the source spec's Scheme IDs, so a substitution also
   applies to its requests. Other IDs are local to one snapshot session;
   sharing between bindings is retained without keeping inference cells. *)
type t =
  | Num
  | String
  | Never
  | Labels of { id : int; lower : string list; upper : string list option }
  | List of t
  | Record of (string * t) list * row
  | Function of t list * t
  | Rigid of int
  | Unresolved of { id : int; empty_origin : bool }

and row =
  | Closed
  | Rigid_row of { id : int; lacks : string list }
  | Unresolved_row of { id : int; lacks : string list }

(* Use the returned function for all bindings of one spec after solving.
   No inference type escapes, and no defaulting changes the solved graph. *)
let freezer ~type_id ~row_id () =
  let ids = Hashtbl.create 8 in
  let id key =
    match Hashtbl.find_opt ids key with
    | Some id -> id
    | None ->
        let id = Hashtbl.length ids in
        Hashtbl.add ids key id;
        id
  in
  let rec freeze ty =
    match Ty.repr ty with
    | Ty.Num -> Num
    | Ty.String -> String
    | Ty.Never -> Never
    | Ty.Labels l ->
        let l = Ty.label_repr l in
        Labels { id = id l.label_id; lower = Ty.lower_bound l; upper = Ty.upper_bound l }
    | Ty.List ty -> List (freeze ty)
    | Ty.Function (params, result) ->
        let params = List.map freeze params in
        Function (params, freeze result)
    | Ty.Record (fields, row) ->
        let fields, row = Ty.record_fields fields row in
        let fields = List.map (fun (name, ty) -> name, freeze ty) fields in
        let row = match row with
          | Ty.Closed -> Closed
          | Ty.Rigid_row r ->
              Rigid_row { id = row_id r.rigid_row_id; lacks = Ty.Names.elements r.rigid_lacks }
          | Ty.Row_var r ->
              Unresolved_row { id = id r.row_id; lacks = Ty.Names.elements r.lacks }
        in
        Record (fields, row)
    | Ty.Rigid r -> Rigid (type_id r.rigid_id)
    | Ty.Var v -> Unresolved { id = id v.id; empty_origin = v.empty_origin }
  in
  freeze
