(* Inference types (formal core, section 2.1). Unlike signatures (Scheme),
   they are mutable: unification binds a variable by setting its link, and
   every type that contains the variable sees the binding. *)

module Names = Set.Make (String)

(* What restricts a label set: a case, an ensure, or the signature of a
   field or built-in, at the position of its use. *)
type handler = {
  at : Position.t;
  kind : Diagnostic.handler_kind;
}

type ty =
  | Num
  | String
  (* The type with no values. After freshening, it only remains at
     negative positions (formal core, section 3.2). *)
  | Never
  (* A label set. Concrete sets never appear here: copying a signature
     replaces each with a fresh variable (formal core, section 3.2). *)
  | Labels of lvar
  | List of ty
  (* Fields have distinct names, and no field also appears in the row:
     the lacks invariant (formal core, section 3.3). *)
  | Record of (string * ty) list * row
  (* A function from {} has the parameters [Record ([], Closed)], as in
     signatures. *)
  | Function of ty list * ty
  | Var of tvar
  (* A rigid variable: some type that is fixed but unknown, such as A in a
     spec's some(?A). It is never bound, and equals only itself (formal
     core, sections 5.2 and 5.3). *)
  | Rigid of rigid

and rigid = {
  rigid_id : int;
  rigid_name : string;
  (* Where the variable stands for any type, for messages: "this spec". *)
  rigid_scope : string;
}

(* A flexible type variable. Its level is the depth of the binding where
   it was created, and decides whether it may be generalized; a
   generalized variable has [generic_level]. *)
and tvar = {
  id : int;
  mutable level : int;
  mutable link : ty option;
  (* Set on the element type of an empty list literal, and kept when
     variables merge: a spec that only ever observes an empty list there
     gets Never (formal core, section 5.3). *)
  mutable empty_origin : bool;
}

and row =
  | Closed
  | Row_var of rvar
  (* A rigid row: other fields that are fixed but unknown, from .. or ..?R
     in a spec's some. It neither absorbs nor supplies fields, and equals
     only itself (formal core, section 3.3). *)
  | Rigid_row of rigid_row

and rigid_row = {
  rigid_row_id : int;
  (* None for an anonymous "..". *)
  rigid_row_name : string option;
  (* Fixed: a rigid row's lacks set cannot grow. *)
  rigid_lacks : Names.t;
  rigid_row_scope : string;
}

(* A flexible row variable. Once bound, it stands for more fields and
   another row. *)
and rvar = {
  row_id : int;
  mutable row_level : int;
  (* The fields it must not contain. *)
  mutable lacks : Names.t;
  mutable row_link : ((string * ty) list * row) option;
}

(* A label-set variable (formal core, section 3.2). It is never
   generalized, so it has no level. Both bounds remember where they come
   from, so that a label that reaches a case which does not handle it can
   be reported with both positions. *)
and lvar = {
  label_id : int;
  (* The lower bound: labels that may flow here, each with where it first
     came from, in the order they arrived. *)
  mutable lower : (string * Diagnostic.label_origin) list;
  (* The upper bound is the intersection of these sets: the labels each
     case, or signature, handles, with what restricts it. No sets means
     any label. *)
  mutable upper : (string list * handler) list;
  (* Set when the variable is merged with another. *)
  mutable label_link : lvar option;
}

(* Higher than any level reached by nesting, so a generalized variable is
   never mistaken for one of the binding being typed. *)
let generic_level = max_int

let next_id = ref 0

let fresh_id () =
  let id = !next_id in
  incr next_id;
  id

let fresh_var ~level = Var { id = fresh_id (); level; link = None; empty_origin = false }

(* The element type of an empty list literal. *)
let fresh_empty_origin_var ~level = Var { id = fresh_id (); level; link = None; empty_origin = true }

let fresh_row ~level ~lacks =
  Row_var { row_id = fresh_id (); row_level = level; lacks; row_link = None }

(* [lower] gives each label the position it comes from; [origins] gives
   any other source, such as the specs that pass a label to a field being
   checked. *)
let fresh_labels ?(lower = []) ?(origins = []) ?(upper = []) () =
  let lower = List.map (fun (l, at) -> (l, Diagnostic.At at)) lower @ origins in
  Labels { label_id = fresh_id (); lower; upper; label_link = None }

let fresh_rigid ~name ~scope = Rigid { rigid_id = fresh_id (); rigid_name = name; rigid_scope = scope }

let fresh_rigid_row ?name ~lacks ~scope () =
  Rigid_row
    { rigid_row_id = fresh_id (); rigid_row_name = name; rigid_lacks = lacks; rigid_row_scope = scope }

(* How a rigid row is written: ".." or "..R". *)
let rigid_row_to_string r =
  match r.rigid_row_name with
  | None -> ".."
  | Some name -> ".." ^ name

(* Follows a label-set variable's merges to the one that stands for it. *)
let rec label_repr l =
  match l.label_link with
  | None -> l
  | Some l' ->
      let l'' = label_repr l' in
      if l'' != l' then l.label_link <- Some l'';
      l''

let lower_bound l = List.map fst (label_repr l).lower

(* None means any label. *)
let upper_bound l =
  match (label_repr l).upper with
  | [] -> None
  | (first, _) :: rest ->
      Some (List.filter (fun label -> List.for_all (fun (set, _) -> List.mem label set) rest) first)

(* Where a position sits in a type (formal core, section 3.2): positive
   where values come out, negative where they go in. Function parameters
   flip it; list elements, record fields and results keep it. *)
type polarity =
  | Positive
  | Negative

let flip = function
  | Positive -> Negative
  | Negative -> Positive

(* Follows the links of a type variable to the type it stands for. Long
   chains are shortened, so that later calls are fast. *)
let rec repr t =
  match t with
  | Var ({ link = Some t'; _ } as v) ->
      let t'' = repr t' in
      if t'' != t' then v.link <- Some t'';
      t''
  | _ -> t

(* A record's fields, including those its row has been bound to, and the
   row it finally ends with: a closed row, an unbound row variable, or a
   rigid row. *)
let rec record_fields fields row =
  match row with
  | Row_var { row_link = Some (more, row'); _ } -> record_fields (fields @ more) row'
  | _ -> (fields, row)

(* An immutable copy of a type, to print it later: a signature type, in
   which unbound variables are generalization variables numbered by their
   ids, and the names of the rigid variables in it, which print as
   written.

   A label-set variable prints as its lower bound, the labels that may be
   there. If nothing flows into it yet, it prints as its upper bound, the
   labels that are handled, so that the scrutinee of a case on 'a and 'b
   reads as 'a | 'b; and if that is unbounded too, as a variable. *)
type snapshot = {
  scheme : Scheme.t;
  rigid_types : (int * string) list;
  (* Named rigid rows only: an anonymous one prints like a row that occurs
     once. *)
  rigid_rows : (int * string) list;
}

let snapshot t =
  let lacks = Hashtbl.create 8 in
  let rigid_types = ref [] and rigid_rows = ref [] in
  let rec convert t =
    match repr t with
    | Num -> Scheme.Num
    | String -> Scheme.String
    | Never -> Scheme.Never
    | Labels l ->
        let l = label_repr l in
        (match lower_bound l, upper_bound l with
         | (_ :: _ as lower), _ -> Scheme.Labels lower
         | [], Some upper -> Scheme.Labels upper
         | [], None -> Scheme.Var l.label_id)
    | List t -> Scheme.List (convert t)
    | Record (fields, row) ->
        let fields, row = record_fields fields row in
        let fields = List.map (fun (f, t) -> (f, convert t)) fields in
        (match row with
         | Closed -> Scheme.Record (fields, Scheme.Closed)
         | Row_var r ->
             Hashtbl.replace lacks r.row_id (Names.elements r.lacks);
             Scheme.Record (fields, Scheme.Row_var r.row_id)
         | Rigid_row r ->
             Hashtbl.replace lacks r.rigid_row_id (Names.elements r.rigid_lacks);
             Option.iter (fun name -> rigid_rows := (r.rigid_row_id, name) :: !rigid_rows) r.rigid_row_name;
             Scheme.Record (fields, Scheme.Row_var r.rigid_row_id))
    | Function (params, result) ->
        let params = List.map convert params in
        Scheme.Function (params, convert result)
    | Var v -> Scheme.Var v.id
    | Rigid r ->
        rigid_types := (r.rigid_id, r.rigid_name) :: !rigid_types;
        Scheme.Var r.rigid_id
  in
  let body = convert t in
  {
    scheme = { Scheme.body; lacks = List.sort compare (List.of_seq (Hashtbl.to_seq lacks)) };
    rigid_types = !rigid_types;
    rigid_rows = !rigid_rows;
  }

let to_scheme t = (snapshot t).scheme

(* Prints snapshots with one naming, so that an error message can show an
   expected and an actual type in which ?X is the same variable. *)
let strings_of_snapshots snapshots =
  let rigid_types = List.concat_map (fun s -> s.rigid_types) snapshots in
  let rigid_rows = List.concat_map (fun s -> s.rigid_rows) snapshots in
  Scheme.to_strings
    ~type_name:(fun id -> List.assoc_opt id rigid_types)
    ~row_name:(fun id -> List.assoc_opt id rigid_rows)
    (List.map (fun s -> s.scheme) snapshots)

let to_string t = List.hd (strings_of_snapshots [ snapshot t ])
