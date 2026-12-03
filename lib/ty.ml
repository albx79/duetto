(* Inference types (formal core, section 2.1). Unlike signatures (Scheme),
   they are mutable: unification binds a variable by setting its link, and
   every type that contains the variable sees the binding.

   Rigid variables come with step 5. *)

module Names = Set.Make (String)

(* What restricts a label set: a case, or the signature of a field or
   built-in, by name, at the position of its use. *)
type handler = {
  at : Position.t;
  signature : string option;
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

(* A flexible type variable. Its level is the depth of the binding where
   it was created, and decides whether it may be generalized; a
   generalized variable has [generic_level]. *)
and tvar = {
  id : int;
  mutable level : int;
  mutable link : ty option;
}

and row =
  | Closed
  | Row_var of rvar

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
  mutable lower : (string * Position.t) list;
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

let fresh_var ~level = Var { id = fresh_id (); level; link = None }

let fresh_row ~level ~lacks =
  Row_var { row_id = fresh_id (); row_level = level; lacks; row_link = None }

let fresh_labels ?(lower = []) ?(upper = []) () =
  Labels { label_id = fresh_id (); lower; upper; label_link = None }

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
   row it finally ends with: a closed row, or an unbound row variable. *)
let rec record_fields fields row =
  match row with
  | Row_var { row_link = Some (more, row'); _ } -> record_fields (fields @ more) row'
  | _ -> (fields, row)

(* Converts to a signature type, to print it. Unbound variables become
   generalization variables, numbered by their ids, so two occurrences of
   one variable print as the same name.

   A label-set variable prints as its lower bound, the labels that may be
   there. If nothing flows into it yet, it prints as its upper bound, the
   labels that are handled, so that the scrutinee of a case on 'a and 'b
   reads as 'a | 'b; and if that is unbounded too, as a variable. *)
let to_scheme t =
  let lacks = Hashtbl.create 8 in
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
             Scheme.Record (fields, Scheme.Row_var r.row_id))
    | Function (params, result) ->
        let params = List.map convert params in
        Scheme.Function (params, convert result)
    | Var v -> Scheme.Var v.id
  in
  let body = convert t in
  { Scheme.body; lacks = List.sort compare (List.of_seq (Hashtbl.to_seq lacks)) }

let to_string t = Scheme.to_string (to_scheme t)
