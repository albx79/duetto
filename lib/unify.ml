(* Unification of inference types (formal core, sections 3.2 and 3.3):
   making two types equal by binding flexible variables and merging label
   sets. Rigid variables are never bound.

   Unification is eager: each equation is solved when typing meets it, so
   a failure is reported where it is found. A failure leaves the bindings
   made so far in place; it aborts type checking, so they are never
   used. *)

open Ty

type failure =
  (* The types differ at these subterms: the expected one, then the actual
     one. *)
  | Clash of ty * ty
  (* Binding a variable would make this type contain itself, as in
     x -> x(x). *)
  | Infinite of ty
  (* Functions with different numbers of parameters: expected, actual. *)
  | Arity of int * int
  (* The expected record has this field, and the actual one does not and
     cannot get it. *)
  | Missing_field of string
  (* The actual record has this field, and the expected one cannot. *)
  | Extra_field of string
  (* A row would get a field it lacks, so the field would appear twice in
     a record (the lacks invariant). *)
  | Duplicate_field of string
  (* A label that may flow into a label set is not handled there: the
     label, where it came from, the case or signature that excludes it, and
     the labels that one handles (formal core, section 3.2). *)
  | Unhandled_label of {
      label : string;
      origin : Diagnostic.label_origin;
      handler : handler;
      handled : string list;
    }
  (* A rigid row would have to be another row, or closed: it stands for
     other fields that are fixed but unknown. *)
  | Fixed_row of rigid_row

exception Error of failure

(* A failure, and where it happened: the path of the subterms being unified
   when it did, within the two types given to [unify_at_path]. *)
exception Error_at of failure * Path.t

let fail f = raise (Error f)

exception Occurs

type target =
  | Type_target of tvar
  | Row_target of rvar

(* Before a variable is bound to a type, or a row to more fields: the
   binding must not contain the variable itself, and every variable in it
   that is deeper than [level], the bound variable's, moves up to [level].
   Otherwise a variable that is now reachable from the bound one could be
   generalized at a binding where the bound one cannot. *)
let rec occurs_adjust target level t =
  match repr t with
  | Num | String | Never | Labels _ | Rigid _ -> ()
  | List t -> occurs_adjust target level t
  | Function (params, result) ->
      List.iter (occurs_adjust target level) params;
      occurs_adjust target level result
  | Record (fields, row) ->
      let fields, row = record_fields fields row in
      List.iter (fun (_, t) -> occurs_adjust target level t) fields;
      occurs_adjust_row target level row
  | Var u ->
      (match target with
       | Type_target v when u == v -> raise Occurs
       | _ -> ());
      if u.level > level then u.level <- level

and occurs_adjust_row target level = function
  | Closed | Rigid_row _ -> ()
  | Row_var r ->
      (match target with
       | Row_target rv when r == rv -> raise Occurs
       | _ -> ());
      if r.row_level > level then r.row_level <- level

let bind v t =
  if v.level = generic_level then
    invalid_arg "Unify.bind: a generalized variable must be instantiated first";
  (try occurs_adjust (Type_target v) v.level t with Occurs -> fail (Infinite t));
  (* Merging keeps the empty-list mark (formal core, section 5.3). *)
  (match t with
   | Var u when v.empty_origin -> u.empty_origin <- true
   | _ -> ());
  v.link <- Some t

let field_names fields = Names.of_list (List.map fst fields)

(* The bound invariant (formal core, section 3.2): every label that may
   flow in is handled. A violation names the first restriction that
   excludes the label. *)
let check_bounds l =
  List.iter
    (fun (label, origin) ->
      match List.find_opt (fun (set, _) -> not (List.mem label set)) l.upper with
      | Some (set, handler) -> fail (Unhandled_label { label; origin; handler; handled = set })
      | None -> ())
    l.lower

(* {'label} ⊆ ℓ: the label may flow into the set, from [at]. *)
let add_lower l label at =
  let l = label_repr l in
  if not (List.mem_assoc label l.lower) then begin
    l.lower <- l.lower @ [ (label, Diagnostic.At at) ];
    check_bounds l
  end

(* ℓ ⊆ set: only these labels are handled, by [handler]. *)
let add_upper l set handler =
  let l = label_repr l in
  l.upper <- l.upper @ [ (set, handler) ];
  check_bounds l

(* ℓ ~ ℓ': one variable, with both lower bounds and both upper bounds. The
   expected side's labels come first, for printing. *)
let merge_labels expected actual =
  let expected = label_repr expected and actual = label_repr actual in
  if expected != actual then begin
    let extra = List.filter (fun (label, _) -> not (List.mem_assoc label expected.lower)) actual.lower in
    actual.lower <- expected.lower @ extra;
    actual.upper <- expected.upper @ actual.upper;
    expected.label_link <- Some actual;
    check_bounds actual
  end

(* Binds the row [rv] to [fields] and the row [rest]. [rv] must not lack
   any of the fields. A flexible [rest] then lacks everything [rv] lacked,
   and the new fields too, which is what putting them in front of it
   means: an unbound row has no fields yet, so this needs no check. A
   rigid [rest] cannot change, so it must already lack all of them.
   Lacks sets are combined, never overwritten (formal core, section
   3.3). *)
let bind_row rv fields rest =
  if rv.row_level = generic_level then
    invalid_arg "Unify.bind_row: a generalized row must be instantiated first";
  List.iter (fun (f, _) -> if Names.mem f rv.lacks then fail (Duplicate_field f)) fields;
  (match rest with
   | Closed -> ()
   | Row_var r -> r.lacks <- Names.union r.lacks (Names.union rv.lacks (field_names fields))
   | Rigid_row r ->
       (* A field the rigid row is not known to lack could be in it
          already. *)
       let required = Names.union rv.lacks (field_names fields) in
       (match Names.elements (Names.diff required r.rigid_lacks) with
        | f :: _ -> fail (Duplicate_field f)
        | [] -> ()));
  (try
     List.iter (fun (_, t) -> occurs_adjust (Row_target rv) rv.row_level t) fields;
     occurs_adjust_row (Row_target rv) rv.row_level rest
   with Occurs -> fail (Infinite (Record (fields, rest))));
  rv.row_link <- Some (fields, rest)

(* Makes [expected] and [actual] equal, at [path] within the types given to
   [unify_at_path]. A failure is reported with the path of the innermost
   subterms being unified: the first frame to see it adds its path, and
   outer frames pass it on. *)
let rec unify_path path expected actual =
  try unify_here path expected actual with Error f -> raise (Error_at (f, path))

and unify_here path expected actual =
  let expected = repr expected and actual = repr actual in
  match expected, actual with
  | Var v, Var u when v == u -> ()
  | Var v, _ -> bind v actual
  | _, Var u -> bind u expected
  | Num, Num | String, String | Never, Never -> ()
  | Rigid e, Rigid a when e.rigid_id = a.rigid_id -> ()
  | Labels e, Labels a -> merge_labels e a
  | List e, List a -> unify_path (Path.child path Path.Element) e a
  | Function (pe, re), Function (pa, ra) ->
      let ne = List.length pe and na = List.length pa in
      if ne <> na then fail (Arity (ne, na));
      List.iteri (fun i (e, a) -> unify_path (Path.child path (Path.Parameter i)) e a) (List.combine pe pa);
      unify_path (Path.child path Path.Result) re ra
  | Record (fe, re), Record (fa, ra) ->
      unify_records path (record_fields fe re) (record_fields fa ra)
  | _ -> fail (Clash (expected, actual))

(* Records unify field by field, with row tails absorbing missing fields
   (formal core, section 3.3). The rows are settled first, then the common
   fields are unified. A failure of the rows is at the record's path. *)
and unify_records path (fe, re) (fa, ra) =
  let only_e = List.filter (fun (f, _) -> not (List.mem_assoc f fa)) fe in
  let only_a = List.filter (fun (f, _) -> not (List.mem_assoc f fe)) fa in
  let missing () =
    match only_e, only_a with
    | (f, _) :: _, _ -> fail (Missing_field f)
    | [], (f, _) :: _ -> fail (Extra_field f)
    | [], [] -> ()
  in
  (match re, ra with
   (* The same row on both sides, or two closed rows: the fields must be
      the same. *)
   | Closed, Closed -> missing ()
   | Row_var r, Row_var r' when r == r' -> missing ()
   | Rigid_row r, Rigid_row r' when r.rigid_row_id = r'.rigid_row_id -> missing ()
   (* A flexible row absorbs the fields the other side has and it lacks.
      Closed and rigid rows absorb and supply nothing. *)
   | Row_var r, (Closed | Rigid_row _) ->
       (match only_e with
        | (f, _) :: _ -> fail (Missing_field f)
        | [] -> bind_row r only_a ra)
   | (Closed | Rigid_row _), Row_var r ->
       (match only_a with
        | (f, _) :: _ -> fail (Extra_field f)
        | [] -> bind_row r only_e re)
   | Row_var r, Row_var r' ->
       (match only_e, only_a with
        | [], _ -> bind_row r only_a ra
        | _, [] -> bind_row r' only_e re
        | _ ->
            (* Each side gets the other's fields, and both end with one new
               row. Its lacks set is built by the two bindings. *)
            let rest =
              fresh_row ~level:(min r.row_level r'.row_level) ~lacks:Names.empty
            in
            bind_row r only_a rest;
            bind_row r' only_e rest)
   (* A rigid row against a closed row or another rigid row: report a
      field that differs first, since that is the more concrete reason. *)
   | Rigid_row r, (Closed | Rigid_row _) | Closed, Rigid_row r ->
       missing ();
       fail (Fixed_row r));
  List.iter
    (fun (f, te) ->
      match List.assoc_opt f fa with
      | Some ta -> unify_path (Path.child path (Path.Field f)) te ta
      | None -> ())
    fe

(* Makes [expected] and [actual] equal. The order only matters for the
   failure reported. A failure raises [Error_at], with its path within
   these two types. *)
let unify_at_path expected actual = unify_path [] expected actual

(* The same, for callers that do not need the path: a failure raises
   [Error]. *)
let unify expected actual =
  try unify_at_path expected actual with Error_at (f, _) -> raise (Error f)
