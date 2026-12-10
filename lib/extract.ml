(* Signature extraction (formal core, sections 6.2--6.4). Construction
   produces fully constrained candidates; matching and selection require
   a candidate to cover every usage of its field. *)

open Ty

module Path = struct
  type step = Parameter of int | Result | Element | Field of string
  (* Root first; parameter indices are zero-based, including the implicit
     empty-record parameter of a zero-argument function. *)
  type t = step list

  let child path step = path @ [ step ]

  let to_string = function
    | [] -> "the whole type"
    | steps -> String.concat ", then " (List.map (function
        | Parameter i -> "parameter " ^ string_of_int (i + 1)
        | Result -> "the result"
        | Element -> "the list element"
        | Field f -> "field '" ^ f ^ "'") steps)

  (* Phrases for messages, outermost step last: [Result; Element] is
     "the elements of the result". *)
  let step_phrase = function
    | Parameter i -> "parameter " ^ string_of_int (i + 1)
    | Result -> "the result"
    | Element -> "the elements"
    | Field f -> "field '" ^ f ^ "'"

  let wrap inner path = List.fold_left (fun acc step -> step_phrase step ^ " of " ^ acc) inner path

  (* "parameter 1", "field 'size' of the result" *)
  let relative = function
    | [] -> "the whole type"
    | root :: rest -> wrap (step_phrase root) rest

  (* "the result of 'f'", or "'f'" for the whole type. *)
  let of_field name = function
    | [] -> "'" ^ name ^ "'"
    | path -> relative path ^ " of '" ^ name ^ "'"

  (* "its result", "the elements of its result" *)
  let its = function
    | [] -> "its type"
    | root :: rest ->
        let root =
          match root with
          | Parameter i -> "its parameter " ^ string_of_int (i + 1)
          | Result -> "its result"
          | Element -> "its elements"
          | Field f -> "its field '" ^ f ^ "'"
        in
        wrap root rest

  (* Parameters flip the polarity (formal core, section 3.2). *)
  let negative path = List.length (List.filter (function Parameter _ -> true | _ -> false) path) mod 2 = 1

  let parent path = List.rev (List.tl (List.rev path))
end

type origin = { path : Path.t; usages : Spec.usage list }

type candidate = {
  usage : Spec.usage;
  scheme : Scheme.t;
  (* These positions use the special record inclusion rule in 6b. *)
  joined_records : Path.t list;
  origins : origin list;
  (* Never at these positions came from observing an empty list. *)
  empty_lists : origin list;
}

type reason =
  | Unconstrained_type
  | Unconstrained_row
  | Empty_labels
  | Defaulted_result
  | Label_bounds of string list
  | Record_fields
  | Field_types

type rejection = {
  usage : Spec.usage;
  path : Path.t;
  reason : reason;
  contributors : Spec.usage list;
}

exception Reject of rejection

(* Frozen usages are read-only, including their links. Unlike Ty.repr,
   this does not compress paths. Inspect the original node before following
   it to retain Usage.freeze's empty-origin Var -> Never provenance. *)
let rec view = function
  | Var { link = Some t; _ } -> view t
  | t -> t

let rec defaulted = function
  | Var { empty_origin = true; link = Some Never; _ } -> true
  | Var { link = Some t; _ } -> defaulted t
  | _ -> false

let union xs ys = List.fold_left (fun xs y -> if List.mem y xs then xs else xs @ [ y ]) xs ys

let sources terms = List.map fst terms

(* Only descendants present in a usage participate at a path. A flexible
   variable (or a different constructor) has no descendants. Constructor
   disagreements outside joined fields belong to matching, not to 6a. *)
let descend get terms =
  List.filter_map (fun (u, t) -> Option.map (fun t -> (u, t)) (get (view t))) terms

let heads_may_agree a b =
  match a, b with
  | Num, Num | String, String | Never, Never | Labels _, Labels _ | List _, List _
  | Record _, Record _ -> true
  | Function (ps, _), Function (qs, _) -> List.length ps = List.length qs
  (* Once generalized, a rigid variable can agree with another usage by
     substitution. Only matching can check its relationships elsewhere. *)
  | Rigid _, _ | _, Rigid _ -> true
  | _ -> false

(* [usages] may be the whole file: joins are restricted here to the same
   field AND spec. Its order is preserved for deterministic construction
   and printing. [chosen] must be one of those frozen usage records. *)
let candidate ~usages (chosen : Spec.usage) =
  let peers =
    List.filter
      (fun (u : Spec.usage) -> u.field.id = chosen.field.id && u.spec = chosen.spec)
      usages
  in
  if not (List.exists (fun u -> u == chosen) peers) then
    invalid_arg "Extract.candidate: candidate is not in usages";
  let origins = ref [] and empty_lists = ref [] and joined_records = ref [] in
  let lacks = ref [] in
  let reject path reason terms =
    raise (Reject { usage = chosen; path; reason; contributors = sources terms })
  in
  let note path terms = origins := { path; usages = sources terms } :: !origins in
  let row path terms = function
    | Closed -> Scheme.Closed
    | Row_var _ -> reject path Unconstrained_row terms
    | Rigid_row r ->
        if not (List.mem_assoc r.rigid_row_id !lacks) then
          lacks := (r.rigid_row_id, Names.elements r.rigid_lacks) :: !lacks;
        Scheme.Row_var r.rigid_row_id
  in
  (* An anchor supplies structure. It is absent only inside a field added
     by a positive record join. There the contributing subterms jointly
     supply the field, without inventing any generalization variables.
     [strict] checks agreement of joined field types; consistent variable
     substitutions over the whole usage remain the job of step 6b. *)
  let rec walk strict path polarity anchor terms =
    let concrete = List.filter (fun (_, t) -> match view t with Var _ -> false | _ -> true) terms in
    let informative =
      if polarity = Positive then List.filter (fun (_, t) -> view t <> Never) concrete
      else concrete
    in
    let selected =
      match anchor with
      | Some term -> term
      | None ->
          let informative = if informative = [] then concrete else informative in
          (* An added field may be observed both generically and concretely.
             Prefer the stated generic type; never invent one. *)
          let generic = List.filter (fun (_, t) -> match view t with Rigid _ -> true | _ -> false) informative in
          (match (if generic = [] then informative else generic) with
           | term :: _ -> term
           | [] -> reject path Unconstrained_type terms)
    in
    let selected_ty = view (snd selected) in
    (match selected_ty with Var _ -> reject path Unconstrained_type [ selected ] | _ -> ());
    if strict then
      List.iter
        (fun (_, t) ->
          let t = view t in
          if not (polarity = Positive && t = Never) && not (heads_may_agree selected_ty t) then
            reject path Field_types terms)
        concrete;
    (* Descending from an added field keeps synthesizing its subterms;
       descending from the candidate must never fill its holes from peers. *)
    let child strict step polarity get =
      let anchor = Option.map (fun (u, t) -> (u, Option.get (get (view t)))) anchor in
      walk strict (Path.child path step) polarity anchor (descend get terms)
    in
    let selected_origin () = note path [ selected ] in
    match selected_ty with
    | Var _ -> assert false
    | Num -> selected_origin (); Scheme.Num
    | String -> selected_origin (); Scheme.String
    | Rigid r -> selected_origin (); Scheme.Var r.rigid_id
    | Never ->
        selected_origin ();
        let defaults = List.filter (fun (_, t) -> defaulted t) terms in
        if defaults <> [] then begin
          (match List.rev path with
           | Path.Result :: _ -> reject path Defaulted_result defaults
           | _ -> ());
          empty_lists := { path; usages = sources defaults } :: !empty_lists
        end;
        Scheme.Never
    | Labels _ ->
        let labels = List.filter_map (fun (u, t) -> match view t with Labels l -> Some (u, l) | _ -> None) terms in
        let joined =
          List.fold_left
            (fun set (_, l) ->
              let set = union set (lower_bound l) in
              match polarity, upper_bound l with
              | Positive, Some upper -> union set upper
              | _ -> set)
            [] labels
        in
        if joined = [] then reject path Empty_labels terms;
        if polarity = Positive then
          List.iter
            (fun (_, l) ->
              match upper_bound l with
              | None -> ()
              | Some upper ->
                  let missing = List.filter (fun l -> not (List.mem l upper)) joined in
                  if missing <> [] then reject path (Label_bounds missing) terms)
            labels;
        note path (List.map (fun (u, l) -> (u, Labels l)) labels);
        Scheme.Labels joined
    | List _ ->
        selected_origin ();
        Scheme.List (child strict Path.Element polarity (function List t -> Some t | _ -> None))
    | Function (params, _) ->
        selected_origin ();
        let arity = List.length params in
        let params = List.mapi (fun i _ ->
            child strict (Path.Parameter i) (flip polarity)
              (function Function (ps, _) when List.length ps = arity -> Some (List.nth ps i) | _ -> None)) params
        in
        let result = child strict Path.Result polarity
            (function Function (ps, t) when List.length ps = arity -> Some t | _ -> None)
        in
        Scheme.Function (params, result)
    | Record (fields, tail) ->
        let fields, tail = record_fields fields tail in
        let records = List.filter_map (fun (u, t) ->
            match view t with
            | Record (fs, r) -> Some (u, record_fields fs r)
            | _ -> None) terms
        in
        let field name = function
          | Record (fs, r) -> List.assoc_opt name (fst (record_fields fs r))
          | _ -> None
        in
        let field_names fs = Names.of_list (List.map fst fs) in
        let join = polarity = Positive &&
          List.for_all (fun (_, (_, r)) -> match r with Rigid_row _ -> false | _ -> true) records
        in
        if join then begin
          let exact = List.filter (fun (_, (_, r)) -> r = Closed) records in
          let names = match exact with
            | (_, (fs, _)) :: _ ->
                let expected = field_names fs in
                List.iter (fun (_, (fs, r)) ->
                    let actual = field_names fs in
                    if (r = Closed && not (Names.equal actual expected)) ||
                       not (Names.subset actual expected) then reject path Record_fields terms) records;
                List.map fst fs
            | [] -> List.fold_left (fun names (_, (fs, _)) -> union names (List.map fst fs)) [] records
          in
          note path (List.map (fun (u, (fs, r)) -> (u, Record (fs, r))) records);
          joined_records := path :: !joined_records;
          let fields = List.map (fun name ->
              let anchor = Option.bind anchor (fun (u, t) -> Option.map (fun t -> (u, t)) (field name (view t))) in
              let t = walk true (Path.child path (Path.Field name)) polarity anchor (descend (field name) terms) in
              (name, t)) names
          in
          Scheme.Record (fields, Scheme.Closed)
        end else begin
          selected_origin ();
          if strict then List.iter (fun (_, (fs, r)) ->
              let expected = field_names fields and actual = field_names fs in
              let agrees = match tail, r with
                | Rigid_row _, _ | _, Rigid_row _ ->
                    (* Generalized row instantiation and relationships are
                       checked by matching, including any lacks failure. *)
                    true
                | Closed, Row_var flexible ->
                    (* A peer's flexible tail can absorb fields, subject
                       to the same lacks invariant as row unification. *)
                    Names.subset actual expected &&
                    Names.is_empty (Names.inter (Names.diff expected actual) flexible.lacks)
                | Closed, Closed -> Names.equal expected actual
                | _ -> false
              in
              if not agrees then reject path Field_types terms) records;
          let tail = row path terms tail in
          let fields = List.map (fun (name, _) ->
              (name, child strict (Path.Field name) polarity (field name))) fields
          in
          Scheme.Record (fields, tail)
        end
  in
  try
    let body = walk false [] Positive (Some (chosen, chosen.ty)) (List.map (fun (u : Spec.usage) -> (u, u.ty)) peers) in
    Ok { usage = chosen; scheme = { Scheme.body; lacks = List.rev !lacks };
         joined_records = List.rev !joined_records; origins = List.rev !origins;
         empty_lists = List.rev !empty_lists }
  with Reject reason -> Error reason

(* Source order is retained. There is deliberately no "first Ok wins":
   even a fully constrained candidate still needs step 6b's matching. *)
let candidates usages = List.map (candidate ~usages) usages

type mismatch_reason =
  | Type_clash
  | Arity of int * int
  | Missing_field of string
  | Extra_field of string
  | Row_lacks of string
  | Fixed_row
  | Labels_outside of string list
  | Infinite_type

type mismatch = {
  candidate : candidate;
  usage : Spec.usage;
  path : Path.t;
  reason : mismatch_reason;
  (* An earlier binding that contributed to this failure, when present. *)
  previous : Path.t option;
}

(* A private constraint graph for ONE usage/candidate comparison. It is
   deliberately separate from Ty and Unify: nothing here can mutate a
   frozen usage, generalize a variable, or widen a candidate label set.

   Matching is encoded as equations with restricted label variables:
     signature S      -> lower = upper = S
     negative usage   -> lower = L-, upper absent
     positive usage   -> lower = L- union L+, upper = L+ (when present)
   Thus solving a label equation implements exactly section 6.4, including
   one consistent label type for repeated signature generalization variables.
   Each positive usage Never is a fresh unconstrained term; signature Never
   and negative usage Never stay concrete. These fresh terms also preserve
   consistency when a signature variable first meets [Never], then [Num]. *)
module Match = struct
  type key = Signature of int | Usage of int | Fresh

  type term =
    | Number | Text | Bottom | Rigid of int
    | Labels of bounds
    | List of term
    | Function of term list * term
    | Record of (string * term) list * row
    | Var of variable
  and variable = { key : key; mutable link : (term * Path.t) option }
  and row = Closed | Rigid_row of int * Names.t | Row_var of row_variable
  and row_variable = {
    row_key : key;
    mutable lacks : Names.t;
    mutable row_link : ((string * term) list * row * Path.t) option;
  }
  and bounds = {
    mutable lower : Names.t;
    mutable upper : Names.t option;
    mutable label_link : bounds option;
    mutable first : Path.t option;
  }

  exception Failure of Path.t * mismatch_reason * Path.t option

  let fail path previous reason = raise (Failure (path, reason, previous))
  let earlier a b = match a with Some _ -> a | None -> b
  let fresh key = Var { key; link = None }
  let fresh_row row_key lacks = Row_var { row_key; lacks; row_link = None }
  let labels lower upper = Labels { lower; upper; label_link = None; first = None }

  let rec repr previous = function
    | Var { link = Some (t, at); _ } -> repr (earlier previous (Some at)) t
    | t -> t, previous

  let rec fields previous fs = function
    | Row_var { row_link = Some (more, rest, at); _ } ->
        fields (earlier previous (Some at)) (fs @ more) rest
    | row -> fs, row, previous

  let rec label_repr l = match l.label_link with None -> l | Some next -> label_repr next
  let names fs = Names.of_list (List.map fst fs)

  type target = Type of variable | Row of row_variable

  let rec occurs target t =
    match fst (repr None t) with
    | Var v -> (match target with Type u -> u == v | Row _ -> false)
    | Number | Text | Bottom | Rigid _ | Labels _ -> false
    | List t -> occurs target t
    | Function (ps, r) -> List.exists (occurs target) ps || occurs target r
    | Record (fs, r) ->
        let fs, r, _ = fields None fs r in
        List.exists (fun (_, t) -> occurs target t) fs ||
        (match target, r with Row u, Row_var v -> u == v | _ -> false)

  let bind path previous v t =
    if occurs (Type v) t then fail path previous Infinite_type;
    v.link <- Some (t, path)

  let bind_row path previous v fs rest =
    if occurs (Row v) (Record (fs, rest)) then fail path previous Infinite_type;
    let added = names fs in
    (match Names.elements (Names.inter added v.lacks) with
     | f :: _ -> fail (Path.child path (Path.Field f)) previous (Row_lacks f)
     | [] -> ());
    let required = Names.union v.lacks added in
    (match rest with
     | Closed -> ()
     | Row_var r -> r.lacks <- Names.union r.lacks required
     | Rigid_row (_, lacks) ->
         (match Names.elements (Names.diff required lacks) with
          | f :: _ -> fail (Path.child path (Path.Field f)) previous (Row_lacks f)
          | [] -> ()));
    v.row_link <- Some (fs, rest, path)

  let merge_labels path previous e a =
    let e = label_repr e and a = label_repr a in
    if e != a then begin
      let lower = Names.union e.lower a.lower in
      let upper = match e.upper, a.upper with
        | Some e, Some a -> Some (Names.inter e a)
        | None, upper | upper, None -> upper
      in
      let previous = earlier previous (earlier e.first a.first) in
      (match upper with
       | Some upper when not (Names.subset lower upper) ->
           fail path previous (Labels_outside (Names.elements (Names.diff lower upper)))
       | _ -> ());
      e.lower <- lower;
      e.upper <- upper;
      e.first <- earlier previous (Some path);
      a.label_link <- Some e
    end

  let rec equate path previous expected actual =
    let expected, previous = repr previous expected in
    let actual, previous = repr previous actual in
    match expected, actual with
    | Var e, Var a when e == a -> ()
    | Var e, _ -> bind path previous e actual
    | _, Var a -> bind path previous a expected
    | Number, Number | Text, Text | Bottom, Bottom -> ()
    | Rigid e, Rigid a when e = a -> ()
    | Labels e, Labels a -> merge_labels path previous e a
    | List e, List a -> equate (Path.child path Path.Element) previous e a
    | Function (pe, re), Function (pa, ra) ->
        if List.length pe <> List.length pa then fail path previous (Arity (List.length pe, List.length pa));
        List.iteri (fun i (e, a) -> equate (Path.child path (Path.Parameter i)) previous e a) (List.combine pe pa);
        equate (Path.child path Path.Result) previous re ra
    | Record (fe, re), Record (fa, ra) ->
        let fe, re, previous = fields previous fe re in
        let fa, ra, previous = fields previous fa ra in
        records path previous (fe, re) (fa, ra)
    | _ -> fail path previous Type_clash

  and records path previous (fe, re) (fa, ra) =
    let only_e = List.filter (fun (f, _) -> not (List.mem_assoc f fa)) fe in
    let only_a = List.filter (fun (f, _) -> not (List.mem_assoc f fe)) fa in
    let missing () = match only_e, only_a with
      | (f, _) :: _, _ -> fail (Path.child path (Path.Field f)) previous (Missing_field f)
      | [], (f, _) :: _ -> fail (Path.child path (Path.Field f)) previous (Extra_field f)
      | [], [] -> ()
    in
    (* In particular, a joined signature row is Closed: a flexible usage
       tail absorbs precisely the unobserved remainder, while an exact
       usage must have identical fields. Binding that tail (rather than
       ignoring it) also checks every later occurrence of the same row. *)
    (match re, ra with
     | Closed, Closed -> missing ()
     | Row_var e, Row_var a when e == a -> missing ()
     | Rigid_row (e, _), Rigid_row (a, _) when e = a -> missing ()
     | Row_var e, (Closed | Rigid_row _) ->
         (match only_e with
          | (f, _) :: _ -> fail (Path.child path (Path.Field f)) previous (Missing_field f)
          | [] -> bind_row path previous e only_a ra)
     | (Closed | Rigid_row _), Row_var a ->
         (match only_a with
          | (f, _) :: _ -> fail (Path.child path (Path.Field f)) previous (Extra_field f)
          | [] -> bind_row path previous a only_e re)
     | Row_var e, Row_var a ->
         (match only_e, only_a with
          | [], _ -> bind_row path previous e only_a ra
          | _, [] -> bind_row path previous a only_e re
          | _ ->
              let rest = fresh_row Fresh Names.empty in
              bind_row path previous e only_a rest;
              bind_row path previous a only_e rest)
     | Rigid_row _, (Closed | Rigid_row _) | Closed, Rigid_row _ ->
         missing ();
         fail path previous Fixed_row);
    List.iter (fun (f, e) -> match List.assoc_opt f fa with
        | Some a -> equate (Path.child path (Path.Field f)) previous e a
        | None -> ()) fe

  let memo table key make =
    match Hashtbl.find_opt table key with
    | Some value -> value
    | None -> let value = make () in Hashtbl.add table key value; value

  let usage root =
    let types = Hashtbl.create 8 and rows = Hashtbl.create 8 in
    let rec copy polarity t = match view t with
      | Ty.Num -> Number
      | Ty.String -> Text
      | Ty.Never -> if polarity = Positive then fresh Fresh else Bottom
      | Ty.Rigid r -> Rigid r.rigid_id
      | Ty.Var v -> memo types v.id (fun () -> fresh (Usage v.id))
      | Ty.Labels l ->
          let lower = Names.of_list (Ty.lower_bound l) in
          let upper = if polarity = Positive then Option.map Names.of_list (Ty.upper_bound l) else None in
          labels (match upper with None -> lower | Some upper -> Names.union lower upper) upper
      | Ty.List t -> List (copy polarity t)
      | Ty.Function (ps, r) -> Function (List.map (copy (flip polarity)) ps, copy polarity r)
      | Ty.Record (fs, r) ->
          let fs, r = Ty.record_fields fs r in
          Record (List.map (fun (f, t) -> f, copy polarity t) fs, copy_row r)
    and copy_row = function
      | Ty.Closed -> Closed
      | Ty.Rigid_row r -> Rigid_row (r.rigid_row_id, r.rigid_lacks)
      | Ty.Row_var r -> memo rows r.row_id (fun () -> fresh_row (Usage r.row_id) r.lacks)
    in
    copy Positive root

  let signature (scheme : Scheme.t) =
    let types = Hashtbl.create 8 and rows = Hashtbl.create 8 in
    let rec copy = function
      | Scheme.Num -> Number
      | Scheme.String -> Text
      | Scheme.Never -> Bottom
      | Scheme.Labels ls -> let set = Names.of_list ls in labels set (Some set)
      | Scheme.Var id -> memo types id (fun () -> fresh (Signature id))
      | Scheme.List t -> List (copy t)
      | Scheme.Function (ps, r) -> Function (List.map copy ps, copy r)
      | Scheme.Record (fs, r) -> Record (List.map (fun (f, t) -> f, copy t) fs, copy_row r)
    and copy_row = function
      | Scheme.Closed -> Closed
      | Scheme.Row_var id -> memo rows id (fun () ->
          fresh_row (Signature id) (Names.of_list (List.assoc id scheme.lacks)))
    in
    copy scheme.body
end

let compatible (candidate : candidate) (usage : Spec.usage) =
  let expected = Match.signature candidate.scheme and actual = Match.usage usage.ty in
  try Match.equate [] None expected actual; Ok () with
  | Match.Failure (path, reason, previous) -> Error { candidate; usage; path; reason; previous }

type attempt_failure = Construction of rejection | Incompatible of mismatch

type conflict =
  | Unused of Core.var
  | No_candidate of Core.var * attempt_failure list

(* Keep every failed candidate's evidence for 6c. A fresh comparison is
   used for each usage, so a failed attempt cannot influence another one. *)
let select (field : Core.var) usages =
  let usages = List.filter (fun (u : Spec.usage) -> u.field.id = field.id) usages in
  let rec check c = function
    | [] -> Ok c
    | u :: rest -> (match compatible c u with Ok () -> check c rest | Error e -> Error e)
  in
  let rec choose failures = function
    | [] -> Error (No_candidate (field, List.rev failures))
    | u :: rest ->
        match candidate ~usages u with
        | Error e -> choose (Construction e :: failures) rest
        | Ok c -> (match check c usages with
            | Ok c -> Ok c
            | Error e -> choose (Incompatible e :: failures) rest)
  in
  match usages with [] -> Error (Unused field) | _ -> choose [] usages

(* ---- Explaining conflicts (step 6c) ----

   A failed selection keeps, for each candidate in source order, why it
   could not be built or which usage it does not cover. The explanation
   picks the most telling of these, then looks at the usages themselves at
   the failing position, to say what each spec observes there (formal core,
   section 8.2). Everything here only reads frozen usages. *)

let spec_use (u : Spec.usage) = { Diagnostic.spec = u.spec_title; at = u.at }

(* A frozen usage's subterm at [path], if it has one there. *)
let rec subterm path t =
  match path, view t with
  | [], t -> Some t
  | Path.Parameter i :: rest, Function (params, _) ->
      Option.bind (List.nth_opt params i) (subterm rest)
  | Path.Result :: rest, Function (_, result) -> subterm rest result
  | Path.Element :: rest, List t -> subterm rest t
  | Path.Field f :: rest, Record (fields, row) ->
      Option.bind (List.assoc_opt f (fst (record_fields fields row))) (subterm rest)
  | _ -> None

let rec scheme_subterm path t =
  match path, t with
  | [], t -> Some t
  | Path.Parameter i :: rest, Scheme.Function (params, _) ->
      Option.bind (List.nth_opt params i) (scheme_subterm rest)
  | Path.Result :: rest, Scheme.Function (_, result) -> scheme_subterm rest result
  | Path.Element :: rest, Scheme.List t -> scheme_subterm rest t
  | Path.Field f :: rest, Scheme.Record (fields, _) ->
      Option.bind (List.assoc_opt f fields) (scheme_subterm rest)
  | _ -> None

(* The first position of a generalization variable, in printing order. *)
let rec first_variable path = function
  | Scheme.Var _ -> Some path
  | Scheme.Num | Scheme.String | Scheme.Never | Scheme.Labels _ -> None
  | Scheme.List t -> first_variable (Path.child path Path.Element) t
  | Scheme.Record (fields, _) ->
      List.find_map (fun (f, t) -> first_variable (Path.child path (Path.Field f)) t) fields
  | Scheme.Function (params, result) ->
      let params = List.mapi (fun i t -> first_variable (Path.child path (Path.Parameter i)) t) params in
      (match List.find_map Fun.id params with
       | Some p -> Some p
       | None -> first_variable (Path.child path Path.Result) result)

let at_path path (u : Spec.usage) = subterm path u.ty
let type_at path u = Option.map Ty.to_string (at_path path u)

(* The label set and record of a usage at [path]. *)
let labels_at path u =
  match Option.map view (at_path path u) with
  | Some (Labels l) -> Some (label_repr l)
  | _ -> None

let record_at path u =
  match Option.map view (at_path path u) with
  | Some (Record (fields, row)) -> Some (record_fields fields row)
  | _ -> None

(* The usages of [field] in [u]'s spec. *)
let peers usages (u : Spec.usage) =
  List.filter (fun (p : Spec.usage) -> p.field.id = u.field.id && p.spec = u.spec) usages

(* Groups the usages by spec, in source order, keeping a spec only if
   [observe] says something about it. *)
let by_spec usages observe =
  let specs =
    List.fold_left (fun acc (u : Spec.usage) -> if List.mem u.spec acc then acc else acc @ [ u.spec ]) [] usages
  in
  List.filter_map
    (fun spec ->
      let mine = List.filter (fun (u : Spec.usage) -> u.spec = spec) usages in
      match List.fold_left (fun acc u -> union acc (observe u)) [] mine with
      | [] -> None
      | observed -> Some ((List.hd mine).spec_title, observed))
    specs

(* A handler among [candidates] that excludes [label], with the usage it
   restricts. *)
let excluding path label candidates =
  List.find_map
    (fun u ->
      Option.bind (labels_at path u) (fun l ->
          List.find_map
            (fun (set, (h : handler)) -> if List.mem label set then None else Some (u, h))
            l.upper))
    candidates

(* A label that one handler excludes: who excludes it, and who observes or
   handles it. [labels] are the labels to try, [handlers] the usages whose
   handlers may exclude them, [observers] those that may observe them. *)
let unhandled ~name path ~labels ~handlers ~observers =
  List.find_map
    (fun label ->
      Option.map
        (fun ((holder : Spec.usage), (h : handler)) ->
          let observes u = Option.fold ~none:false ~some:(fun l -> List.mem label (lower_bound l)) (labels_at path u) in
          let observer, observed =
            match List.find_opt observes observers with
            | Some u -> (u, true)
            | None -> (List.hd observers, false)
          in
          Diagnostic.Unhandled_observation
            { label; handler = { spec = holder.spec_title; at = h.at }; handler_kind = h.kind;
              observer = spec_use observer; observed; where = Path.of_field name path })
        (excluding path label handlers))
    labels

(* What two records at [path] say: for an exact one, its whole field set;
   for an open one, the fields it observes. *)
let is_exact path u = match record_at path u with Some (_, Closed) -> true | _ -> false
let field_names path u = match record_at path u with Some (fields, _) -> List.map fst fields | None -> []

(* A contradiction inside one spec, found while building its candidate. *)
let explain_rejection ~name (r : rejection) =
  let where = Path.of_field name r.path in
  let contributors = if r.contributors = [] then [ r.usage ] else r.contributors in
  match r.reason with
  | Field_types ->
      Some
        (Diagnostic.Join_types
           { spec = r.usage.spec_title; where;
             types =
               List.filter_map
                 (fun (u : Spec.usage) -> Option.map (fun t -> (t, u.at)) (type_at r.path u))
                 contributors })
  | Record_fields ->
      let exact, opened = List.partition (is_exact r.path) contributors in
      (match exact with
       | e1 :: rest ->
           (match List.find_opt (fun e -> field_names r.path e <> field_names r.path e1) rest with
            | Some e2 ->
                Some
                  (Diagnostic.Different_results
                     { where;
                       results =
                         List.map (fun u -> (Option.get (type_at r.path u), spec_use u)) [ e1; e2 ] })
            | None ->
                List.find_map
                  (fun o ->
                    List.find_map
                      (fun f ->
                        if List.mem f (field_names r.path e1) then None
                        else
                          Some
                            (Diagnostic.Incomplete_result
                               { observer = spec_use o; field = f; complete = spec_use e1; where }))
                      (field_names r.path o))
                  opened)
       | [] -> None)
  | Label_bounds labels ->
      unhandled ~name r.path ~labels ~handlers:contributors ~observers:contributors
  | Unconstrained_type | Unconstrained_row | Empty_labels | Defaulted_result -> None

(* The first usage that a candidate does not cover. *)
let explain_mismatch ~name ~usages ~mismatches (m : mismatch) =
  let c = m.candidate and u = m.usage in
  let where path = Path.of_field name path in
  let fallback () =
    Diagnostic.Not_an_instance
      { use = spec_use u; use_type = Ty.to_string u.ty; general = spec_use c.usage;
        general_type = Scheme.to_string c.scheme }
  in
  match m.reason with
  | Labels_outside _ ->
      let path = m.path in
      let candidate_labels =
        match scheme_subterm path c.scheme.body with Some (Scheme.Labels ls) -> ls | _ -> []
      in
      let used_labels = Option.fold ~none:[] ~some:lower_bound (labels_at path u) in
      let mine = peers usages c.usage in
      (* A handler in the usage that excludes a label of the candidate's
         spec, or the other way round (R7). *)
      (match unhandled ~name path ~labels:candidate_labels ~handlers:[ u ] ~observers:mine with
       | Some e -> e
       | None ->
           (match unhandled ~name path ~labels:used_labels ~handlers:mine ~observers:[ u ] with
            | Some e -> e
            | None ->
                (* Otherwise, each spec observes only some of the labels
                   (R26, R28). *)
                let field_usages = List.filter (fun (p : Spec.usage) -> p.field.id = u.field.id) usages in
                let observed p =
                  match labels_at path p with
                  | Some l when Path.negative path -> lower_bound l
                  | Some l -> union (lower_bound l) (Option.value ~default:[] (upper_bound l))
                  | None -> []
                in
                Diagnostic.Split_labels
                  { where = where path; passed = Path.negative path; sides = by_spec field_usages observed }))
  | Missing_field f | Extra_field f ->
      let record = Path.parent m.path in
      if Path.negative record then
        (* Two exact records for one parameter (R2). *)
        Diagnostic.Incompatible_records
          { where = where record;
            records =
              List.filter_map
                (fun (p : Spec.usage) -> Option.map (fun t -> (t, spec_use p)) (type_at record p))
                [ c.usage; u ] }
      else begin
        (* The candidate's record is complete if a usage of its spec
           observes it whole; otherwise it joins what they observe. *)
        let mine = peers usages c.usage in
        let complete = List.find_opt (is_exact record) mine in
        let with_field p = List.find_opt (fun q -> List.mem f (field_names record q)) p in
        match complete, is_exact record u with
        | Some whole, true ->
            Diagnostic.Different_results
              { where = where record;
                results =
                  List.filter_map
                    (fun (p : Spec.usage) -> Option.map (fun t -> (t, spec_use p)) (type_at record p))
                    [ whole; u ] }
        | None, true ->
            (match with_field mine with
             | Some observer ->
                 Diagnostic.Incomplete_result
                   { observer = spec_use observer; field = f; complete = spec_use u; where = where record }
             | None -> fallback ())
        | Some whole, false ->
            Diagnostic.Incomplete_result
              { observer = spec_use u; field = f; complete = spec_use whole; where = where record }
        | None, false ->
            (* Each spec observes only some of the fields (R27). *)
            let field_usages = List.filter (fun (p : Spec.usage) -> p.field.id = u.field.id) usages in
            Diagnostic.Split_fields { where = where record; sides = by_spec field_usages (field_names record) }
      end
  | Type_clash ->
      let generic (m : mismatch) = first_variable [] m.candidate.scheme.body <> None in
      let rigid_in_usage (m : mismatch) =
        match Option.map view (at_path m.path m.usage) with Some (Rigid _) -> true | _ -> false
      in
      let same_variable p q =
        match scheme_subterm p c.scheme.body, scheme_subterm q c.scheme.body with
        | Some (Scheme.Var x), Some (Scheme.Var y) -> x = y
        | _ -> false
      in
      (match m.previous with
       (* A generic candidate relates two positions, and the usage breaks
          the relationship (R10). *)
       | Some earlier when same_variable earlier m.path ->
           (match type_at earlier u, type_at m.path u with
            | Some t1, Some t2 ->
                Diagnostic.Broken_relationship
                  { stated = spec_use c.usage; first = Path.relative earlier; second = Path.relative m.path;
                    user = spec_use u; types = (t1, t2) }
            | _ -> fallback ())
       | _ ->
           if List.for_all (fun m -> generic m && rigid_in_usage m) mismatches && List.length mismatches > 1
           then
             (* Each candidate is generic where it is, and concrete where
                another is generic (R11). *)
             Diagnostic.Partially_generic
               { sides =
                   List.map
                     (fun (m : mismatch) ->
                       ( m.candidate.usage.spec_title,
                         where (Option.get (first_variable [] m.candidate.scheme.body)) ))
                     mismatches }
           else if not (List.exists generic mismatches) then
             (* Only concrete uses, which differ (R1). *)
             let field_usages = List.filter (fun (p : Spec.usage) -> p.field.id = u.field.id) usages in
             let uses =
               List.fold_left
                 (fun acc p ->
                   match type_at m.path p with
                   | Some t when not (List.mem_assoc t acc) -> acc @ [ (t, spec_use p) ]
                   | _ -> acc)
                 [] field_usages
             in
             Diagnostic.Concrete_uses { where = where m.path; uses }
           else fallback ())
  | Arity _ | Row_lacks _ | Fixed_row | Infinite_type -> fallback ()

(* Picks the most telling failure (formal core, section 8.2):
   1. a contradiction inside one spec, which no other spec can fix;
   2. an unconstrained most general use, when the other candidates failed
      only on it (R13, R16);
   3. the first usage that a candidate does not cover. *)
let explain (field : Core.var) usages failures =
  let name = field.name in
  let usages = List.filter (fun (u : Spec.usage) -> u.field.id = field.id) usages in
  let rejections = List.filter_map (function Construction r -> Some r | Incompatible _ -> None) failures in
  let mismatches = List.filter_map (function Incompatible m -> Some m | Construction _ -> None) failures in
  match List.find_map (explain_rejection ~name) rejections with
  | Some conflict -> conflict
  | None ->
      let unconstrained (r : rejection) =
        match r.reason with
        | Unconstrained_type | Unconstrained_row | Empty_labels | Defaulted_result -> true
        | _ -> false
      in
      let open_uses = List.filter unconstrained rejections in
      let only_on_them (m : mismatch) = List.exists (fun (r : rejection) -> r.usage == m.usage) open_uses in
      let unconstrained_at (r : rejection) =
        Diagnostic.Unconstrained
          { use = spec_use r.usage; where = Path.its r.path; parameter = Path.negative r.path }
      in
      (match open_uses, mismatches with
       | r :: _, _ when List.for_all only_on_them mismatches -> unconstrained_at r
       | _, m :: _ -> explain_mismatch ~name ~usages ~mismatches m
       | r :: _, [] -> unconstrained_at r
       | [], [] -> invalid_arg "Extract.explain: no failures")

let diagnostic usages = function
  | Unused field -> Diagnostic.Unused_field { name = field.name; position = field.loc.start_pos }
  | No_candidate (field, failures) ->
      Diagnostic.Extraction_conflict
        { name = field.name; position = field.loc.start_pos; conflict = explain field usages failures }

let field field usages = match select field usages with
  | Ok c -> c
  | Error conflict -> raise (Diagnostic.Error (diagnostic usages conflict))

(* Extraction only: the caller elaborates specs and retains their warnings.
   Preflight all public fields before selection, as required by 7.4. *)
let file (core : Core.file) usages =
  let fields = List.filter_map (fun (b : Core.binding) -> if b.is_field then Some b.var else None) core.bindings in
  List.iter (fun (f : Core.var) ->
      if not (List.exists (fun (u : Spec.usage) -> u.field.id = f.id) usages) then
        raise (Diagnostic.Error (diagnostic usages (Unused f)))) fields;
  List.map (fun f -> field f usages) fields
