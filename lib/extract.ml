(* Candidate signatures (formal core, sections 6.2--6.4). This is step
   6a: a successful candidate is fully constrained, but is NOT yet a
   signature for the field. Step 6b must match every usage against it. *)

open Ty

module Path = struct
  type step = Parameter of int | Result | Element | Field of string
  (* Root first; parameter indices are zero-based, including the implicit
     empty-record parameter of a zero-argument function. *)
  type t = step list

  let child path step = path @ [ step ]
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

let same_head a b =
  match a, b with
  | Num, Num | String, String | Never, Never | Labels _, Labels _ | List _, List _
  | Record _, Record _ -> true
  | Function (ps, _), Function (qs, _) -> List.length ps = List.length qs
  | Rigid a, Rigid b -> a.rigid_id = b.rigid_id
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
          (match (if informative = [] then concrete else informative) with
           | term :: _ -> term
           | [] -> reject path Unconstrained_type terms)
    in
    let selected_ty = view (snd selected) in
    (match selected_ty with Var _ -> reject path Unconstrained_type [ selected ] | _ -> ());
    if strict then
      List.iter
        (fun (_, t) ->
          let t = view t in
          if not (polarity = Positive && t = Never) && not (same_head selected_ty t) then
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
                | (Closed | Rigid_row _), Row_var flexible ->
                    (* A peer's flexible tail can absorb fields, subject
                       to the same lacks invariant as row unification. *)
                    Names.subset actual expected &&
                    Names.is_empty (Names.inter (Names.diff expected actual) flexible.lacks) &&
                    (match tail with
                     | Rigid_row rigid -> Names.subset flexible.lacks rigid.rigid_lacks
                     | _ -> true)
                | Closed, Closed -> Names.equal expected actual
                | Rigid_row a, Rigid_row b ->
                    a.rigid_row_id = b.rigid_row_id && Names.equal expected actual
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
