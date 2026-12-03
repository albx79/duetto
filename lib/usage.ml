(* Usage types (formal core, section 5.3): what one occurrence of a field
   in a spec says about the field's type. They are inference types, frozen
   when their spec has been solved: extraction (step 6) only reads them. *)

open Ty

(* An independent copy of a solved type. Every flexible variable, row and
   label set in it is copied, so that defaulting one usage cannot change
   another usage that shared a variable with it, and nothing done later
   can change this one. The copied variables get the generic level, so
   that unifying a usage is caught by Unify.bind as a programming error.
   Rigid variables cannot change, and are shared. *)
let copy t =
  let types = Hashtbl.create 8 and rows = Hashtbl.create 8 and labels = Hashtbl.create 8 in
  let memo table key make =
    match Hashtbl.find_opt table key with
    | Some v -> v
    | None ->
        let v = make () in
        Hashtbl.add table key v;
        v
  in
  let rec copy t =
    match repr t with
    | (Num | String | Never | Rigid _) as t -> t
    | Labels l ->
        let l = label_repr l in
        memo labels l.label_id (fun () ->
            Labels { label_id = fresh_id (); lower = l.lower; upper = l.upper; label_link = None })
    | List t -> List (copy t)
    | Record (fields, row) ->
        let fields, row = record_fields fields row in
        let fields = List.map (fun (f, t) -> (f, copy t)) fields in
        Record (fields, copy_row row)
    | Function (params, result) ->
        let params = List.map copy params in
        Function (params, copy result)
    | Var v ->
        memo types v.id (fun () ->
            Var { id = fresh_id (); level = generic_level; link = None; empty_origin = v.empty_origin })
  and copy_row = function
    | (Closed | Rigid_row _) as row -> row
    | Row_var r ->
        memo rows r.row_id (fun () ->
            Row_var { row_id = fresh_id (); row_level = generic_level; lacks = r.lacks; row_link = None })
  in
  copy t

(* A flexible variable that comes from an empty list, and occurs only at
   positive positions of the usage, becomes Never: the spec observed an
   empty list there, and Never is the least type consistent with that
   (formal core, section 5.3). *)
let default_empty_lists t =
  let seen = Hashtbl.create 8 in
  let note v polarity =
    let positive, negative =
      match Hashtbl.find_opt seen v.id with
      | Some (_, p, n) -> (p, n)
      | None -> (false, false)
    in
    Hashtbl.replace seen v.id
      (v, positive || polarity = Positive, negative || polarity = Negative)
  in
  let rec walk polarity t =
    match repr t with
    | Num | String | Never | Labels _ | Rigid _ -> ()
    | List t -> walk polarity t
    | Record (fields, row) ->
        let fields, _ = record_fields fields row in
        List.iter (fun (_, t) -> walk polarity t) fields
    | Function (params, result) ->
        List.iter (walk (flip polarity)) params;
        walk polarity result
    | Var v -> note v polarity
  in
  walk Positive t;
  Hashtbl.iter
    (fun _ (v, positive, negative) ->
      if v.empty_origin && positive && not negative then v.link <- Some Never)
    seen

(* The usage type of a solved type. *)
let freeze t =
  let t = copy t in
  default_empty_lists t;
  t

(* ---- Printing, in the notation of the formal core's section 8 ---- *)

(* A letter with a circumflex, as the formal core writes rigid variables:
   one character where Unicode has one (\u{e2}), otherwise the letter and
   a combining circumflex (b\u{302}). This is each letter's NFC form. *)
let hat letter =
  match letter with
  | 'a' -> "\u{e2}"
  | 'c' -> "\u{109}"
  | 'e' -> "\u{ea}"
  | 'g' -> "\u{11d}"
  | 'h' -> "\u{125}"
  | 'i' -> "\u{ee}"
  | 'j' -> "\u{135}"
  | 'o' -> "\u{f4}"
  | 's' -> "\u{15d}"
  | 'u' -> "\u{fb}"
  | 'w' -> "\u{175}"
  | 'y' -> "\u{177}"
  | 'z' -> "\u{1e91}"
  | c -> String.make 1 c ^ "\u{302}"

let greek =
  [| "\u{3b1}"; "\u{3b2}"; "\u{3b3}"; "\u{3b4}"; "\u{3b5}"; "\u{3b6}"; "\u{3b7}"; "\u{3b8}" |]

let flexible_name n =
  if n < Array.length greek then greek.(n) else greek.(0) ^ string_of_int n

let rigid_name n = if n < 26 then hat (Char.chr (Char.code 'a' + n)) else hat 'a' ^ string_of_int n

let rho = "\u{3c1}"
let rho_hat = "\u{3c1}\u{302}"

(* Prints usage types with one naming, as in the usage column of the
   formal core's tables: flexible variables are α, β, ..., rigid ones \u{e2},
   b\u{302}, ...; rows are \u{3c1} and \u{3c1}\u{302}, numbered from 1 when there are
   several; a label position is the pair of its bounds, as in
   ({'a}, {'a, 'b}), with \u{22a4} for any label; a closed row is \u{2205}. *)
let to_strings ts =
  (* Rows are numbered only if there are several, so count them first. *)
  let flexible_rows = ref [] and rigid_rows = ref [] in
  let rec count t =
    match repr t with
    | Num | String | Never | Labels _ | Rigid _ | Var _ -> ()
    | List t -> count t
    | Record (fields, row) ->
        let fields, row = record_fields fields row in
        List.iter (fun (_, t) -> count t) fields;
        (match row with
         | Closed -> ()
         | Row_var r ->
             if not (List.mem r.row_id !flexible_rows) then flexible_rows := r.row_id :: !flexible_rows
         | Rigid_row r ->
             if not (List.mem r.rigid_row_id !rigid_rows) then rigid_rows := r.rigid_row_id :: !rigid_rows)
    | Function (params, result) ->
        List.iter count params;
        count result
  in
  List.iter count ts;
  let namer make =
    let names = Hashtbl.create 8 in
    fun id ->
      match Hashtbl.find_opt names id with
      | Some name -> name
      | None ->
          let name = make (Hashtbl.length names) in
          Hashtbl.add names id name;
          name
  in
  let row_namer base total =
    namer (fun n -> if total = 1 then base else base ^ string_of_int (n + 1))
  in
  let flexible_type = namer flexible_name and rigid_type = namer rigid_name in
  let flexible_row = row_namer rho (List.length !flexible_rows) in
  let rigid_row = row_namer rho_hat (List.length !rigid_rows) in
  let label_set = function
    | [] -> "\u{2205}"
    | labels -> "{" ^ String.concat ", " (List.map (fun l -> "'" ^ l) labels) ^ "}"
  in
  let print t =
    (* A buffer, so that names are given in printing order. *)
    let buffer = Buffer.create 64 in
    let add = Buffer.add_string buffer in
    let add_list f items = List.iteri (fun i item -> if i > 0 then add ", "; f item) items in
    let rec ty t =
      match repr t with
      | Num -> add "Num"
      | String -> add "String"
      | Never -> add "Never"
      | Labels l ->
          add "(";
          add (label_set (lower_bound l));
          add ", ";
          add (match upper_bound l with None -> "\u{22a4}" | Some upper -> label_set upper);
          add ")"
      | List t ->
          add "[";
          ty t;
          add "]"
      | Record (fields, row) ->
          let fields, row = record_fields fields row in
          add "{ ";
          add_list (fun (f, t) -> add f; add ": "; ty t) fields;
          if fields <> [] then add " ";
          add "| ";
          add
            (match row with
             | Closed -> "\u{2205}"
             | Row_var r -> flexible_row r.row_id
             | Rigid_row r -> rigid_row r.rigid_row_id);
          add " }"
      | Function (params, result) ->
          add "(";
          (match List.map repr params with
           | [ Record (fields, row) ] when record_fields fields row = ([], Closed) -> ()
           | _ -> add_list ty params);
          add ") -> ";
          ty result
      | Var v -> add (flexible_type v.id)
      | Rigid r -> add (rigid_type r.rigid_id)
    in
    ty t;
    Buffer.contents buffer
  in
  List.map print ts
