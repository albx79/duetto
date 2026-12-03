open Duetto.Ty
module U = Duetto.Unify

let failures = ref 0

let fail name fmt =
  incr failures;
  Printf.printf ("FAIL %s\n" ^^ fmt ^^ "\n") name

let var ?(level = 0) () = fresh_var ~level

let tvar_of t =
  match t with
  | Var v -> v
  | _ -> invalid_arg "tvar_of"

let describe = function
  | U.Clash (e, a) -> Printf.sprintf "clash: %s vs %s" (to_string e) (to_string a)
  | U.Infinite t -> Printf.sprintf "infinite: %s" (to_string t)
  | U.Arity (e, a) -> Printf.sprintf "arity: %d vs %d" e a
  | U.Missing_field f -> "missing field: " ^ f
  | U.Extra_field f -> "extra field: " ^ f
  | U.Duplicate_field f -> "duplicate field: " ^ f
  | U.Unhandled_label { label; origin; handler } ->
      Printf.sprintf "unhandled: '%s from %d:%d, %s at %d:%d" label origin.line origin.column
        (match handler.signature with None -> "case" | Some name -> name)
        handler.at.line handler.at.column
  | U.Fixed_row r -> "fixed row: " ^ rigid_row_to_string r

(* [unify e a] must succeed, after which each type in [after] must print
   as given. *)
let check name e a after =
  match U.unify e a with
  | () ->
      List.iter
        (fun (t, expected) ->
          let actual = to_string t in
          if actual <> expected then fail name "  expected: %s\n  actual:   %s" expected actual)
        after
  | exception U.Error f -> fail name "  expected success\n  actual: %s" (describe f)

let check_failure name e a expected =
  match U.unify e a with
  | () -> fail name "  expected: %s\n  actual: success" expected
  | exception U.Error f ->
      let actual = describe f in
      if actual <> expected then fail name "  expected: %s\n  actual:   %s" expected actual

let fn params result = Function (params, result)

let () =
  check "equal types" Num Num [];
  check_failure "different types" Num String "clash: Num vs String";
  check_failure "the clash is reported where the types differ"
    (List (List Num)) (List (List String)) "clash: Num vs String";
  check_failure "the order is expected, then actual" (List String) Num "clash: [String] vs Num";

  let x = var () in
  check "a variable is bound" x Num [ (x, "Num") ];
  let x = var () in
  check "on either side" Num x [ (x, "Num") ];
  let x = var () in
  check "a variable with itself" x x [ (x, "?X") ];

  let x = var () and y = var () in
  check "two variables become one" x y [ (fn [x] y, "(?X) -> X") ];
  U.unify y String;
  check "and are bound together" Num Num [ (x, "String") ];

  let x = var () and y = var () in
  check "functions" (fn [x] x) (fn [Num] y) [ (y, "Num") ];
  check_failure "arity" (fn [Num] Num) (fn [Num; Num] Num) "arity: 1 vs 2";
  check_failure "a parameter that differs" (fn [Num] Num) (fn [String] Num) "clash: Num vs String";
  check_failure "a result that differs" (fn [Num] Num) (fn [Num] String) "clash: Num vs String";

  let x = var () in
  check_failure "infinite list" x (List x) "infinite: [?X]";
  let x = var () in
  check_failure "infinite function, as in x -> x(x)" x (fn [x] Num) "infinite: (?X) -> Num";
  let x = var () in
  check_failure "infinite, through a record" x (Record ([ ("a", x) ], Closed)) "infinite: { a: ?X }";

  (* Levels: a variable reachable from a shallower one moves up to its
     level, so that it is not generalized where that one cannot be. *)
  let shallow = var ~level:1 () and deep = var ~level:5 () in
  U.unify shallow (List deep);
  if (tvar_of deep).level <> 1 then fail "binding lowers the levels inside" "  level %d" (tvar_of deep).level;

  let shallow = var ~level:1 () and deep = var ~level:5 () in
  U.unify deep shallow;
  let merged = match repr deep with Var v -> v | _ -> invalid_arg "merged" in
  if merged.level <> 1 then fail "merging keeps the shallower level" "  level %d" merged.level;

  let shallow = var ~level:1 () and deep = var ~level:5 () in
  U.unify shallow deep;
  let merged = match repr shallow with Var v -> v | _ -> invalid_arg "merged" in
  if merged.level <> 1 then fail "merging keeps the shallower level, either way" "  level %d" merged.level;

  let r = fresh_row ~level:5 ~lacks:(Names.of_list ["a"]) in
  let shallow = var ~level:1 () in
  U.unify shallow (Record ([ ("a", Num) ], r));
  (match r with
   | Row_var rv when rv.row_level = 1 -> ()
   | _ -> fail "binding lowers the levels of rows inside" "  level not lowered");

  (* A generalized variable must be copied before it is unified. *)
  let generic = var ~level:generic_level () in
  (match U.unify generic Num with
   | () -> fail "a generalized variable is not bound" "  it was bound"
   | exception Invalid_argument _ -> ()
   | exception U.Error _ -> fail "a generalized variable is not bound" "  unification failed instead");

  (* ---- Records and rows (formal core, section 3.3) ---- *)
  let row ?(level = 0) lacks = fresh_row ~level ~lacks:(Names.of_list lacks) in
  let rvar_of = function
    | Row_var r -> r
    | Closed | Rigid_row _ -> invalid_arg "rvar_of"
  in
  let check_lacks name r expected =
    let actual = Names.elements (rvar_of r).lacks in
    if actual <> expected then
      fail name "  expected lacks: %s\n  actual lacks:   %s" (String.concat "," expected)
        (String.concat "," actual)
  in
  (* The row a record finally ends with, through any bound rows. *)
  let tail r = snd (record_fields [] r) in
  let unit = Record ([], Closed) in

  (* Exact records: the same fields, in any order. *)
  check "exact records" (Record ([ ("a", Num); ("b", String) ], Closed))
    (Record ([ ("b", String); ("a", Num) ], Closed)) [];
  let x = var () in
  check "field types are unified" (Record ([ ("a", x) ], Closed)) (Record ([ ("a", Num) ], Closed))
    [ (x, "Num") ];
  check_failure "a field the actual record lacks" (Record ([ ("a", Num); ("b", Num) ], Closed))
    (Record ([ ("a", Num) ], Closed)) "missing field: b";
  check_failure "a field the expected record lacks" (Record ([ ("a", Num) ], Closed))
    (Record ([ ("a", Num); ("b", Num) ], Closed)) "extra field: b";
  check_failure "a field type that differs" (Record ([ ("a", Num) ], Closed))
    (Record ([ ("a", String) ], Closed)) "clash: Num vs String";
  check "zero arguments" (fn [unit] Num) (fn [unit] Num) [];
  check_failure "records do not unify with other types" unit Num "clash: {} vs Num";

  (* An open row absorbs the fields it is missing. *)
  let r = row [ "a" ] in
  let open_r = Record ([ ("a", Num) ], r) in
  check "an open record absorbs fields" open_r (Record ([ ("a", Num); ("b", String) ], Closed))
    [ (open_r, "{ a: Num, b: String }") ];
  let r = row [ "a"; "b" ] in
  check_failure "an exact record supplies no fields"
    (Record ([ ("a", Num); ("b", Num) ], r)) (Record ([ ("a", Num) ], Closed)) "missing field: b";
  let r = row [ "b" ] in
  check_failure "an exact record absorbs no fields" (Record ([ ("a", Num) ], Closed))
    (Record ([ ("b", Num) ], r)) "extra field: b";
  let r = row [ "a" ] in
  check "an open record closes" (Record ([ ("a", Num) ], r)) (Record ([ ("a", Num) ], Closed))
    [ (Record ([], r), "{}") ];

  (* Two open rows. *)
  let r1 = row [ "a" ] and r2 = row [ "a"; "b" ] in
  let small = Record ([ ("a", Num) ], r1) and big = Record ([ ("a", Num); ("b", String) ], r2) in
  check "one open record extends another" small big
    [ (fn [small] big, "({ a: Num, b: String, ..?R }) -> { a: Num, b: String, ..R }") ];
  (* Regression: the tail already lacks the fields put in front of it,
     which is not a duplicate (formal core, section 3.3). *)
  check_lacks "the tail keeps its lacks set" r2 [ "a"; "b" ];

  let r1 = row [ "a" ] and r2 = row [ "b" ] in
  let left = Record ([ ("a", Num) ], r1) and right = Record ([ ("b", String) ], r2) in
  check "two open records share a new tail" left right
    [ (fn [left] right, "({ a: Num, b: String, ..?R }) -> { b: String, a: Num, ..R }") ];
  check_lacks "the new tail lacks both sides' fields" (tail r1) [ "a"; "b" ];

  let r = row [ "a" ] in
  check "the same row" (Record ([ ("a", Num) ], r)) (Record ([ ("a", Num) ], r)) [];
  let r = row [ "a"; "b" ] in
  check_failure "the same row with different fields" (Record ([ ("a", Num) ], r))
    (Record ([ ("b", Num) ], r)) "missing field: a";

  (* Merging two rows combines their lacks sets. *)
  let r1 = row [ "a"; "z" ] and r2 = row [ "a" ] in
  U.unify (Record ([ ("a", Num) ], r1)) (Record ([ ("a", Num) ], r2));
  check_lacks "merging combines lacks sets" (tail r1) [ "a"; "z" ];
  check_failure "so the merged row cannot get a field either side lacked" (Record ([], r2))
    (Record ([ ("z", Num) ], row [ "z" ])) "duplicate field: z";

  (* The example at the end of formal core section 3.3: v has type
     { a: Num | ρ }, g has type ({ a: Num | R }) -> { | R }, and projecting
     a from g(v) would give v a second field a. *)
  let rho = row [ "a" ] in
  let v = Record ([ ("a", Num) ], rho) in
  let r_instance = row [ "a" ] in
  let result = var () in
  U.unify (fn [Record ([ ("a", Num) ], r_instance)] (Record ([], r_instance))) (fn [v] result);
  let projected = var () in
  check_failure "projecting a field the row lacks" result
    (Record ([ ("a", projected) ], row [ "a" ])) "duplicate field: a";

  (* Occurs check and levels for rows. *)
  let r = row [] in
  check_failure "a row that would contain itself" (Record ([], r))
    (Record ([ ("a", Record ([], r)) ], Closed)) "infinite: { a: { .. } }";
  let r = row ~level:1 [] and deep = var ~level:5 () in
  U.unify (Record ([], r)) (Record ([ ("a", deep) ], Closed));
  if (tvar_of deep).level <> 1 then
    fail "binding a row lowers the levels inside" "  level %d" (tvar_of deep).level;
  let r1 = row ~level:1 [ "a" ] and r2 = row ~level:5 [ "b" ] in
  U.unify (Record ([ ("a", Num) ], r1)) (Record ([ ("b", Num) ], r2));
  (match tail r2 with
   | Row_var t when t.row_level = 1 -> ()
   | _ -> fail "a new tail takes the shallower level" "  wrong level");

  let generic = row ~level:generic_level [] in
  (match U.unify (Record ([], generic)) unit with
   | () -> fail "a generalized row is not bound" "  it was bound"
   | exception Invalid_argument _ -> ()
   | exception U.Error _ -> fail "a generalized row is not bound" "  unification failed instead");

  (* ---- Label sets and Never (formal core, section 3.2) ---- *)
  let at line column = { Duetto.Position.filename = ""; line; column } in
  let case line column = { at = at line column; signature = None } in
  let labels ?(lower = []) ?(upper = []) () =
    fresh_labels
      ~lower:(List.map (fun (l, (line, column)) -> (l, at line column)) lower)
      ~upper:(List.map (fun (set, (line, column)) -> (set, case line column)) upper)
      ()
  in
  let lvar_of = function
    | Labels l -> l
    | _ -> invalid_arg "lvar_of"
  in
  (* Runs [f], which must fail with [expected]. *)
  let check_raises name f expected =
    match f () with
    | () -> fail name "  expected: %s\n  actual: success" expected
    | exception U.Error e ->
        let actual = describe e in
        if actual <> expected then fail name "  expected: %s\n  actual:   %s" expected actual
  in

  let a = labels ~lower:[ ("a", (1, 1)) ] () and b = labels ~lower:[ ("b", (1, 5)) ] () in
  check "merging unions the lower bounds" a b [ (a, "'a | 'b"); (b, "'a | 'b") ];
  let a = labels ~lower:[ ("a", (1, 1)) ] () and handled = labels ~upper:[ ([ "a"; "b" ], (2, 1)) ] () in
  check "a label that is handled" handled a [ (handled, "'a") ];
  let c = labels ~lower:[ ("c", (1, 5)) ] () and handled = labels ~upper:[ ([ "a"; "b" ], (2, 3)) ] () in
  check_failure "a label that is not handled" handled c "unhandled: 'c from 1:5, case at 2:3";
  let c = labels ~lower:[ ("c", (1, 5)) ] () and handled = labels ~upper:[ ([ "a"; "b" ], (2, 3)) ] () in
  check_failure "in either order" c handled "unhandled: 'c from 1:5, case at 2:3";
  let c = labels ~lower:[ ("c", (1, 1)) ] () in
  let handled = labels ~upper:[ ([ "a"; "b"; "c" ], (2, 1)); ([ "a"; "b" ], (3, 1)) ] () in
  check_failure "the case that excludes the label is named" handled c
    "unhandled: 'c from 1:1, case at 3:1";
  let one = labels ~upper:[ ([ "a"; "b" ], (2, 1)) ] () and other = labels ~upper:[ ([ "b"; "c" ], (3, 1)) ] () in
  check "merging intersects the upper bounds" one other [ (one, "'b") ];
  let a = labels ~lower:[ ("a", (1, 1)) ] () in
  check "a label set with itself" a a [ (a, "'a") ];

  let x = var () and a = labels ~lower:[ ("a", (1, 1)) ] () in
  check "a type variable can be a label set" x a [ (x, "'a") ];
  check "and then merges like one" x (labels ~lower:[ ("b", (1, 5)) ] ()) [ (x, "'a | 'b") ];
  check_failure "a label set is not another type" (labels ~lower:[ ("a", (1, 1)) ] ()) Num
    "clash: 'a vs Num";
  let a = labels ~lower:[ ("a", (1, 1)) ] () and b = labels ~lower:[ ("b", (1, 5)) ] () in
  check "inside lists" (List a) (List b) [ (List a, "['a | 'b]") ];

  (* Raising a bound runs the check too. *)
  let l = labels ~lower:[ ("a", (1, 1)); ("b", (1, 5)) ] () in
  check_raises "a case that handles too few labels"
    (fun () -> U.add_upper (lvar_of l) [ "a" ] (case 4 1))
    "unhandled: 'b from 1:5, case at 4:1";
  let l = labels ~upper:[ ([ "a" ], (4, 1)) ] () in
  check_raises "a label that reaches a case" (fun () -> U.add_lower (lvar_of l) "b" (at 1 5))
    "unhandled: 'b from 1:5, case at 4:1";
  let l = labels ~lower:[ ("a", (1, 1)) ] () in
  U.add_lower (lvar_of l) "a" (at 9 9);
  if (lvar_of l).lower <> [ ("a", at 1 1) ] then
    fail "a label keeps where it first came from" "  origin replaced";

  (* Merged variables share their bounds from then on. *)
  let one = labels () and other = labels ~lower:[ ("b", (1, 5)) ] () in
  U.unify one other;
  check_raises "a bound added to one side of a merge"
    (fun () -> U.add_upper (lvar_of one) [ "a" ] (case 4 1))
    "unhandled: 'b from 1:5, case at 4:1";

  check "Never" Never Never [];
  check_failure "Never is not another type" Never Num "clash: Never vs Num";
  let x = var () in
  check "a type variable can be Never" x Never [ (x, "Never") ];

  (* ---- Rigid variables (formal core, sections 3.3 and 5.2) ---- *)
  let rigid name = fresh_rigid ~name ~scope:"this spec" in
  let rigid_row ?name lacks = fresh_rigid_row ?name ~lacks:(Names.of_list lacks) ~scope:"this spec" () in
  let a = rigid "A" in
  check "a rigid variable equals itself" (fn [a] a) (fn [a] a) [];
  check_failure "and nothing else" a Num "clash: A vs Num";
  check_failure "not even another rigid variable" a (rigid "B") "clash: A vs B";
  check_failure "inside a type" (List Num) (List a) "clash: Num vs A";
  let x = var () in
  check "a flexible variable can be a rigid one" x a [ (x, "A") ];
  (* Case R15: a label set is not a rigid variable. *)
  check_failure "a label set is not a rigid variable" a (labels ~lower:[ ("a", (1, 1)) ] ())
    "clash: A vs 'a";

  (* A rigid row stands for fixed but unknown fields: as in case A3,
     projecting a field it has works... *)
  let p = Record ([ ("name", String) ], rigid_row [ "name" ]) in
  let x = var () in
  check "projecting from a rigid row" (Record ([ ("name", x) ], row [ "name" ])) p [ (x, "String") ];
  (* ...but it cannot supply a field it does not show, *)
  check_failure "a rigid row supplies no fields" (Record ([ ("age", var ()) ], row [ "age" ])) p
    "missing field: age";
  (* absorb one, *)
  let r = rigid_row [ "a" ] in
  check_failure "a rigid row absorbs no fields" (Record ([ ("a", Num) ], r))
    (Record ([ ("a", Num); ("b", Num) ], row [ "a"; "b" ])) "extra field: b";
  (* or be closed, or be another rigid row. *)
  let r = rigid_row [ "a" ] in
  check_failure "a rigid row is not closed" (Record ([ ("a", Num) ], r)) (Record ([ ("a", Num) ], Closed))
    "fixed row: ..";
  check_failure "nor another rigid row" (Record ([ ("a", Num) ], rigid_row ~name:"R" [ "a" ]))
    (Record ([ ("a", Num) ], rigid_row [ "a" ])) "fixed row: ..R";
  check_failure "a different field is reported first" (Record ([ ("a", Num) ], rigid_row [ "a" ]))
    (Record ([ ("b", Num) ], Closed)) "missing field: a";
  let r = rigid_row [ "a" ] in
  check "a rigid row equals itself" (Record ([ ("a", Num) ], r)) (Record ([ ("a", Num) ], r)) [];

  (* A flexible row can become a rigid one, if the rigid row lacks every
     field the flexible one must lack. *)
  let r = rigid_row ~name:"R" [ "a"; "b" ] in
  let flexible = Record ([ ("a", Num) ], row [ "a" ]) in
  check "a flexible row becomes a rigid one" (Record ([ ("a", Num); ("b", Num) ], r)) flexible
    [ (flexible, "{ a: Num, b: Num, ..R }") ];
  check_failure "not if the rigid row might contain a field the flexible one lacks"
    (Record ([ ("a", Num) ], rigid_row [ "a" ])) (Record ([ ("a", Num) ], row [ "a"; "z" ]))
    "duplicate field: z";

  if !failures > 0 then exit 1 else print_endline "unify tests passed"
