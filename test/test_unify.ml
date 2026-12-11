open Duetto.Ty
module U = Duetto.Unify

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
  | U.Unhandled_label { label; origin; handler; _ } ->
      Printf.sprintf "unhandled: '%s from %s, %s at %d:%d" label
        (match origin with
         | Duetto.Diagnostic.At p -> Printf.sprintf "%d:%d" p.line p.column
         | Duetto.Diagnostic.Passed { where; _ } -> where)
        (match handler.kind with
         | Duetto.Diagnostic.Case -> "case"
         | Duetto.Diagnostic.Ensure -> "ensure"
         | Duetto.Diagnostic.Signature name -> name
         | Duetto.Diagnostic.Result_of { field; _ } -> "result of " ^ field)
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
          Alcotest.(check string) name expected actual)
        after
  | exception U.Error f -> Alcotest.failf "%s: expected success; actual: %s" name (describe f)

let check_failure name e a expected =
  match U.unify e a with
  | () -> Alcotest.failf "%s: expected %s; actual: success" name expected
  | exception U.Error f ->
      let actual = describe f in
      Alcotest.(check string) name expected actual

let fn params result = Function (params, result)

(* [unify_at_path e a] must fail with [expected] at [path]. *)
let check_path e a expected path =
  match U.unify_at_path e a with
  | () -> Alcotest.failf "expected %s; actual: success" expected
  | exception U.Error_at (f, actual_path) ->
      Alcotest.(check string) "failure" expected (describe f);
      Alcotest.(check string) "path" (Duetto.Path.to_string path) (Duetto.Path.to_string actual_path)

let row ?(level = 0) lacks = fresh_row ~level ~lacks:(Names.of_list lacks)
let rvar_of = function Row_var r -> r | Closed | Rigid_row _ -> invalid_arg "rvar_of"
let check_lacks name r expected =
  Alcotest.(check (list string)) name expected (Names.elements (rvar_of r).lacks)
let tail r = snd (record_fields [] r)
let unit = Record ([], Closed)
let at line column = { Duetto.Position.filename = ""; line; column }
let case line column = { at = at line column; kind = Duetto.Diagnostic.Case }
let labels ?(lower = []) ?(upper = []) () =
  fresh_labels
    ~lower:(List.map (fun (l, (line, column)) -> (l, at line column)) lower)
    ~upper:(List.map (fun (set, (line, column)) -> (set, case line column)) upper) ()
let lvar_of = function Labels l -> l | _ -> invalid_arg "lvar_of"
let check_raises name f expected =
  match f () with
  | () -> Alcotest.failf "%s: expected error %s" name expected
  | exception U.Error e -> Alcotest.(check string) name expected (describe e)
let rigid name = fresh_rigid ~name ~scope:"this spec"
let rigid_row ?name lacks = fresh_rigid_row ?name ~lacks:(Names.of_list lacks) ~scope:"this spec" ()

let () =
  Alcotest.run "unify" [ ("unify", [
    Alcotest.test_case "equal types" `Quick (fun () ->
      check "equal types" Num Num []);
    Alcotest.test_case "different types" `Quick (fun () ->
      check_failure "different types" Num String "clash: Num vs String");
    Alcotest.test_case "the clash is reported where the types differ" `Quick (fun () ->
      check_failure "the clash is reported where the types differ"
          (List (List Num)) (List (List String)) "clash: Num vs String");
    Alcotest.test_case "the order is expected, then actual" `Quick (fun () ->
      check_failure "the order is expected, then actual" (List String) Num "clash: [String] vs Num");
    Alcotest.test_case "a variable is bound" `Quick (fun () ->
      let x = var () in
      check "a variable is bound" x Num [ (x, "Num") ]);
    Alcotest.test_case "on either side" `Quick (fun () ->
      let x = var () in
      check "on either side" Num x [ (x, "Num") ]);
    Alcotest.test_case "a variable with itself" `Quick (fun () ->
      let x = var () in
      check "a variable with itself" x x [ (x, "?X") ]);
    Alcotest.test_case "two variables become one" `Quick (fun () ->
      let x = var () and y = var () in
      check "two variables become one" x y [ (fn [x] y, "(?X) -> X") ];
      U.unify y String;
      check "and are bound together" Num Num [ (x, "String") ]);
    Alcotest.test_case "functions" `Quick (fun () ->
      let x = var () and y = var () in
      check "functions" (fn [x] x) (fn [Num] y) [ (y, "Num") ]);
    Alcotest.test_case "arity" `Quick (fun () ->
      check_failure "arity" (fn [Num] Num) (fn [Num; Num] Num) "arity: 1 vs 2");
    Alcotest.test_case "a parameter that differs" `Quick (fun () ->
      check_failure "a parameter that differs" (fn [Num] Num) (fn [String] Num) "clash: Num vs String");
    Alcotest.test_case "a result that differs" `Quick (fun () ->
      check_failure "a result that differs" (fn [Num] Num) (fn [Num] String) "clash: Num vs String");
    Alcotest.test_case "infinite list" `Quick (fun () ->
      let x = var () in
      check_failure "infinite list" x (List x) "infinite: [?X]");
    Alcotest.test_case "infinite function, as in x -> x(x)" `Quick (fun () ->
      let x = var () in
      check_failure "infinite function, as in x -> x(x)" x (fn [x] Num) "infinite: (?X) -> Num");
    Alcotest.test_case "infinite, through a record" `Quick (fun () ->
      let x = var () in
      check_failure "infinite, through a record" x (Record ([ ("a", x) ], Closed)) "infinite: { a: ?X }");
    Alcotest.test_case "binding lowers the levels inside" `Quick (fun () ->
      (* Levels: a variable reachable from a shallower one moves up to its
           level, so that it is not generalized where that one cannot be. *)
      let shallow = var ~level:1 () and deep = var ~level:5 () in
      U.unify shallow (List deep);
      Alcotest.(check int) "binding lowers the levels inside" 1 (tvar_of deep).level);
    Alcotest.test_case "merging keeps the shallower level" `Quick (fun () ->
      let shallow = var ~level:1 () and deep = var ~level:5 () in
      U.unify deep shallow;
      let merged = match repr deep with Var v -> v | _ -> invalid_arg "merged" in
      Alcotest.(check int) "merging keeps the shallower level" 1 merged.level);
    Alcotest.test_case "merging keeps the shallower level, either way" `Quick (fun () ->
      let shallow = var ~level:1 () and deep = var ~level:5 () in
      U.unify shallow deep;
      let merged = match repr shallow with Var v -> v | _ -> invalid_arg "merged" in
      Alcotest.(check int) "merging keeps the shallower level, either way" 1 merged.level);
    Alcotest.test_case "binding lowers the levels of rows inside" `Quick (fun () ->
      let r = fresh_row ~level:5 ~lacks:(Names.of_list ["a"]) in
      let shallow = var ~level:1 () in
      U.unify shallow (Record ([ ("a", Num) ], r));
      (match r with
         | Row_var rv when rv.row_level = 1 -> ()
         | _ -> Alcotest.fail "level not lowered"));
    Alcotest.test_case "a generalized variable is not bound" `Quick (fun () ->
      (* A generalized variable must be copied before it is unified. *)
      let generic = var ~level:generic_level () in
      (match U.unify generic Num with
         | () -> Alcotest.fail "it was bound"
         | exception Invalid_argument _ -> ()
         | exception U.Error _ -> Alcotest.fail "unification failed instead"));
    Alcotest.test_case "exact records" `Quick (fun () ->
      (* ---- Records and rows (formal core, section 3.3) ---- *)
      (* Exact records: the same fields, in any order. *)
      check "exact records" (Record ([ ("a", Num); ("b", String) ], Closed))
          (Record ([ ("b", String); ("a", Num) ], Closed)) []);
    Alcotest.test_case "field types are unified" `Quick (fun () ->
      let x = var () in
      check "field types are unified" (Record ([ ("a", x) ], Closed)) (Record ([ ("a", Num) ], Closed))
          [ (x, "Num") ]);
    Alcotest.test_case "a field the actual record lacks" `Quick (fun () ->
      check_failure "a field the actual record lacks" (Record ([ ("a", Num); ("b", Num) ], Closed))
          (Record ([ ("a", Num) ], Closed)) "missing field: b");
    Alcotest.test_case "a field the expected record lacks" `Quick (fun () ->
      check_failure "a field the expected record lacks" (Record ([ ("a", Num) ], Closed))
          (Record ([ ("a", Num); ("b", Num) ], Closed)) "extra field: b");
    Alcotest.test_case "a field type that differs" `Quick (fun () ->
      check_failure "a field type that differs" (Record ([ ("a", Num) ], Closed))
          (Record ([ ("a", String) ], Closed)) "clash: Num vs String");
    Alcotest.test_case "zero arguments" `Quick (fun () ->
      check "zero arguments" (fn [unit] Num) (fn [unit] Num) []);
    Alcotest.test_case "records do not unify with other types" `Quick (fun () ->
      check_failure "records do not unify with other types" unit Num "clash: {} vs Num");
    Alcotest.test_case "an open record absorbs fields" `Quick (fun () ->
      (* An open row absorbs the fields it is missing. *)
      let r = row [ "a" ] in
      let open_r = Record ([ ("a", Num) ], r) in
      check "an open record absorbs fields" open_r (Record ([ ("a", Num); ("b", String) ], Closed))
          [ (open_r, "{ a: Num, b: String }") ]);
    Alcotest.test_case "an exact record supplies no fields" `Quick (fun () ->
      let r = row [ "a"; "b" ] in
      check_failure "an exact record supplies no fields"
          (Record ([ ("a", Num); ("b", Num) ], r)) (Record ([ ("a", Num) ], Closed)) "missing field: b");
    Alcotest.test_case "an exact record absorbs no fields" `Quick (fun () ->
      let r = row [ "b" ] in
      check_failure "an exact record absorbs no fields" (Record ([ ("a", Num) ], Closed))
          (Record ([ ("b", Num) ], r)) "extra field: b");
    Alcotest.test_case "an open record closes" `Quick (fun () ->
      let r = row [ "a" ] in
      check "an open record closes" (Record ([ ("a", Num) ], r)) (Record ([ ("a", Num) ], Closed))
          [ (Record ([], r), "{}") ]);
    Alcotest.test_case "one open record extends another" `Quick (fun () ->
      (* Two open rows. *)
      let r1 = row [ "a" ] and r2 = row [ "a"; "b" ] in
      let small = Record ([ ("a", Num) ], r1) and big = Record ([ ("a", Num); ("b", String) ], r2) in
      check "one open record extends another" small big
          [ (fn [small] big, "({ a: Num, b: String, ..?R }) -> { a: Num, b: String, ..R }") ];
      (* Regression: the tail already lacks the fields put in front of it,
           which is not a duplicate (formal core, section 3.3). *)
      check_lacks "the tail keeps its lacks set" r2 [ "a"; "b" ]);
    Alcotest.test_case "two open records share a new tail" `Quick (fun () ->
      let r1 = row [ "a" ] and r2 = row [ "b" ] in
      let left = Record ([ ("a", Num) ], r1) and right = Record ([ ("b", String) ], r2) in
      check "two open records share a new tail" left right
          [ (fn [left] right, "({ a: Num, b: String, ..?R }) -> { b: String, a: Num, ..R }") ];
      check_lacks "the new tail lacks both sides' fields" (tail r1) [ "a"; "b" ]);
    Alcotest.test_case "the same row" `Quick (fun () ->
      let r = row [ "a" ] in
      check "the same row" (Record ([ ("a", Num) ], r)) (Record ([ ("a", Num) ], r)) []);
    Alcotest.test_case "the same row with different fields" `Quick (fun () ->
      let r = row [ "a"; "b" ] in
      check_failure "the same row with different fields" (Record ([ ("a", Num) ], r))
          (Record ([ ("b", Num) ], r)) "missing field: a");
    Alcotest.test_case "merging combines lacks sets" `Quick (fun () ->
      (* Merging two rows combines their lacks sets. *)
      let r1 = row [ "a"; "z" ] and r2 = row [ "a" ] in
      U.unify (Record ([ ("a", Num) ], r1)) (Record ([ ("a", Num) ], r2));
      check_lacks "merging combines lacks sets" (tail r1) [ "a"; "z" ];
      check_failure "so the merged row cannot get a field either side lacked" (Record ([], r2))
          (Record ([ ("z", Num) ], row [ "z" ])) "duplicate field: z");
    Alcotest.test_case "projecting a field the row lacks" `Quick (fun () ->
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
          (Record ([ ("a", projected) ], row [ "a" ])) "duplicate field: a");
    Alcotest.test_case "a row that would contain itself" `Quick (fun () ->
      (* Occurs check and levels for rows. *)
      let r = row [] in
      check_failure "a row that would contain itself" (Record ([], r))
          (Record ([ ("a", Record ([], r)) ], Closed)) "infinite: { a: { .. } }");
    Alcotest.test_case "binding a row lowers the levels inside" `Quick (fun () ->
      let r = row ~level:1 [] and deep = var ~level:5 () in
      U.unify (Record ([], r)) (Record ([ ("a", deep) ], Closed));
      Alcotest.(check int) "binding a row lowers the levels inside" 1 (tvar_of deep).level);
    Alcotest.test_case "a new tail takes the shallower level" `Quick (fun () ->
      let r1 = row ~level:1 [ "a" ] and r2 = row ~level:5 [ "b" ] in
      U.unify (Record ([ ("a", Num) ], r1)) (Record ([ ("b", Num) ], r2));
      (match tail r2 with
         | Row_var t when t.row_level = 1 -> ()
         | _ -> Alcotest.fail "wrong level"));
    Alcotest.test_case "a generalized row is not bound" `Quick (fun () ->
      let generic = row ~level:generic_level [] in
      (match U.unify (Record ([], generic)) unit with
         | () -> Alcotest.fail "it was bound"
         | exception Invalid_argument _ -> ()
         | exception U.Error _ -> Alcotest.fail "unification failed instead"));
    Alcotest.test_case "merging unions the lower bounds" `Quick (fun () ->
      (* ---- Label sets and Never (formal core, section 3.2) ---- *)
      let a = labels ~lower:[ ("a", (1, 1)) ] () and b = labels ~lower:[ ("b", (1, 5)) ] () in
      check "merging unions the lower bounds" a b [ (a, "'a | 'b"); (b, "'a | 'b") ]);
    Alcotest.test_case "a label that is handled" `Quick (fun () ->
      let a = labels ~lower:[ ("a", (1, 1)) ] () and handled = labels ~upper:[ ([ "a"; "b" ], (2, 1)) ] () in
      check "a label that is handled" handled a [ (handled, "'a") ]);
    Alcotest.test_case "a label that is not handled" `Quick (fun () ->
      let c = labels ~lower:[ ("c", (1, 5)) ] () and handled = labels ~upper:[ ([ "a"; "b" ], (2, 3)) ] () in
      check_failure "a label that is not handled" handled c "unhandled: 'c from 1:5, case at 2:3");
    Alcotest.test_case "in either order" `Quick (fun () ->
      let c = labels ~lower:[ ("c", (1, 5)) ] () and handled = labels ~upper:[ ([ "a"; "b" ], (2, 3)) ] () in
      check_failure "in either order" c handled "unhandled: 'c from 1:5, case at 2:3");
    Alcotest.test_case "the case that excludes the label is named" `Quick (fun () ->
      let c = labels ~lower:[ ("c", (1, 1)) ] () in
      let handled = labels ~upper:[ ([ "a"; "b"; "c" ], (2, 1)); ([ "a"; "b" ], (3, 1)) ] () in
      check_failure "the case that excludes the label is named" handled c
          "unhandled: 'c from 1:1, case at 3:1");
    Alcotest.test_case "merging intersects the upper bounds" `Quick (fun () ->
      let one = labels ~upper:[ ([ "a"; "b" ], (2, 1)) ] () and other = labels ~upper:[ ([ "b"; "c" ], (3, 1)) ] () in
      check "merging intersects the upper bounds" one other [ (one, "'b") ]);
    Alcotest.test_case "a label set with itself" `Quick (fun () ->
      let a = labels ~lower:[ ("a", (1, 1)) ] () in
      check "a label set with itself" a a [ (a, "'a") ]);
    Alcotest.test_case "a type variable can be a label set" `Quick (fun () ->
      let x = var () and a = labels ~lower:[ ("a", (1, 1)) ] () in
      check "a type variable can be a label set" x a [ (x, "'a") ];
      check "and then merges like one" x (labels ~lower:[ ("b", (1, 5)) ] ()) [ (x, "'a | 'b") ]);
    Alcotest.test_case "a label set is not another type" `Quick (fun () ->
      check_failure "a label set is not another type" (labels ~lower:[ ("a", (1, 1)) ] ()) Num
          "clash: 'a vs Num");
    Alcotest.test_case "inside lists" `Quick (fun () ->
      let a = labels ~lower:[ ("a", (1, 1)) ] () and b = labels ~lower:[ ("b", (1, 5)) ] () in
      check "inside lists" (List a) (List b) [ (List a, "['a | 'b]") ]);
    Alcotest.test_case "a case that handles too few labels" `Quick (fun () ->
      (* Raising a bound runs the check too. *)
      let l = labels ~lower:[ ("a", (1, 1)); ("b", (1, 5)) ] () in
      check_raises "a case that handles too few labels"
          (fun () -> U.add_upper (lvar_of l) [ "a" ] (case 4 1))
          "unhandled: 'b from 1:5, case at 4:1");
    Alcotest.test_case "a label that reaches a case" `Quick (fun () ->
      let l = labels ~upper:[ ([ "a" ], (4, 1)) ] () in
      check_raises "a label that reaches a case" (fun () -> U.add_lower (lvar_of l) "b" (at 1 5))
          "unhandled: 'b from 1:5, case at 4:1");
    Alcotest.test_case "a label keeps where it first came from" `Quick (fun () ->
      let l = labels ~lower:[ ("a", (1, 1)) ] () in
      U.add_lower (lvar_of l) "a" (at 9 9);
      Alcotest.(check bool) "a label keeps where it first came from" true
        ((lvar_of l).lower = [ ("a", Duetto.Diagnostic.At (at 1 1)) ]));
    Alcotest.test_case "a bound added to one side of a merge" `Quick (fun () ->
      (* Merged variables share their bounds from then on. *)
      let one = labels () and other = labels ~lower:[ ("b", (1, 5)) ] () in
      U.unify one other;
      check_raises "a bound added to one side of a merge"
          (fun () -> U.add_upper (lvar_of one) [ "a" ] (case 4 1))
          "unhandled: 'b from 1:5, case at 4:1");
    Alcotest.test_case "Never" `Quick (fun () ->
      check "Never" Never Never []);
    Alcotest.test_case "Never is not another type" `Quick (fun () ->
      check_failure "Never is not another type" Never Num "clash: Never vs Num");
    Alcotest.test_case "a type variable can be Never" `Quick (fun () ->
      let x = var () in
      check "a type variable can be Never" x Never [ (x, "Never") ]);
    Alcotest.test_case "a rigid variable equals itself" `Quick (fun () ->
      let a = rigid "A" in
      check "a rigid variable equals itself" (fn [a] a) (fn [a] a) []);
    Alcotest.test_case "and nothing else" `Quick (fun () ->
      let a = rigid "A" in

      check_failure "and nothing else" a Num "clash: A vs Num");
    Alcotest.test_case "not even another rigid variable" `Quick (fun () ->
      let a = rigid "A" in

      check_failure "not even another rigid variable" a (rigid "B") "clash: A vs B");
    Alcotest.test_case "inside a type" `Quick (fun () ->
      let a = rigid "A" in

      check_failure "inside a type" (List Num) (List a) "clash: Num vs A");
    Alcotest.test_case "a flexible variable can be a rigid one" `Quick (fun () ->
      let a = rigid "A" in
      let x = var () in
      check "a flexible variable can be a rigid one" x a [ (x, "A") ]);
    Alcotest.test_case "a label set is not a rigid variable" `Quick (fun () ->
      let a = rigid "A" in
      (* Case R15: a label set is not a rigid variable. *)
      check_failure "a label set is not a rigid variable" a (labels ~lower:[ ("a", (1, 1)) ] ())
          "clash: A vs 'a");
    Alcotest.test_case "projecting from a rigid row" `Quick (fun () ->
      (* A rigid row stands for fixed but unknown fields: as in case A3,
           projecting a field it has works... *)
      let p = Record ([ ("name", String) ], rigid_row [ "name" ]) in
      let x = var () in
      check "projecting from a rigid row" (Record ([ ("name", x) ], row [ "name" ])) p [ (x, "String") ]);
    Alcotest.test_case "a rigid row supplies no fields" `Quick (fun () ->
      let p = Record ([ ("name", String) ], rigid_row [ "name" ]) in
      (* ...but it cannot supply a field it does not show, *)
      check_failure "a rigid row supplies no fields" (Record ([ ("age", var ()) ], row [ "age" ])) p
          "missing field: age");
    Alcotest.test_case "a rigid row absorbs no fields" `Quick (fun () ->
      (* absorb one, *)
      let r = rigid_row [ "a" ] in
      check_failure "a rigid row absorbs no fields" (Record ([ ("a", Num) ], r))
          (Record ([ ("a", Num); ("b", Num) ], row [ "a"; "b" ])) "extra field: b");
    Alcotest.test_case "a rigid row is not closed" `Quick (fun () ->
      (* or be closed, or be another rigid row. *)
      let r = rigid_row [ "a" ] in
      check_failure "a rigid row is not closed" (Record ([ ("a", Num) ], r)) (Record ([ ("a", Num) ], Closed))
          "fixed row: ..");
    Alcotest.test_case "nor another rigid row" `Quick (fun () ->
      check_failure "nor another rigid row" (Record ([ ("a", Num) ], rigid_row ~name:"R" [ "a" ]))
          (Record ([ ("a", Num) ], rigid_row [ "a" ])) "fixed row: ..R");
    Alcotest.test_case "a different field is reported first" `Quick (fun () ->
      check_failure "a different field is reported first" (Record ([ ("a", Num) ], rigid_row [ "a" ]))
          (Record ([ ("b", Num) ], Closed)) "missing field: a");
    Alcotest.test_case "a rigid row equals itself" `Quick (fun () ->
      let r = rigid_row [ "a" ] in
      check "a rigid row equals itself" (Record ([ ("a", Num) ], r)) (Record ([ ("a", Num) ], r)) []);
    Alcotest.test_case "a flexible row becomes a rigid one" `Quick (fun () ->
      (* A flexible row can become a rigid one, if the rigid row lacks every
           field the flexible one must lack. *)
      let r = rigid_row ~name:"R" [ "a"; "b" ] in
      let flexible = Record ([ ("a", Num) ], row [ "a" ]) in
      check "a flexible row becomes a rigid one" (Record ([ ("a", Num); ("b", Num) ], r)) flexible
          [ (flexible, "{ a: Num, b: Num, ..R }") ]);
    Alcotest.test_case "not if the rigid row might contain a field the flexible one lacks" `Quick (fun () ->
      check_failure "not if the rigid row might contain a field the flexible one lacks"
          (Record ([ ("a", Num) ], rigid_row [ "a" ])) (Record ([ ("a", Num) ], row [ "a"; "z" ]))
          "duplicate field: z");
  ]); ("failure paths", [
    (* unify_at_path reports where in the two types a failure happened:
       messages about a field's own signature need it (step 7b). *)
    Alcotest.test_case "a clash deep in a result" `Quick (fun () ->
      check_path (fn [ Num ] (List Num)) (fn [ Num ] (List String))
        "clash: Num vs String" [ Duetto.Path.Result; Duetto.Path.Element ]);
    Alcotest.test_case "a clash in a parameter" `Quick (fun () ->
      check_path (fn [ Num; String ] Num) (fn [ Num; Num ] Num)
        "clash: String vs Num" [ Duetto.Path.Parameter 1 ]);
    Alcotest.test_case "a record failure is at the record" `Quick (fun () ->
      check_path
        (Record ([ ("a", Record ([ ("b", Num) ], Closed)) ], Closed))
        (Record ([ ("a", Record ([ ("b", Num); ("c", Num) ], Closed)) ], Closed))
        "extra field: c" [ Duetto.Path.Field "a" ]);
    Alcotest.test_case "a failure at the root" `Quick (fun () ->
      check_path Num String "clash: Num vs String" []);
    Alcotest.test_case "unify reports the same failure without the path" `Quick (fun () ->
      check_failure "without the path" (fn [ Num ] (List Num)) (fn [ Num ] (List String))
        "clash: Num vs String");
  ]) ]
