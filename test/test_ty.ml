open Duetto.Ty

let check name t expected =
  let actual = to_string t in
  Alcotest.(check string) name expected actual

let var () = fresh_var ~level:0

let tvar_of = function
  | Var v -> v
  | _ -> invalid_arg "tvar_of"

let rvar_of = function
  | Row_var r -> r
  | Closed | Rigid_row _ -> invalid_arg "rvar_of"

let at line column = { Duetto.Position.filename = ""; line; column }
let case line column = { at = at line column; kind = Duetto.Diagnostic.Case }
let lvar_of = function Labels l -> l | _ -> invalid_arg "lvar_of"

let () =
  Alcotest.run "ty" [ ("ty", [
    Alcotest.test_case "Num" `Quick (fun () ->
      check "Num" Num "Num");
    Alcotest.test_case "a variable" `Quick (fun () ->
      check "a variable" (var ()) "?X");
    Alcotest.test_case "a variable occurring twice" `Quick (fun () ->
      check "a variable occurring twice"
          (let x = var () in Function ([x; x], x))
          "(?X, X) -> X");
    Alcotest.test_case "two variables" `Quick (fun () ->
      check "two variables"
          (let x = var () and y = var () in Function ([x; y], x))
          "(?X, ?Y) -> X");
    Alcotest.test_case "zero arguments" `Quick (fun () ->
      check "zero arguments" (Function ([Record ([], Closed)], Num)) "() -> Num");
    Alcotest.test_case "a bound variable" `Quick (fun () ->
      (* A bound variable stands for its binding. *)
      let x = var () in
      (tvar_of x).link <- Some Num;
      check "a bound variable" (List x) "[Num]");
    Alcotest.test_case "a chain of links" `Quick (fun () ->
      (* A chain of links is followed to the end, and shortened. *)
      let a = var () and b = var () in
      (tvar_of a).link <- Some b;
      (tvar_of b).link <- Some String;
      check "a chain of links" a "String";
      Alcotest.(check bool) "a chain is shortened" true ((tvar_of a).link = Some String));
    Alcotest.test_case "a bound row" `Quick (fun () ->
      (* A bound row stands for its fields and its own row. *)
      let r = fresh_row ~level:0 ~lacks:(Names.of_list ["a"]) in
      (rvar_of r).row_link <- Some ([ ("b", String) ], Closed);
      check "a bound row" (Record ([ ("a", Num) ], r)) "{ a: Num, b: String }");
    Alcotest.test_case "a row bound to an open row" `Quick (fun () ->
      let r1 = fresh_row ~level:0 ~lacks:(Names.of_list ["a"]) in
      let r2 = fresh_row ~level:0 ~lacks:(Names.of_list ["a"; "b"]) in
      (rvar_of r1).row_link <- Some ([ ("b", String) ], r2);
      let open_record = Record ([ ("a", Num) ], r1) in
      check "a row bound to an open row" open_record "{ a: Num, b: String, .. }";
      (* The lacks set printed is that of the row the record ends with. *)
      let scheme = to_scheme open_record in
      let expected = [ ((rvar_of r2).row_id, [ "a"; "b" ]) ] in
      Alcotest.(check (list (pair int (list string)))) "lacks of the final row" expected scheme.lacks);
    Alcotest.test_case "a shared row" `Quick (fun () ->
      check "a shared row"
          (let r = fresh_row ~level:0 ~lacks:(Names.of_list ["a"]) in
           Function ([Record ([ ("a", Num) ], r)], Record ([], r)))
          "({ a: Num, ..?R }) -> { ..R }");
    Alcotest.test_case "Never" `Quick (fun () ->
      check "Never" Never "Never");
    Alcotest.test_case "a label set prints its lower bound, in arrival order" `Quick (fun () ->
      check "a label set prints its lower bound, in arrival order"
          (fresh_labels ~lower:[ ("lt", at 1 1); ("eq", at 1 5); ("gt", at 1 9) ] ())
          "'lt | 'eq | 'gt");
    Alcotest.test_case "the lower bound, even with an upper bound" `Quick (fun () ->
      check "the lower bound, even with an upper bound"
          (fresh_labels ~lower:[ ("a", at 1 1) ] ~upper:[ ([ "a"; "b" ], case 2 1) ] ())
          "'a");
    Alcotest.test_case "the upper bound, when nothing flows in" `Quick (fun () ->
      check "the upper bound, when nothing flows in"
          (fresh_labels ~upper:[ ([ "a"; "b" ], case 2 1) ] ())
          "'a | 'b");
    Alcotest.test_case "the upper bound is the intersection, in the first set's order" `Quick (fun () ->
      check "the upper bound is the intersection, in the first set's order"
          (fresh_labels ~upper:[ ([ "a"; "b"; "c" ], case 2 1); ([ "c"; "a" ], case 3 1) ] ())
          "'a | 'c");
    Alcotest.test_case "a variable, when unbounded" `Quick (fun () ->
      check "a variable, when unbounded" (Function ([fresh_labels ()], Num)) "(?X) -> Num");
    Alcotest.test_case "a label set as a parameter" `Quick (fun () ->
      check "a label set as a parameter"
          (Function ([fresh_labels ~upper:[ ([ "true"; "false" ], case 1 1) ] ()], Num))
          "('true | 'false) -> Num");
    Alcotest.test_case "a merged label set" `Quick (fun () ->
      (* A merged variable stands for the one it was merged with. *)
      let a = fresh_labels ~lower:[ ("a", at 1 1) ] () in
      let b = fresh_labels ~lower:[ ("a", at 1 1); ("b", at 1 5) ] () in
      (lvar_of a).label_link <- Some (lvar_of b);
      check "a merged label set" (List a) "['a | 'b]";
      Alcotest.(check (list string)) "lower_bound follows merges" [ "a"; "b" ] (lower_bound (lvar_of a)));
    Alcotest.test_case "no upper bound means any label" `Quick (fun () ->
      let unbounded = fresh_labels () in
      Alcotest.(check (option (list string))) "upper bound" None (upper_bound (lvar_of unbounded)));
    Alcotest.test_case "a rigid variable prints as written" `Quick (fun () ->
      let a = fresh_rigid ~name:"A" ~scope:"this spec" in
      check "a rigid variable prints as written" (Function ([a], a)) "(A) -> A");
    Alcotest.test_case "next to a flexible one" `Quick (fun () ->
      let a = fresh_rigid ~name:"A" ~scope:"this spec" in
      check "next to a flexible one" (let x = var () in Function ([a; x], x)) "(A, ?X) -> X");
    Alcotest.test_case "a named rigid row" `Quick (fun () ->
      check "a named rigid row"
          (let r = fresh_rigid_row ~name:"R" ~lacks:(Names.of_list ["a"]) ~scope:"this spec" () in
           Function ([Record ([ ("a", Num) ], r)], Record ([], r)))
          "({ a: Num, ..R }) -> { ..R }");
    Alcotest.test_case "an anonymous rigid row" `Quick (fun () ->
      check "an anonymous rigid row"
          (Record ([ ("name", String) ], fresh_rigid_row ~lacks:(Names.of_list ["name"]) ~scope:"this spec" ()))
          "{ name: String, .. }");
  ]) ]
