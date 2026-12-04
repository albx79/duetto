open Duetto.Ty
module U = Duetto.Usage

(* Usages printed together, with one naming, as in a usage column of the
   formal core's tables. *)
let check name ts expected =
  let actual = U.to_strings ts in
  Alcotest.(check (list string)) name expected actual

let at line column = { Duetto.Position.filename = ""; line; column }
let case = { at = at 9 9; kind = Duetto.Diagnostic.Case }
let var () = fresh_var ~level:1
let empty () = fresh_empty_origin_var ~level:1
let unit = Record ([], Closed)
let fn params result = Function (params, result)
let rigid name = fresh_rigid ~name ~scope:"this spec"
let lower labels = fresh_labels ~lower:(List.map (fun l -> (l, at 1 1)) labels) ()
let names = Names.of_list

let () =
  Alcotest.run "usage" [ ("usage", [
    Alcotest.test_case "A1" `Quick (fun () ->
      (* ---- The notation of the formal core's section 8 ---- *)
      check "A1" [ fn [ unit ] Num ] [ "() -> Num" ]);
    Alcotest.test_case "A2" `Quick (fun () ->
      check "A2" [ fn [ Record ([ ("name", String) ], Closed) ] String ] [ "({ name: String | \u{2205} }) -> String" ]);
    Alcotest.test_case "A3" `Quick (fun () ->
      check "A3"
        [ fn [ Record ([ ("name", String) ], fresh_rigid_row ~lacks:(names [ "name" ]) ~scope:"this spec" ()) ] String ]
        [ "({ name: String | \u{3c1}\u{302} }) -> String" ]);
    Alcotest.test_case "A4" `Quick (fun () ->
      let a = rigid "A" in
      check "A4" [ fn [ a ] a ] [ "(\u{e2}) -> \u{e2}" ]);
    Alcotest.test_case "A6" `Quick (fun () ->
      check "A6" [ fn [ lower [ "true" ] ] Num; fn [ lower [ "false" ] ] Num ]
        [ "(({'true}, \u{22a4})) -> Num"; "(({'false}, \u{22a4})) -> Num" ]);
    Alcotest.test_case "A7" `Quick (fun () ->
      (* Rigid variables from different specs are distinct, and the naming is
         shared, as in the table. *)
      let a = rigid "A" and b = rigid "A" and c = rigid "B" in
      check "A7" [ fn [ a; a ] a; fn [ b; c ] b ] [ "(\u{e2}, \u{e2}) -> \u{e2}"; "(b\u{302}, \u{109}) -> b\u{302}" ]);
    Alcotest.test_case "A8" `Quick (fun () ->
      check "A8" [ fn [ List Num ] (List (var ())); fn [ List Num ] (List Num) ] [ "([Num]) -> [\u{3b1}]"; "([Num]) -> [Num]" ]);
    Alcotest.test_case "A11" `Quick (fun () ->
      check "A11"
        [ fn [ fresh_labels ~lower:[ ("a", at 1 1) ] ~upper:[ ([ "a"; "b" ], case) ] () ] Num ]
        [ "(({'a}, {'a, 'b})) -> Num" ]);
    Alcotest.test_case "A13" `Quick (fun () ->
      check "A13"
        [ fn [ unit ] (Record ([ ("compare", fn [ Num; Num ] (lower [ "eq"; "lt" ])) ], fresh_row ~level:1 ~lacks:(names [ "compare" ]))) ]
        [ "() -> { compare: (Num, Num) -> ({'eq, 'lt}, \u{22a4}) | \u{3c1} }" ]);
    Alcotest.test_case "A15" `Quick (fun () ->
      check "A15"
        [
          fn [ Num; Num ] (Record ([ ("div", Num) ], fresh_row ~level:1 ~lacks:(names [ "div" ])));
          fn [ Num; Num ] (Record ([ ("mod", Num) ], fresh_row ~level:1 ~lacks:(names [ "mod" ])));
        ]
        [ "(Num, Num) -> { div: Num | \u{3c1}1 }"; "(Num, Num) -> { mod: Num | \u{3c1}2 }" ]);
    Alcotest.test_case "a label set nothing flows into" `Quick (fun () ->
      check "a label set nothing flows into" [ fresh_labels ~upper:[ ([ "a" ], case) ] () ] [ "(\u{2205}, {'a})" ]);
    Alcotest.test_case "an empty record that is not a parameter" `Quick (fun () ->
      check "an empty record that is not a parameter" [ fn [ Num ] unit ] [ "(Num) -> { | \u{2205} }" ]);
    Alcotest.test_case "A9: an empty list observed in a result" `Quick (fun () ->
      (* ---- Defaulting empty lists to Never (formal core, section 5.3) ---- *)
      check "A9: an empty list observed in a result" [ U.freeze (fn [ unit ] (List (empty ()))) ] [ "() -> [Never]" ]);
    Alcotest.test_case "not in a parameter" `Quick (fun () ->
      check "not in a parameter" [ U.freeze (fn [ List (empty ()) ] Num) ] [ "([\u{3b1}]) -> Num" ]);
    Alcotest.test_case "not if it also occurs in a parameter" `Quick (fun () ->
      let e = empty () in
      check "not if it also occurs in a parameter" [ U.freeze (fn [ List e ] (List e)) ] [ "([\u{3b1}]) -> [\u{3b1}]" ]);
    Alcotest.test_case "not if it does not come from an empty list, as in R16" `Quick (fun () ->
      check "not if it does not come from an empty list, as in R16" [ U.freeze (fn [ unit ] (List (var ()))) ]
        [ "() -> [\u{3b1}]" ]);
    Alcotest.test_case "each usage on its own" `Quick (fun () ->
      (* Each usage is judged on its own, even when two usages share the
         variable: this is why usages are copied. *)
      let e = empty () in
      check "each usage on its own" [ U.freeze (fn [ unit ] (List e)); U.freeze (fn [ List e ] Num) ]
        [ "() -> [Never]"; "([\u{3b1}]) -> Num" ]);
    Alcotest.test_case "merged into a plain variable" `Quick (fun () ->
      (* The mark survives merging, in either direction. *)
      let e = empty () and x = var () in
      Duetto.Unify.unify e x;
      check "merged into a plain variable" [ U.freeze (fn [ unit ] (List x)) ] [ "() -> [Never]" ]);
    Alcotest.test_case "merged with a plain variable" `Quick (fun () ->
      let e = empty () and x = var () in
      Duetto.Unify.unify x e;
      check "merged with a plain variable" [ U.freeze (fn [ unit ] (List x)) ] [ "() -> [Never]" ]);
    Alcotest.test_case "from an empty list literal" `Quick (fun () ->
      (* An empty list literal sets the mark. *)
      let core, _ = Duetto.Lower.file (Duetto.Parse.parse (Lexing.from_string "e = () -> []")) in
      let t = Duetto.Infer.infer (Duetto.Infer.empty_env ()) (List.hd core.bindings).value in
      check "from an empty list literal" [ U.freeze t ] [ "() -> [Never]" ]);
    Alcotest.test_case "a frozen usage does not see later bindings" `Quick (fun () ->
      (* ---- Frozen usages are independent and read-only ---- *)
      let x = var () in
      let frozen = U.freeze (fn [ x ] x) in
      Duetto.Unify.unify x Num;
      check "a frozen usage does not see later bindings" [ frozen ] [ "(\u{3b1}) -> \u{3b1}" ]);
    Alcotest.test_case "nor later labels" `Quick (fun () ->
      let l = lower [ "a" ] in
      let frozen = U.freeze (fn [ l ] Num) in
      (match l with Labels lv -> Duetto.Unify.add_lower lv "b" (at 2 2) | _ -> ());
      check "nor later labels" [ frozen ] [ "(({'a}, \u{22a4})) -> Num" ]);
    Alcotest.test_case "a frozen usage cannot be unified" `Quick (fun () ->
      match Duetto.Unify.unify (U.freeze (var ())) Num with
      | () -> Alcotest.fail "unification unexpectedly succeeded"
      | exception Invalid_argument _ -> ());
  ]) ]
