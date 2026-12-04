let test name f = Alcotest.test_case name `Quick f

let elaborate src = Duetto.Spec.file (fst (Duetto.Lower.file (Duetto.Parse.parse (Lexing.from_string src))))

(* The usage types of [field], printed together, as in a usage column of
   the formal core's tables. *)
let usages_of field usages =
  usages
  |> List.filter (fun (u : Duetto.Spec.usage) -> u.field.name = field)
  |> List.map (fun (u : Duetto.Spec.usage) -> u.ty)
  |> Duetto.Usage.to_strings

let check name src field expected =
  test name (fun () ->
    match elaborate src with
    | usages, _ -> Alcotest.(check (list string)) name expected (usages_of field usages)
    | exception Duetto.Diagnostic.Error e ->
        Alcotest.failf "expected usages\nactual error: %s" (Duetto.Diagnostic.string_of_error e))

let check_error name src expected =
  test name (fun () ->
    match elaborate src with
    | _ -> Alcotest.failf "expected error: %s\nactual: success" expected
    | exception Duetto.Diagnostic.Error e ->
        Alcotest.(check string) name expected (Duetto.Diagnostic.string_of_error e))

let check_warnings name src expected =
  test name (fun () ->
    match elaborate src with
    | _, warnings ->
        Alcotest.(check (list string)) name expected (List.map Duetto.Diagnostic.string_of_warning warnings)
    | exception Duetto.Diagnostic.Error e ->
        Alcotest.failf "expected success\nactual error: %s" (Duetto.Diagnostic.string_of_error e))

(* The lacks set of the rigid row at the end of the first parameter of
   [field]'s first usage. *)
let first_parameter_lacks field usages =
  let open Duetto.Ty in
  let u = List.find (fun (u : Duetto.Spec.usage) -> u.field.name = field) usages in
  match repr u.ty with
  | Function (param :: _, _) ->
      (match repr param with
       | Record (fields, row) ->
           (match snd (record_fields fields row) with
            | Rigid_row r -> Names.elements r.rigid_lacks
            | _ -> Alcotest.fail "not a rigid row")
       | _ -> Alcotest.fail "not a record")
  | _ -> Alcotest.fail "not a function"

(* Every example's specs must elaborate without errors or warnings. *)
let check_example path =
  let ic = open_in_bin path in
  let src = really_input_string ic (in_channel_length ic) in
  close_in ic;
  let lexbuf = Lexing.from_string src in
  Lexing.set_filename lexbuf path;
  match Duetto.Spec.file (fst (Duetto.Lower.file (Duetto.Parse.parse lexbuf))) with
  | _, [] -> ()
  | _, warnings ->
      Alcotest.failf "expected no warnings\nactual: %s"
        (String.concat "; " (List.map Duetto.Diagnostic.string_of_warning warnings))
  | exception Duetto.Diagnostic.Error e ->
      Alcotest.failf "expected success\nactual error: %s" (Duetto.Diagnostic.string_of_error e)

let () =
  let examples, argv = Test_support.Fixture_args.arguments () in
  let fixtures =
    match examples with
    | [] -> [ test "examples exist" (fun () -> Alcotest.fail "no example files were passed") ]
    | paths -> List.map (fun path -> test path (fun () -> check_example path)) paths
  in
  let cases = [
    (* The usage column of the formal core's section 8.1. Fields have
       placeholder implementations: elaboration does not look at them. *)
    check "A1" "answer: () -> 0, spec A1 { x = answer(), ensure x == 42 }" "answer" [ "() -> Num" ];
    check "A2" "greet: p -> p.name, spec A2 { x = greet({ name: \"Ada\" }), ensure x == \"Hello, Ada\" }"
      "greet" [ "({ name: String | ∅ }) -> String" ];
    check "A3"
      "greet: p -> p.name, spec A3 { x = greet({ name: \"Ada\" }), ensure x == \"Hello, Ada\", p = some({ name: String, .. }), ensure greet(p) == \"Hello, \" ++ p.name }"
      "greet" [ "({ name: String | ∅ }) -> String"; "({ name: String | ρ̂ }) -> String" ];
    check "A4" "identity: x -> x, spec A4 { x = some(?A), ensure identity(x) == x }" "identity" [ "(â) -> â" ];
    check "A5" "identity: x -> x, spec A5 { x = some(?A), ensure identity(x) == x, ensure identity(5) == 5 }"
      "identity" [ "(â) -> â"; "(Num) -> Num" ];
    check "A6" "f: x -> 0, spec A6 { ensure f('true) == 1, ensure f('false) == 0 }" "f"
      [ "(({'true}, ⊤)) -> Num"; "(({'false}, ⊤)) -> Num" ];
    (* Rigid variables of different specs are distinct. *)
    check "A7"
      "pick: (x, y) -> x, spec A7 P { x = some(?A), ensure pick(x, x) == x }, spec A7 Q { y = some(?A), z = some(?B), ensure pick(y, z) == y }"
      "pick" [ "(â, â) -> â"; "(b̂, ĉ) -> b̂" ];
    check "A8"
      "reverse: xs -> xs, spec A8 { xs = some([Num]), ensure length(reverse(xs)) == length(xs), ensure reverse([1, 2]) == [2, 1] }"
      "reverse" [ "([Num]) -> [α]"; "([Num]) -> [Num]" ];
    check "A9" "empty: () -> [], spec A9 { ensure empty() == [] }" "empty" [ "() -> [Never]" ];
    check "A11" "f: x -> 1, spec A11 { x = 'a, y = case x { 'a -> 1, 'b -> 2 }, ensure f(x) == 1 }" "f"
      [ "(({'a}, {'a, 'b})) -> Num" ];
    check "A12" "same: (a, b) -> a == b, spec A12 { ensure same(1, 1) == 'true, ensure same(1, 2) == 'false }"
      "same" [ "(Num, Num) -> ({'true}, ⊤)"; "(Num, Num) -> ({'false}, ⊤)" ];
    check "A13" "mk: () -> 0, spec A13 { c = mk(), ensure c.compare(1, 1) == 'eq, ensure c.compare(1, 2) == 'lt }"
      "mk" [ "() -> { compare: (Num, Num) -> ({'eq, 'lt}, ⊤) | ρ }" ];
    check "A14"
      "load_settings: n -> 0, spec A14 P { ensure load_settings(\"p\").theme == \"dark\" }, spec A14 Q { ensure load_settings(\"q\") == { theme: \"light\", size: 12 } }"
      "load_settings" [ "(String) -> { theme: String | ρ }"; "(String) -> { theme: String, size: Num | ∅ }" ];
    check "A15"
      "intdivmod: (a, b) -> 0, spec A15 { ensure intdivmod(7, 2).div == 3, ensure intdivmod(7, 2).mod == 1 }"
      "intdivmod" [ "(Num, Num) -> { div: Num | ρ1 }"; "(Num, Num) -> { mod: Num | ρ2 }" ];

    (* Usages. *)
    check "every occurrence is a usage" "f: x -> x, spec s { ensure f(1) == f(1) }" "f"
      [ "(Num) -> α"; "(Num) -> β" ];
    (* A field passed to another field is unconstrained during elaboration:
       apply has no signature yet, only usages of its own. A built-in with a
       signature does constrain it. *)
    check "a field passed to another field" "apply: (f, x) -> f(x), g: x -> x, spec s { ensure apply(g, 1) == 1 }"
      "g" [ "α" ];
    check "the field it is passed to" "apply: (f, x) -> f(x), g: x -> x, spec s { ensure apply(g, 1) == 1 }"
      "apply" [ "(α, Num) -> Num" ];
    check "a field passed to a built-in" "g: x -> x, spec s { ensure map([1], g) == [1] }" "g"
      [ "(Num) -> Num" ];
    (* Regression: a usage is free in the spec, so a local of a nested block
       that holds it is not generalized over it, and the constraint from h(1)
       reaches the usage. *)
    check "a usage held by a block's local" "f: x -> x, spec s { ensure { h = f, << h(1) } == 1 }" "f"
      [ "(Num) -> Num" ];
    check "a field no spec uses has no usages" "f: x -> x, g: x -> x, spec s { ensure f(1) == 1 }" "g" [];

    (* Rigid variables must stay rigid (section 5.3). *)
    check_error "R4: a spec that treats A as Num" "spec R4 { x = some(?A), ensure x == 1 }"
      "The expression at :1:37 has type Num, but A is expected: A stands for any type in this spec";
    check_error "R15: a label set is not A" "spec R15 { x = some(?A), ensure x == 'a }"
      "The expression at :1:38 has type 'a, but A is expected: A stands for any type in this spec";

    (* ensure needs 'true or 'false. *)
    check_error "ensure on a number" "spec s { ensure 1 }"
      "The expression at :1:17 has type Num, but 'true | 'false is expected";
    check_error "ensure on another label" "spec s { ensure 'maybe }"
      "The label 'maybe from :1:17 can reach the ensure at :1:10, which needs 'true or 'false";

    (* A rigid row lacks the fields next to it in every some of the spec. *)
    test "the lacks set of a rigid row comes from the whole spec" (fun () ->
      let usages, _ =
        elaborate "f: x -> 0, spec s { p = some({ ..?R }), q = some({ id: Num, ..R }), ensure f(p) == 0 }"
      in
      Alcotest.(check (list string)) "lacks" [ "id" ] (first_parameter_lacks "f" usages));
    check_error "a rigid row supplies no fields" "spec s { p = some({ name: String, .. }), ensure p.age == 1 }"
      "The expression at :1:49 has type { name: String, .. }, but { age: ?X, .. } is expected: the field 'age' is missing";

    (* Warnings are found in specs too. *)
    check_warnings "an unreachable branch in a spec, as in A11"
      "f: x -> 1, spec A11 { x = 'a, y = case x { 'a -> 1, 'b -> 2 }, ensure f(x) == 1 }"
      [ "The case at :1:35 has a branch for 'b, which never reaches it" ];
  ] in
  Alcotest.run ~argv "spec" [ ("spec", fixtures @ cases) ]
