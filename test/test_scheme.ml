module S = Duetto.Scheme
open S

let test name f = Alcotest.test_case name `Quick f

(* A printed signature must also parse as a public type entry. *)
let check name ty expected =
  test name (fun () ->
    let actual = to_string (of_ty ty) in
    Alcotest.(check string) "signature" expected actual;
    match Duetto.Parse.parse_unit (Lexing.from_string ("T: " ^ actual)) with
    | _ -> ()
    | exception Duetto.Diagnostic.Error e ->
        Alcotest.failf "printed signature does not parse: %s" (Duetto.Diagnostic.string_of_error e))

let check_lacks name ty expected =
  test name (fun () ->
    Alcotest.(check (list (pair int (list string)))) "lacks" expected (of_ty ty).lacks)

let unit = Record ([], Closed)
let fn params result = Function (params, result)

let () =
  let cases = [
  check "Num" Num "Num";
  check "String" String "String";
  check "Never" Never "Never";
  check "an empty label set is Never" (Labels []) "Never";
  check "one label" (Labels ["a"]) "'a";
  check "labels keep their order" (Labels ["lt"; "eq"; "gt"]) "'lt | 'eq | 'gt";
  check "list" (List Num) "[Num]";
  check "list of labels" (List (Labels ["a"; "b"])) "['a | 'b]";

  check "empty record" unit "{}";
  check "exact record" (Record (["theme", String; "size", Num], Closed))
    "{ theme: String, size: Num }";

  (* Formal core, case A1 and A9: a function from {} has no arguments. *)
  check "zero arguments" (fn [unit] Num) "() -> Num";
  check "empty list result" (fn [unit] (List Never)) "() -> [Never]";
  check "two arguments" (fn [Num; Num] (Labels ["true"; "false"]))
    "(Num, Num) -> 'true | 'false";
  check "label parameter" (fn [Labels ["true"; "false"]] Num) "('true | 'false) -> Num";
  check "function result" (fn [Num] (fn [Num] Num)) "(Num) -> (Num) -> Num";
  check "function parameter" (fn [fn [Num] Num] Num) "((Num) -> Num) -> Num";
  check "list of functions" (List (fn [Num] Num)) "[(Num) -> Num]";
  check "record of functions"
    (Record (["compare", fn [Num; Num] (Labels ["eq"; "lt"])], Closed))
    "{ compare: (Num, Num) -> 'eq | 'lt }";

  (* Formal core, cases A4 and A7. *)
  check "identity" (fn [Var 0] (Var 0)) "(?X) -> X";
  check "pick" (fn [Var 0; Var 1] (Var 0)) "(?X, ?Y) -> X";
  check "names follow first occurrence, not numbering" (fn [Var 7; Var 3] (Var 3))
    "(?X, ?Y) -> Y";
  check "names after Z"
    (fn [Var 0; Var 1; Var 2; Var 3; Var 4] (Var 4))
    "(?X, ?Y, ?Z, ?X1, ?X2) -> X2";
  check "variable in a list" (fn [List (Var 0)] Num) "([?X]) -> Num";

  (* Formal core, case A3: a row that occurs once is anonymous. *)
  check "open record parameter"
    (fn [Record (["name", String], Row_var 0)] String)
    "({ name: String, .. }) -> String";
  check "open record with no fields" (fn [Record ([], Row_var 0)] Num) "({ .. }) -> Num";
  (* Formal core, case R12: a row that occurs twice is named. *)
  check "shared row"
    (fn [Record (["a", Num], Row_var 0)] (Record ([], Row_var 0)))
    "({ a: Num, ..?R }) -> { ..R }";
  check "named and anonymous rows"
    (fn [Record ([], Row_var 5); Record ([], Row_var 1)] (Record (["b", Var 0], Row_var 5)))
    "({ ..?R }, { .. }) -> { b: ?X, ..R }";

  check_lacks "a closed type has no rows" (fn [Num] Num) [];
  check_lacks "a row lacks the fields next to it"
    (fn [Record (["name", String], Row_var 0)] String)
    [ (0, ["name"]) ];
  check_lacks "a row lacks the fields next to every occurrence"
    (fn [Record (["a", Num], Row_var 0); Record (["b", Num; "a", Num], Row_var 0)]
       (Record ([], Row_var 1)))
    [ (0, ["a"; "b"]); (1, []) ];

  ] in
  Alcotest.run "scheme" [ ("scheme", cases) ]
