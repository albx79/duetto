(* Checking production code against extracted signatures (formal core,
   section 7). Each source goes through lowering, spec elaboration and
   extraction, then [Infer.check]. *)

let test name f = Alcotest.test_case name `Quick f

(* The fields' signatures, in declaration order, once every field checks. *)
let check_source src =
  let core = fst (Duetto.Lower.file (Duetto.Parse.parse (Lexing.from_string src))) in
  let usages = fst (Duetto.Spec.file core) in
  let candidates = Duetto.Extract.file core usages in
  let signatures = Hashtbl.create 8 in
  List.iter
    (fun (c : Duetto.Extract.candidate) -> Hashtbl.replace signatures c.usage.field.id c.scheme)
    candidates;
  ignore (Duetto.Infer.check ~signatures core);
  List.map
    (fun (c : Duetto.Extract.candidate) -> (c.usage.field.name, Duetto.Scheme.to_string c.scheme))
    candidates

let accepts name src expected =
  test name (fun () ->
    match check_source src with
    | actual -> Alcotest.(check (list (pair string string))) "signatures" expected actual
    | exception Duetto.Diagnostic.Error e ->
        Alcotest.failf "expected success\nactual error: %s" (Duetto.Diagnostic.string_of_error e))

let rejects name src expected =
  test name (fun () ->
    match check_source src with
    | _ -> Alcotest.failf "expected error: %s\nactual: success" expected
    | exception Duetto.Diagnostic.Error e ->
        Alcotest.(check string) "message" expected (Duetto.Diagnostic.string_of_error e))

let () =
  Alcotest.run "check"
    [
      ( "accepted",
        [
          (* The accepted cases of the formal core's section 8.1, with
             implementations, which the table gives for A11 to A15. *)
          accepts "A1" "answer: () -> 42, spec A1 { x = answer(), ensure x == 42 }" [ ("answer", "() -> Num") ];
          accepts "A2"
            "greet: person -> \"Hello, \" ++ person.name, spec A2 { x = greet({ name: \"Ada\" }), ensure x == \"Hello, Ada\" }"
            [ ("greet", "({ name: String }) -> String") ];
          accepts "A3: the body sees a rigid row"
            "greet: person -> \"Hello, \" ++ person.name, spec A3 { x = greet({ name: \"Ada\" }), ensure x == \"Hello, Ada\", p = some({ name: String, .. }), ensure greet(p) == \"Hello, \" ++ p.name }"
            [ ("greet", "({ name: String, .. }) -> String") ];
          accepts "A4" "identity: x -> x, spec A4 { x = some(?A), ensure identity(x) == x }"
            [ ("identity", "(?X) -> X") ];
          accepts "A5"
            "identity: x -> x, spec A5 { x = some(?A), ensure identity(x) == x, ensure identity(5) == 5 }"
            [ ("identity", "(?X) -> X") ];
          accepts "A6: a case covers the parameter's labels"
            "f: x -> case x { 'true -> 1, 'false -> 0 }, spec A6 { ensure f('true) == 1, ensure f('false) == 0 }"
            [ ("f", "('true | 'false) -> Num") ];
          accepts "A7"
            "pick: (x, y) -> x, spec A7 P { x = some(?A), ensure pick(x, x) == x }, spec A7 Q { y = some(?A), z = some(?B), ensure pick(y, z) == y }"
            [ ("pick", "(?X, ?Y) -> X") ];
          accepts "A8"
            "reverse: xs -> xs, spec A8 { xs = some([Num]), ensure length(reverse(xs)) == length(xs), ensure reverse([1, 2]) == [1, 2] }"
            [ ("reverse", "([Num]) -> [Num]") ];
          accepts "A9: an empty list is a list of Never" "empty: () -> [], spec A9 { ensure empty() == [] }"
            [ ("empty", "() -> [Never]") ];
          accepts "A10: a label passed on to a wider parameter"
            "g: () -> 'a, f: x -> case x { 'a -> 1, 'b -> 2 }, h: () -> f(g()), spec P { ensure g() == 'a }, spec Q { ensure f('a) == 1, ensure f('b) == 2 }, spec R { ensure h() == 1 }"
            [ ("g", "() -> 'a"); ("f", "('a | 'b) -> Num"); ("h", "() -> Num") ];
          accepts "A11: a spec's own case does not widen the parameter"
            "f: x -> case x { 'a -> 1 }, spec A11 { x = 'a, y = case x { 'a -> 1, 'b -> 2 }, ensure f(x) == 1 }"
            [ ("f", "('a) -> Num") ];
          accepts "A12" "same: (a, b) -> a == b, spec A12 { ensure same(1, 1) == 'true, ensure same(1, 2) == 'false }"
            [ ("same", "(Num, Num) -> 'true | 'false") ];
          accepts "A13"
            "mk: () -> { compare: (a, b) -> case a == b { 'true -> 'eq, 'false -> 'lt } }, spec A13 { c = mk(), ensure c.compare(1, 1) == 'eq, ensure c.compare(1, 2) == 'lt }"
            [ ("mk", "() -> { compare: (Num, Num) -> 'eq | 'lt }") ];
          accepts "A14"
            "load_settings: n -> case n == \"p\" { 'true -> { theme: \"dark\", size: 10 }, 'false -> { theme: \"light\", size: 12 } }, spec A14 P { ensure load_settings(\"p\").theme == \"dark\" }, spec A14 Q { ensure load_settings(\"q\") == { theme: \"light\", size: 12 } }"
            [ ("load_settings", "(String) -> { theme: String, size: Num }") ];
          accepts "A15"
            "intdivmod: (a, b) -> { div: (a - a % b) / b, mod: a % b }, spec A15 { ensure intdivmod(7, 2).div == 3, ensure intdivmod(7, 2).mod == 1 }"
            [ ("intdivmod", "(Num, Num) -> { div: Num, mod: Num }") ];
          (* Fields and locals together. *)
          accepts "a field calls itself"
            "count: n -> case n == 0 { 'true -> 0, 'false -> 1 + count(n - 1) }, spec s { ensure count(0) == 0, ensure count(2) == 2 }"
            [ ("count", "(Num) -> Num") ];
          accepts "a local uses a field at two types"
            "identity: x -> x, both = { a = identity(1), b = identity(\"s\"), << a }, spec s { x = some(?A), ensure identity(x) == x }"
            [ ("identity", "(?X) -> X") ];
          accepts "a field uses a generalized local"
            "twice = (f, x) -> f(f(x)), inc: n -> twice(m -> m + 1, n), spec s { ensure inc(1) == 3 }"
            [ ("inc", "(Num) -> Num") ];
          accepts "a computed field" "answer: 40 + 2, spec s { ensure answer == 42 }" [ ("answer", "Num") ];
        ] );
      ( "rejected",
        [
          (* The checking-stage cases of section 8.2, with the messages
             inference already gives; step 7b makes some more specific. *)
          rejects "R5: a generic signature used at Num"
            "identity: x -> x + 1, spec s { x = some(?A), ensure identity(x) == x }"
            "The expression at :1:16 has type X, but Num is expected: X stands for any type in the signature of 'identity'";
          rejects "R9: a field the signature's exact record lacks"
            "greet: person -> person.age, spec s { ensure greet({ name: \"Ada\" }) == \"Hello, Ada\" }"
            "The expression at :1:18 has type { name: String }, but { age: ?X, .. } is expected: the field 'age' is missing";
          rejects "R12: a field the row lacks, through a local"
            "g: v -> v, h = v -> v.a + g(v).a, spec s { x = some({ a: Num, ..?R }), y = some({ ..R }), ensure g(x) == y }"
            "The expression at :1:27 has type { .. }, but { a: ?X, .. } is expected: the field 'a' would appear twice";
          rejects "R19: a field of a nested record is not generalized"
            "r = { id: x -> x, both: () -> { a = id(1), b = id(\"s\"), << a } }"
            "The expression at :1:51 has type String, but Num is expected";
          (* The body is checked against the signature, so the conflict is
             reported at the expression that causes it. *)
          rejects "a body of the wrong type" "f: x -> \"s\", spec s { ensure f(1) == 1 }"
            "The expression at :1:9 has type String, but Num is expected";
          rejects "a body that returns an unobserved label, for now"
            "same: (a, b) -> a == b, spec s { ensure same(1, 1) == 'true }"
            "The label 'false from :1:17 can reach 'same' at :1:1, which does not accept it";
        ] );
    ]
