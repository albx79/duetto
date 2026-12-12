(* The whole pipeline through [Check.source]: lowering, initialization
   order (design draft, section 3.5), then spec elaboration, extraction,
   re-typing specs and checking production (formal core, section 7.4). *)

let test name f = Alcotest.test_case name `Quick f

(* The fields' signatures, in declaration order, once every field checks. *)
let check_source src =
  let result = Duetto.Check.source (Lexing.from_string src) in
  List.map
    (fun ((field : Duetto.Core.var), scheme) -> (field.name, Duetto.Scheme.to_string scheme))
    result.signatures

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

(* ---- Examples ---- *)

let words s = String.split_on_char ' ' s |> List.filter (( <> ) "") |> String.concat " "

let leading_spaces s =
  let rec count i = if i < String.length s && s.[i] = ' ' then count (i + 1) else i in
  count 0

(* The text of a comment line, after its '#'. *)
let comment line =
  if String.length line > 0 && line.[0] = '#' then Some (String.sub line 1 (String.length line - 1))
  else None

(* A comment "#   name : type" states a field's signature, and lines
   indented further continue it. Whitespace is not significant. *)
let stated_signatures src =
  let is_name s = s <> "" && String.for_all (fun c -> (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c = '_') s in
  let signature text =
    if leading_spaces text <> 3 then None
    else
      let text = String.trim text in
      match String.index_opt text ':' with
      | Some i when i > 1 && text.[i - 1] = ' ' ->
          let name = String.sub text 0 (i - 1) in
          if is_name name then Some (name, String.sub text (i + 1) (String.length text - i - 1)) else None
      | _ -> None
  in
  let rec continuation acc = function
    | line :: rest -> (
        match comment line with
        | Some text when leading_spaces text > 3 && String.trim text <> "" ->
            continuation (acc ^ " " ^ String.trim text) rest
        | _ -> (acc, line :: rest))
    | [] -> (acc, [])
  in
  let rec go acc = function
    | [] -> List.rev acc
    | line :: rest -> (
        match Option.bind (comment line) signature with
        | Some (name, start) ->
            let text, rest = continuation start rest in
            go ((name, words text) :: acc) rest
        | None -> go acc rest)
  in
  go [] (String.split_on_char '\n' src)

(* An example must check without warnings, and every signature its
   comments state must be the one the checker prints. *)
let check_example path =
  let ic = open_in_bin path in
  let src = really_input_string ic (in_channel_length ic) in
  close_in ic;
  let lexbuf = Lexing.from_string src in
  Lexing.set_filename lexbuf path;
  match Duetto.Check.source lexbuf with
  | exception Duetto.Diagnostic.Error e ->
      Alcotest.failf "expected success\nactual error: %s" (Duetto.Diagnostic.string_of_error e)
  | result ->
      Alcotest.(check (list string)) "warnings" []
        (List.map Duetto.Diagnostic.string_of_warning result.warnings);
      let printed =
        List.map
          (fun ((field : Duetto.Core.var), scheme) -> (field.name, Duetto.Scheme.to_string scheme))
          result.signatures
      in
      let stated = stated_signatures src in
      if stated = [] then Alcotest.fail "the example states no signature";
      List.iter
        (fun (name, signature) ->
          match List.assoc_opt name printed with
          | Some actual -> Alcotest.(check string) ("the signature of " ^ name) signature (words actual)
          | None -> Alcotest.failf "a comment states the signature of '%s', which is not a field" name)
        stated

let () =
  let examples, argv = Test_support.Fixture_args.arguments () in
  let examples =
    match examples with
    | [] -> [ test "examples exist" (fun () -> Alcotest.fail "no example files were passed") ]
    | paths -> List.map (fun path -> test path (fun () -> check_example path)) paths
  in
  Alcotest.run ~argv "check"
    [
      ("examples", examples);
      ( "initialization order",
        [
          rejects "lowering errors precede initialization errors"
            "read = () -> late,\nearly = read(),\nlate = 1,\nbad = missing"
            "Unknown name 'missing' at :4:7";
          rejects "initialization precedes spec elaboration"
            "read = () -> late,\nearly = read(),\nlate = 1,\nspec invalid { ensure 1 }"
            "'late' at :3:1 is used before it is initialized:\n  early calls read, read reads late";
          rejects "initialization precedes missing-usage errors"
            "f = n -> c,\na: f(1),\nc: 2"
            "'c' at :3:1 is used before it is initialized:\n  a calls f, f reads c";
          rejects "initialization precedes extraction conflicts"
            "read = () -> late,\nearly = read(),\nlate = 1,\nf: x -> x, spec s { ensure f(1) == 1, ensure f(\"a\") == \"a\" }"
            "'late' at :3:1 is used before it is initialized:\n  early calls read, read reads late";
          rejects "initialization precedes spec re-typing"
            "read = () -> late,\nearly = read(),\nlate = 1,\nf: x -> \"one\", g: x -> 4, spec P { ensure f(1) == \"one\" }, spec Q { ensure g(2) == 4 }, spec R { ensure g(f(1)) == 4 }"
            "'late' at :3:1 is used before it is initialized:\n  early calls read, read reads late";
          rejects "initialization precedes local inference"
            "read = () -> late,\nearly = read(),\nlate = 1,\nbad = 1 + \"s\""
            "'late' at :3:1 is used before it is initialized:\n  early calls read, read reads late";
          rejects "initialization precedes implementation checking"
            "read = () -> late,\nearly = read(),\nlate = 1,\nf: x -> \"s\", spec s { ensure f(1) == 1 }"
            "'late' at :3:1 is used before it is initialized:\n  early calls read, read reads late";
          rejects "nested initialization reaches the pipeline"
            "result = {\n  f = x -> g(x),\n  f_res = f(1),\n  g = x -> x * f_res,\n  <<f_res\n}"
            "'f_res' at :3:3 is used before it is initialized:\n  f_res calls f, f calls g, g reads f_res";
          rejects "ensure order reaches the pipeline"
            "spec s {\n  f = () -> x,\n  ensure f() == 1,\n  x = some(Num)\n}"
            "'x' at :4:3 is used before it is initialized:\n  ensure at :3:3 calls f, f reads x";
          test "Check.file checks initialization without Check.source" (fun () ->
            let core, _ =
              Duetto.Lower.file
                (Duetto.Parse.parse (Lexing.from_string "f = () -> c,\na = f(),\nc = 1"))
            in
            match Duetto.Check.file core with
            | _ -> Alcotest.fail "expected initialization error"
            | exception Duetto.Diagnostic.Error (Duetto.Diagnostic.Initialization_order _ as e) ->
                Alcotest.(check string) "message"
                  "'c' at :3:1 is used before it is initialized:\n  a calls f, f reads c"
                  (Duetto.Diagnostic.string_of_error e)
            | exception Duetto.Diagnostic.Error e ->
                Alcotest.failf "unexpected error: %s" (Duetto.Diagnostic.string_of_error e));
          accepts "initialized captures preserve computed-field signatures"
            "read = () -> c, c = 1, answer: read(), spec s { ensure answer == 1 }"
            [ ("answer", "Num") ];
          accepts "a lambda's later capture is ready when specs call it"
            "spec s { ensure answer() == 1 }, answer: () -> { value = read(), <<value }, read = () -> c, c = 1"
            [ ("answer", "() -> Num") ];
          accepts "spec calls after some preserve signatures"
            "identity: n -> n, spec s { f = () -> x, x = some(Num), ensure identity(f()) == x }"
            [ ("identity", "(Num) -> Num") ];
          test "warnings remain ordered and are reported once" (fun () ->
            let result =
              Duetto.Check.source
                (Lexing.from_string
                   "Bool = 'a | 'a,\nspec s {\n  x = 'a,\n  unused = case x { 'a -> 1, 'b -> 2 },\n  ensure answer() == 1\n},\nanswer: () -> case 'a { 'a -> 1, 'c -> 2 }")
            in
            Alcotest.(check (list string)) "warnings"
              [ "The union at :1:8 contains 'a more than once";
                "The case at :4:12 has a branch for 'b, which never reaches it";
                "The case at :7:15 has a branch for 'c, which never reaches it" ]
              (List.map Duetto.Diagnostic.string_of_warning result.warnings));
        ] );
      ( "earlier stages",
        [
          (* The cases of the formal core's section 8.2 that the pipeline
             rejects before checking production code, each at its stage. The
             fields' implementations are placeholders, since they are never
             reached. *)
          rejects "R4 (elaboration)" "spec R4 { x = some(?A), ensure x == 1 }"
            "The expression at :1:37 has type Num, but A is expected: A stands for any type in this spec";
          rejects "R15 (elaboration)" "spec R15 { x = some(?A), ensure x == 'a }"
            "The expression at :1:38 has type 'a, but A is expected: A stands for any type in this spec";
          rejects "R8 (no usage)" "helper: x -> x" "No spec uses 'helper', declared at :1:1";
          rejects "R1 (extraction)" "f: x -> x, spec s { ensure f(1) == 1, ensure f(\"a\") == \"a\" }"
            "The uses of parameter 1 of 'f' have different types: Num in spec 's' (:1:28) and String in spec 's' (:1:46), and none is generic; did you mean some(?A)?";
          rejects "R2 (extraction)" "greet: p -> 0, spec s { ensure greet({ name: \"Ada\" }) == \"Hi\", ensure greet({ name: \"Ada\", age: 3 }) == \"Hi\" }"
            "Spec 's' (:1:32) passes { name: String } and spec 's' (:1:71) passes { name: String, age: Num } to parameter 1 of 'greet'; records are exact, so neither fits the other";
          rejects "R3 (extraction)" "rev: xs -> xs, spec P { xs = some([?A]), ensure rev(xs) == xs }, spec Q { ensure rev(1) == 1 }"
            "Spec 'Q' (:1:82) uses 'rev' as (Num) -> Num, which does not fit ([?X]) -> [X] from spec 'P' (:1:49)";
          rejects "R7 (extraction)" "f: x -> 0, spec P { ensure f(1) == 'foo }, spec Q { ensure case f(2) { 'a -> 1, 'b -> 2 } == 1 }"
            "The case in spec 'Q' (:1:60) does not handle 'foo, which spec 'P' (:1:28) observes at the result of 'f'";
          rejects "R10 (extraction)" "pick: (x, y) -> x, spec P { x = some(?A), ensure pick(x, x) == x }, spec Q { ensure pick(1, \"a\") == 1 }"
            "Spec 'P' (:1:50) states that parameter 1 and parameter 2 of 'pick' have the same type, but spec 'Q' (:1:85) uses Num and String there";
          rejects "R11 (extraction)" "const_: (x, y) -> x, spec P { x = some(?A), ensure const_(x, 1) == x }, spec Q { y = some(?B), ensure const_(1, y) == 1 }"
            "Spec 'P' is generic in parameter 1 of 'const_' and spec 'Q' is generic in parameter 2 of 'const_'; neither use is more general than the other, so one spec must be generic in both";
          rejects "R13 (extraction)" "f: x -> x, spec s { x = some(?A), y = f(x) }"
            "The most general use of 'f', in spec 's' (:1:39), does not constrain its result; add an ensure that does";
          rejects "R16 (extraction)" "reverse: xs -> xs, spec s { xs = some([Num]), ensure length(reverse(xs)) == length(xs) }"
            "The most general use of 'reverse', in spec 's' (:1:61), does not constrain the elements of its result; add an ensure that does";
          rejects "R23 (extraction)" "load_settings: p -> 0, spec P { ensure load_settings(\"p\").color == \"red\" }, spec Q { ensure load_settings(\"q\") == { theme: \"light\", size: 12 } }"
            "Spec 'P' (:1:40) observes the field 'color' of the result of 'load_settings', but spec 'Q' (:1:93) observes the whole record, which has no 'color'";
          rejects "R24 (extraction)" "f: x -> 0, spec P { ensure f(1) == { ok: 1 } }, spec Q { ensure f(0) == { err: \"zero\" } }"
            "Specs observe different whole records at the result of 'f': { ok: Num } in spec 'P' (:1:28) and { err: String } in spec 'Q' (:1:65); a record has one set of fields";
          rejects "R25 (extraction)" "load_settings: p -> 0, spec s { ensure load_settings(\"p\").size == 1, ensure load_settings(\"q\").size == \"big\" }"
            "Spec 's' observes field 'size' of the result of 'load_settings' with different types: Num at :1:40 and String at :1:77";
          rejects "R26 (extraction)" "f: x -> 0, spec P { ensure f('true) == 1 }, spec Q { ensure f('false) == 0 }"
            "Spec 'P' passes 'true and spec 'Q' passes 'false to parameter 1 of 'f'; one spec must pass both, or use some('true | 'false)";
          rejects "R27 (extraction)" "intdivmod: (a, b) -> 0, spec P { ensure intdivmod(7, 2).div == 3 }, spec Q { ensure intdivmod(7, 2).mod == 1 }"
            "Spec 'P' observes the field 'div' and spec 'Q' observes the field 'mod' of the result of 'intdivmod'; one spec must observe both";
          rejects "R28 (extraction)" "same: (a, b) -> a == b, spec P { ensure same(1, 1) == 'true }, spec Q { ensure same(1, 2) == 'false }"
            "Spec 'P' observes 'true and spec 'Q' observes 'false at the result of 'same'; one spec must observe both";
        ] );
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
        ] );
      ( "messages naming the specs",
        [
          (* Step 7b: messages that say what the specs observed (formal
             core, sections 7.4 and 8.2). *)
          rejects "R17: an unobserved result label"
            "same: (a, b) -> a == b, spec s { ensure same(1, 1) == 'true }"
            "'same' returns 'false (from :1:17) at its result, but its specs only observe or handle 'true there (spec 's' (:1:41))";
          rejects "R6: a case returns an unobserved label"
            "cmp: (a, b) -> case a == b { 'true -> 'lt, 'false -> 'gt }, spec s { ensure cmp(1, 2) == 'lt }"
            "'cmp' returns 'gt (from :1:54) at its result, but its specs only observe or handle 'lt there (spec 's' (:1:77))";
          rejects "R21: an unobserved label in a returned function"
            "mk: () -> { compare: (a, b) -> case a == b { 'true -> 'eq, 'false -> 'lt } }, spec s { c = mk(), ensure c.compare(1, 2) == 'lt }"
            "'mk' returns 'eq (from :1:55) at the result of field 'compare' of its result, but its specs only observe or handle 'lt there (spec 's' (:1:92))";
          (* The label comes from g, and the set it reaches is f's result:
             label sets of locals are shared by every check (section 3.2). *)
          rejects "R18: one field widens a label set another returns"
            "v = 'a, f: () -> v, g: () -> length([v, 'b]), spec P { ensure f() == 'a }, spec Q { ensure g() == 2 }"
            "'f' returns 'b (from :1:41) at its result, but its specs only observe or handle 'a there (spec 'P' (:1:63))";
          rejects "R20: elements where the specs saw an empty list"
            "keep: xs -> xs, spec s { xs = some([Num]), ensure keep(xs) == [] }"
            "'keep' returns Num at the elements of its result (:1:13), but its specs only observed an empty list there (spec 's' (:1:51)); add a spec that observes a non-empty one";
          rejects "R22: an unobserved field"
            "mk: () -> { compare: (a, b) -> case a == b { 'true -> 'eq, 'false -> 'lt }, name: \"by value\" }, spec s { c = mk(), ensure c.compare(1, 1) == 'eq, ensure c.compare(1, 2) == 'lt }"
            "'mk' returns the field 'name' at its result (:1:11), which no spec observes; its specs observe only 'compare' there (spec 's' (:1:110))";
          rejects "a case on a parameter misses a label the specs pass"
            "f: x -> case x { 'a -> 1 }, spec s { ensure f('a) == 1, ensure f('b) == 2 }"
            "The case at :1:9 does not handle 'b, which spec 's' (:1:64) passes to parameter 1 of 'f'";
        ] );
      ( "re-typing specs",
        [
          (* Each use is compatible with the signatures, but spec R passes
             f's String to g's Num (formal core, case R14). *)
          rejects "R14: a spec that is ill-typed as a whole"
            "f: x -> \"one\", g: x -> 4, spec P { ensure f(1) == \"one\" }, spec Q { ensure g(2) == 4 }, spec R { ensure g(f(1)) == 4 }"
            "The expression at :1:107 has type String, but Num is expected";
          test "re-typing records no usages" (fun () ->
            let core =
              fst (Duetto.Lower.file (Duetto.Parse.parse (Lexing.from_string "f: x -> x, spec s { ensure f(1) == 1 }")))
            in
            let signatures = Hashtbl.create 8 in
            List.iter
              (fun (c : Duetto.Extract.candidate) -> Hashtbl.replace signatures c.usage.field.id c.scheme)
              (Duetto.Extract.file core (fst (Duetto.Spec.file core)));
            Alcotest.(check int) "usages" 0 (List.length (fst (Duetto.Spec.file ~signatures core))));
          test "re-typing finds the specs' warnings" (fun () ->
            let core =
              fst
                (Duetto.Lower.file
                   (Duetto.Parse.parse
                      (Lexing.from_string
                         "f: x -> case x { 'a -> 1 }, spec s { x = 'a, y = case x { 'a -> 1, 'b -> 2 }, ensure f(x) == 1 }")))
            in
            let signatures = Hashtbl.create 8 in
            List.iter
              (fun (c : Duetto.Extract.candidate) -> Hashtbl.replace signatures c.usage.field.id c.scheme)
              (Duetto.Extract.file core (fst (Duetto.Spec.file core)));
            Alcotest.(check (list string)) "warnings"
              [ "The case at :1:50 has a branch for 'b, which never reaches it" ]
              (List.map Duetto.Diagnostic.string_of_warning (snd (Duetto.Spec.file ~signatures core))));
        ] );
    ]
