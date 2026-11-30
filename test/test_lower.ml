let failures = ref 0

let fail name fmt =
  incr failures;
  Printf.printf ("FAIL %s\n" ^^ fmt ^^ "\n") name

let lower src = Duetto.Lower.file (Duetto.Parse.parse (Lexing.from_string src))

(* Lowering must succeed, and its debug rendering must be [expected]. *)
let check name src expected =
  match lower src with
  | (core, _) ->
      let actual = Duetto.Core.to_string core in
      if actual <> expected then fail name "  expected: %s\n  actual:   %s" expected actual
  | exception Duetto.Diagnostic.Error e ->
      fail name "  expected success\n  actual error: %s" (Duetto.Diagnostic.string_of_error e)

let check_error name src expected =
  match lower src with
  | _ -> fail name "  expected error: %s\n  actual: success" expected
  | exception Duetto.Diagnostic.Error e ->
      let actual = Duetto.Diagnostic.string_of_error e in
      if actual <> expected then
        fail name "  expected error: %s\n  actual error:   %s" expected actual

let check_warnings name src expected =
  match lower src with
  | (_, warnings) ->
      let actual = List.map Duetto.Diagnostic.string_of_warning warnings in
      if actual <> expected then
        fail name "  expected: [%s]\n  actual:   [%s]"
          (String.concat "; " expected) (String.concat "; " actual)
  | exception Duetto.Diagnostic.Error e ->
      fail name "  expected success\n  actual error: %s" (Duetto.Diagnostic.string_of_error e)

let not_supported feature position =
  Printf.sprintf "%s, at %s, is not supported by the type checker yet" feature position

(* Files under examples/, passed as arguments by test/dune. *)
let check_example path =
  let ic = open_in_bin path in
  let src = really_input_string ic (in_channel_length ic) in
  close_in ic;
  let lexbuf = Lexing.from_string src in
  Lexing.set_filename lexbuf path;
  match Duetto.Lower.file (Duetto.Parse.parse lexbuf) with
  | (_, []) -> ()
  | (_, warnings) ->
      fail path "  expected no warnings\n  actual: %s"
        (String.concat "; " (List.map Duetto.Diagnostic.string_of_warning warnings))
  | exception Duetto.Diagnostic.Error e ->
      fail path "  expected success\n  actual error: %s" (Duetto.Diagnostic.string_of_error e)

let () =
  let examples = Array.to_list Sys.argv |> List.tl |> List.sort compare in
  if examples = [] then fail "examples" "  no example files were passed";
  List.iter check_example examples;

  (* Operators become calls of built-ins (formal core, section 2.2). *)
  check "arithmetic" "x = 1 + 2 * 3" "x#0 = %+(1, %*(2, 3))";
  check "unary minus" "a = 1, x = -a" "a#0 = 1,\nx#1 = %neg(a#0)";
  check "concatenation" "s = \"a\" ++ \"b\"" "s#0 = %++(\"a\", \"b\")";
  check "length is a built-in" "n = length([1, 2])" "n#0 = %length([1, 2])";
  check "list built-ins" "xs = [1], ys = map(filter(xs, x -> x == 1), x -> x), n = fold(ys, 0, (a, x) -> a + x)"
    "xs#0 = [1],\nys#1 = %map(%filter(xs#0, (x#3) -> x#3 == 1), (x#4) -> x#4),\nn#2 = %fold(ys#1, 0, (a#5, x#6) -> %+(a#5, x#6))";
  check "a local shadows a built-in" "length = 3, n = length" "length#0 = 3,\nn#1 = length#0";

  (* Fields of the file are typed by signatures; everything else is a
     binding with an id. *)
  check "a spec uses a field"
    "answer: () -> 42, spec the answer is 42 { x = answer(), ensure x == 42 }"
    "answer#0: () -> 42,\nspec the answer is 42 { x#1 = answer(), ensure x#1 == 42 }";
  check "a spec sees fields defined after it"
    "spec s { ensure answer() == 1 }, answer: () -> 1"
    "answer#0: () -> 1,\nspec s { ensure answer() == 1 }";
  check "nested code uses a field" "a: 1, b = { c = a, << c }"
    "a#0: 1,\nb#1 = { c#2 = a, << c#2 }";
  check "nested fields refer to each other" "r = { a: 1, b: a }" "r#0 = { a#1: 1, b#2: a#1 }";
  check "block" "y = { a = 1, << a + 1 }" "y#0 = { a#1 = 1, << %+(a#1, 1) }";
  check "case on labels" "f = x -> case x { 'a -> 1, 'b -> 2 }"
    "f#0 = (x#1) -> case x#1 { 'a -> 1, 'b -> 2 }";

  (* Scoping (spec, section 3.5). *)
  check "lambda bindings are mutually recursive" "f = x -> g(x), g = x -> f(x)"
    "f#0 = (x#2) -> g#1(x#2),\ng#1 = (x#3) -> f#0(x#3)";
  check "a lambda binding sees later computed bindings" "f = x -> c, c = 1"
    "f#0 = (x#2) -> c#1,\nc#1 = 1";
  check_error "a computed binding does not see later ones" "a = b, b = 1"
    "'b' at :1:5 is defined later in the same struct: a binding that is not a lambda is visible only to later entries";
  check_error "nor does a lambda inside it" "a = map(x -> c), c = 1, map = f -> f"
    "'c' at :1:14 is defined later in the same struct: a binding that is not a lambda is visible only to later entries";
  check "a pun finds the name outside the struct" "x = 1, r = { x }" "x#0 = 1,\nr#1 = { x#2: x#0 }";
  check "a parameter shadows a local" "x = 1, f = x -> x" "x#0 = 1,\nf#1 = (x#2) -> x#2";
  check_error "unknown name" "x = y" "Unknown name 'y' at :1:5";
  check_error "duplicate binding" "x = 1, x = 2" "'x' at :1:8 is already defined in the same scope";
  check_error "duplicate parameter" "f = (x, x) -> x" "'x' at :1:5 is already defined in the same scope";

  (* Types in specs: aliases are expanded, and ?A and ..?R are scoped to
     the spec (spec, section 4.7). *)
  check "type variables" "identity: x -> x, spec identity { x = some(?A), ys = some([A]), ensure identity(x) == x }"
    "identity#0: (x#1) -> x#1,\nspec identity { x#2 = some(?A), ys#3 = some([A]), ensure identity(x#2) == x#2 }";
  check "rows" "spec rows { p = some({ name: String, .. }), q = some({ id: Num, ..?R }), r = some({ ..R }) }"
    "spec rows { p#0 = some({ name: String, .. }), q#1 = some({ id: Num, ..?R }), r#2 = some({ ..R }) }";
  check "aliases are expanded"
    "Bool: 'true | 'false, Ordering(A): { compare: (A, A) -> 'lt | 'eq | 'gt }, spec s { b = some(Bool), o = some(Ordering(Num)) }"
    "spec s { b#0 = some('true | 'false), o#1 = some({ compare: (Num, Num) -> 'lt | 'eq | 'gt }) }";
  check "aliases in any order, and private to a spec"
    "spec s { NumOrd = Ordering(Num), o = some(NumOrd) }, Ordering(A): { compare: (A, A) -> Num }"
    "spec s { o#0 = some({ compare: (Num, Num) -> Num }) }";
  check "unions are flattened" "Bool = 'true | 'false, Tri = Bool | 'maybe, spec s { t = some(Tri) }"
    "spec s { t#0 = some('true | 'false | 'maybe) }";
  check "zero-argument function type" "spec s { f = some(() -> Num) }" "spec s { f#0 = some(() -> Num) }";

  check_error "unknown type" "spec s { x = some(Strng) }" "Unknown type 'Strng' at :1:19";
  check_error "a variable before its ?" "spec s { y = some(A), x = some(?A) }" "Unknown type 'A' at :1:19";
  check_error "a variable introduced twice" "spec s { x = some(?A), y = some(?A) }"
    "'?A' at :1:33: the variable A is already introduced, so later occurrences are written 'A'";
  check_error "type arity" "Ordering(A): { compare: (A, A) -> Num },\nspec s { o = some(Ordering) }"
    "The type 'Ordering' at :2:19 takes 1 argument, but is given 0";
  check_error "duplicate type" "Bool = 'a, Bool = 'b" "The type 'Bool' at :1:12 is already defined in the same scope";
  check_error "a built-in type cannot be redefined" "Num = String"
    "The type 'Num' at :1:1 is already defined in the same scope";
  check_error "duplicate record field" "spec s { x = some({ a: Num, a: Num }) }"
    "The record type at :1:19 has the field 'a' more than once";
  check_error "a union member that is not a label" "spec s { x = some('a | Num) }"
    "The union at :1:19 has a member that is neither a label nor a record: a union may contain only labels and records";
  check_error "an unused alias is still checked" "Pair = { a: Strng }" "Unknown type 'Strng' at :1:13";
  check_error "some outside a spec" "x = some(Num)" "'some' at :1:5 is available only in specs";
  check_error "duplicate case label" "f = x -> case x { 'a -> 1, 'a -> 2 }"
    "The label 'a at :1:28 already has a branch in the same case";

  (* A repeated member is a warning, found after expansion (spec, section
     4.2), and reported once however often its alias is used. *)
  check_warnings "repeated label" "spec s { x = some('a | 'a) }" [ "The union at :1:19 contains 'a more than once" ];
  check_warnings "repeated label through an alias" "Bool = 'true | 'false, spec s { x = some(Bool | 'true) }"
    [ "The union at :1:42 contains 'true more than once" ];
  check_warnings "repeated label in an alias used twice" "T = 'a | 'a, spec s { x = some(T), y = some(T) }"
    [ "The union at :1:5 contains 'a more than once" ];
  check_warnings "no repetition" "spec s { x = some('a | 'b) }" [];

  (* Outside the formal core's fragment. *)
  check_error "do" "x = { do f(), << 1 }" (not_supported "A 'do' entry" ":1:7");
  check_error "ensure outside a spec" "ensure 1 == 1" (not_supported "An 'ensure' outside a spec" ":1:1");
  check_error "a spec that uses a local" "helper = x -> x, spec s { ensure helper(1) == 1 }"
    (not_supported "A spec that uses the file's local 'helper'" ":1:34");
  check_error "case on a number" "f = x -> case x { 1 -> 2 }"
    (not_supported "A case pattern other than a label" ":1:19");
  check_error "recursive alias" "Chain = { next: Chain }" (not_supported "The recursive type 'Chain'" ":1:17");
  check_error "type variable in an alias" "Pair = { a: ?A }"
    (not_supported "A type variable in a type alias that is not a parameter" ":1:13");
  check_error "union of records" "spec s { x = some({ a: Num } | { b: Num }) }"
    (not_supported "A union of records" ":1:19");
  check_error "module path" "spec s { x = some(m.Bool) }"
    (not_supported "A type reached through a module path" ":1:19");
  check_error "some inside an expression" "spec s { x = [some(Num)] }"
    (not_supported "'some' other than as the whole value of a spec local" ":1:15");

  if !failures > 0 then exit 1 else print_endline "lower tests passed"
