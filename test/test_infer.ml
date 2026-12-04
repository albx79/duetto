let test name f = Alcotest.test_case name `Quick f

(* Infers the type of [src] as the value of a binding "e = src". Until
   structs are typed (3e), the expression may use only its own parameters
   and the built-ins. *)
let infer src =
  let core, _ = Duetto.Lower.file (Duetto.Parse.parse (Lexing.from_string ("e = " ^ src))) in
  match core.bindings with
  | [ b ] -> Duetto.Ty.to_string (Duetto.Infer.infer (Duetto.Infer.empty_env ()) b.value)
  | _ -> invalid_arg "infer: expected one binding"

let check name src expected =
  test name (fun () ->
    match infer src with
    | actual -> Alcotest.(check string) name expected actual
    | exception Duetto.Diagnostic.Error e ->
        Alcotest.failf "expected: %s\nactual error: %s" expected (Duetto.Diagnostic.string_of_error e) )

(* Positions count from "e = ", so the source starts at column 5. *)
let check_error name src expected =
  test name (fun () ->
    match infer src with
    | actual -> Alcotest.failf "expected error: %s\nactual type: %s" expected actual
    | exception Duetto.Diagnostic.Error e ->
        let actual = Duetto.Diagnostic.string_of_error e in
        Alcotest.(check string) name expected actual )

(* Infers the types of a file's locals, written "name: type" in source
   order and separated by "; ". *)
let infer_file src =
  let core, _ = Duetto.Lower.file (Duetto.Parse.parse (Lexing.from_string src)) in
  let types, warnings = Duetto.Infer.file core in
  ( types
    |> List.map (fun ((v : Duetto.Core.var), t) -> v.name ^ ": " ^ Duetto.Ty.to_string t)
    |> String.concat "; ",
    List.map Duetto.Diagnostic.string_of_warning warnings )

let check_file name src expected =
  test name (fun () ->
    match infer_file src with
    | actual, _ -> Alcotest.(check string) name expected actual
    | exception Duetto.Diagnostic.Error e ->
        Alcotest.failf "expected: %s\nactual error: %s" expected (Duetto.Diagnostic.string_of_error e) )

let check_file_error name src expected =
  test name (fun () ->
    match infer_file src with
    | actual, _ -> Alcotest.failf "expected error: %s\nactual: %s" expected actual
    | exception Duetto.Diagnostic.Error e ->
        let actual = Duetto.Diagnostic.string_of_error e in
        Alcotest.(check string) name expected actual )

let check_warnings name src expected =
  test name (fun () ->
    match infer_file src with
    | _, actual ->
        Alcotest.(check (list string)) name expected actual
    | exception Duetto.Diagnostic.Error e ->
        Alcotest.failf "expected success\nactual error: %s" (Duetto.Diagnostic.string_of_error e) )

module Polarity = struct
  module S = Duetto.Scheme
  module T = Duetto.Ty
  let origin = { Duetto.Position.filename = ""; line = 1; column = 1 }
  let inst ?polarity ty = Duetto.Infer.instantiate ?polarity ~origin ~name:"f" 0 (S.of_ty ty)
  let bounds t = match T.repr t with
    | T.Labels l -> (T.lower_bound l, T.upper_bound l)
    | _ -> invalid_arg "bounds: not a label set"
  let parts t = match T.repr t with
    | T.Function (params, result) -> (params, result)
    | _ -> invalid_arg "parts: not a function"
  let check_bounds name t expected =
    Alcotest.(check (pair (list string) (option (list string)))) name expected (bounds t)
  let unit = S.Record ([], S.Closed)
  let ab = S.Labels [ "a"; "b" ]
end

let () =
  let cases = [
  check "number" "1" "Num";
  check "string" "\"a\"" "String";
  check "list" "[1, 2]" "[Num]";
  check "empty list" "[]" "[?X]";
  check "list of lists" "[[1], []]" "[[Num]]";

  check "identity" "x -> x" "(?X) -> X";
  check "two parameters" "(x, y) -> x" "(?X, ?Y) -> X";
  check "no parameters" "() -> 42" "() -> Num";
  check "calling with no arguments" "f -> f()" "(() -> ?X) -> X";
  check "calling with one argument" "f -> f(1)" "((Num) -> ?X) -> X";
  check "a curried function" "x -> y -> x" "(?X) -> (?Y) -> X";
  check "application" "(f, x) -> f(f(x))" "((?X) -> X, X) -> X";

  check "projection" "r -> r.a" "({ a: ?X, .. }) -> X";
  check "two projections" "r -> r.a + r.b" "({ a: Num, b: Num, .. }) -> Num";
  check "nested projection" "r -> r.a.b" "({ a: { b: ?X, .. }, .. }) -> X";

  (* Operators and built-ins get fresh copies of their signatures. *)
  check "arithmetic" "x -> -x * 2 + 1" "(Num) -> Num";
  check "concatenation" "s -> s ++ \"!\"" "(String) -> String";
  check "length" "xs -> length(xs)" "([?X]) -> Num";
  check "a fresh copy at each use" "(xs, ys) -> length(xs) + length(ys)" "([?X], [?Y]) -> Num";
  check "fold" "xs -> fold(xs, 0, (sum, x) -> sum + x)" "([Num]) -> Num";
  check "map" "xs -> map(xs, x -> x.name)" "([{ name: ?X, .. }]) -> [X]";
  (* The callback's result is negative in filter's signature, so it gets
     the upper bound 'true | 'false (formal core, section 3.2). *)
  check "filter" "(xs, f) -> filter(xs, f)" "([?X], (X) -> 'true | 'false) -> [X]";

  (* Errors, with the types as they were before unification. *)
  check_error "an element of another type" "[1, \"a\"]"
    "The expression at :1:9 has type String, but Num is expected";
  check_error "an argument of another type" "1 + \"a\""
    "The expression at :1:9 has type String, but Num is expected";
  (* The arguments of + are inferred before they are unified with its
     parameters, so x.a is not yet known to be a Num. *)
  check_error "a record where a list is expected" "x -> x.a + length(x)"
    "The expression at :1:23 has type { a: ?X, .. }, but [?Y] is expected";
  (* Both types are named together, so X and Y are different variables,
     and printed as they were before unification bound Y to [X]. *)
  check_error "types shown as before unification" "[y -> y, z -> length(z)]"
    "The expression at :1:14 has type ([?X]) -> Num, but (?Y) -> Y is expected";
  check_error "calling a number" "x -> length(x)(1)"
    "The expression at :1:10 has type Num, which is not a function, so it cannot be called";
  check_error "too many arguments" "x -> length(x, 1)"
    "The function at :1:10 takes 1 argument, but is given 2";
  check_error "no arguments" "length()" "The function at :1:5 takes 1 argument, but is given 0";
  check_error "infinite type through a call" "x -> x(x)"
    "The expression at :1:10 would have a type that contains itself";
  check_error "infinite type through a list" "x -> [x, [x]]"
    "The expression at :1:14 would have a type that contains itself";

  (* ---- Structs (formal core, section 4) ---- *)
  check "record" "{ b: 1, a: \"s\" }" "{ b: Num, a: String }";
  check "empty record" "{}" "{}";
  check "nested fields refer to each other" "{ a: 1, b: a }" "{ a: Num, b: Num }";
  check "locals are not fields" "{ a = 1, b: a }" "{ b: Num }";
  check "block" "{ a = 1, << a + 1 }" "Num";
  check "block in a lambda" "x -> { y = x + 1, << [y] }" "(Num) -> [Num]";
  check_error "two record shapes in one list" "[{ a: 1 }, { b: 2 }]"
    "The expression at :1:16 has type { b: Num }, but { a: Num } is expected: the field 'a' is missing";
  check_error "an exact record lacks a field" "f -> f({ a: 1, b: 2 }) + f({ a: 1 })"
    "The expression at :1:32 has type { a: Num }, but { a: Num, b: Num } is expected: the field 'b' is missing";

  (* Every local is generalized (formal core, sections 4.2 and 9.2). *)
  check_file "a polymorphic local" "id = x -> x" "id: (?X) -> X";
  check_file "used at two types" "id = x -> x, a = id(1), b = id(\"s\")"
    "id: (?X) -> X; a: Num; b: String";
  check_file "a computed local is generalized too"
    "none = [], xs = [none, [1]], ys = [none, [\"s\"]]"
    "none: [?X]; xs: [[Num]]; ys: [[String]]";
  check_file "typed in dependency order, not source order" "a = id(1), id = x -> x"
    "a: Num; id: (?X) -> X";
  check_file "a generalized local in a block" "y = { id = x -> x, a = id(1), << id(\"s\") }"
    "y: String";
  check_file "a record local is generalized as a whole"
    "r = { id: x -> x }, a = r.id(1), b = r.id(\"s\")"
    "r: { id: (?X) -> X }; a: Num; b: String";
  check_file "the shape of a call" "apply = (f, x) -> f(x), n = apply(x -> x + 1, 2)"
    "apply: ((?X) -> ?Y, X) -> Y; n: Num";
  check_file "an open record parameter" "get = r -> r.a, x = get({ a: 1, b: \"s\" })"
    "get: ({ a: ?X, .. }) -> X; x: Num";
  check_file_error "a zero-argument function given an argument" "f = () -> 1, x = f(1)"
    "The expression at :1:20 has type Num, but {} is expected";

  (* Recursion is monomorphic within a component. *)
  check_file "mutual recursion" "f = x -> g(x), g = x -> f(x)"
    "f: (?X) -> ?Y; g: (?X) -> ?Y";
  check_file_error "no polymorphic recursion" "f = x -> { a = f(1), b = f(\"s\"), << x }"
    "The expression at :1:28 has type String, but Num is expected";

  (* Fields of nested records are not generalized (formal core, section
     4.2, steps 5 and 6). *)
  check_file_error "case R19"
    "r = { id: x -> x, both: () -> { a = id(1), b = id(\"s\"), << a } }"
    "The expression at :1:51 has type String, but Num is expected";
  check_file_error "nor is a local in a component with a field"
    "r = { first: x -> swap(x), swap = x -> first(x), a: swap(1), b: swap(\"s\") }"
    "The expression at :1:70 has type String, but Num is expected";
  check_file "which locals alone would be"
    "r = { first = x -> swap(x), swap = x -> first(x), a: swap(1), b: swap(\"s\") }"
    "r: { a: ?X, b: ?Y }";
  check_file_error "nor does a later local generalize a field's variables"
    "r = { id: x -> x, g = y -> id(y), a: g(1), b: g(\"s\") }"
    "The expression at :1:49 has type String, but Num is expected";

    test "a result is a source: its labels are the lower bound" (fun () ->
      let open Polarity in
      check_bounds "a result is a source: its labels are the lower bound"
          (snd (parts (inst (S.Function ([ unit ], ab))))) ([ "a"; "b" ], None));
    test "a parameter is a sink: its labels are the upper bound" (fun () ->
      let open Polarity in
      check_bounds "a parameter is a sink: its labels are the upper bound"
          (List.hd (fst (parts (inst (S.Function ([ ab ], S.Num)))))) ([], Some [ "a"; "b" ]));
    test "a callback's parameter flips back to a source" (fun () ->
      let open Polarity in
      let callback = List.hd (fst (parts (inst (S.Function ([ S.Function ([ ab ], S.Num) ], S.Num))))) in
      check_bounds "a callback's parameter flips back to a source"
          (List.hd (fst (parts callback))) ([ "a"; "b" ], None));
    test "a callback's result is a sink" (fun () ->
      let open Polarity in
      let callback = List.hd (fst (parts (inst (S.Function ([ S.Function ([ S.Num ], ab) ], S.Num))))) in
      check_bounds "a callback's result is a sink" (snd (parts callback)) ([], Some [ "a"; "b" ]));
    test "list elements and record fields keep the polarity" (fun () ->
      let open Polarity in
      (match T.repr (List.hd (fst (parts (inst (S.Function ([ S.Record ([ ("f", S.List ab) ], S.Closed) ], S.Num)))))) with
         | T.Record ([ (_, T.List l) ], _) ->
             check_bounds "list elements and record fields keep the polarity" l ([], Some [ "a"; "b" ])
         | _ -> Alcotest.fail "unexpected shape"));
    test "fresh⁻: a parameter is a source" (fun () ->
      let open Polarity in
      (* The flipped copy, for checking a field against its own signature. *)
      let params, _ = parts (inst ~polarity:Duetto.Ty.Negative (S.Function ([ ab ], S.Labels [ "c" ]))) in
      check_bounds "fresh⁻: a parameter is a source" (List.hd params) ([ "a"; "b" ], None));
    test "fresh⁻: a result is a sink" (fun () ->
      let open Polarity in
      let _, result = parts (inst ~polarity:Duetto.Ty.Negative (S.Function ([ ab ], S.Labels [ "c" ]))) in
      check_bounds "fresh⁻: a result is a sink" result ([], Some [ "c" ]));
    test "a sink names its signature" (fun () ->
      let open Polarity in
      (* A sink remembers whose signature restricts it, for messages. *)
      (match T.repr (List.hd (fst (parts (inst (S.Function ([ ab ], S.Num)))))) with
         | T.Labels l ->
             (match (T.label_repr l).upper with
              | [ (_, { T.kind = Duetto.Diagnostic.Signature "f"; _ }) ] -> ()
              | _ -> Alcotest.fail "wrong handler")
         | _ -> Alcotest.fail "not a label set"));
    test "Never in a result becomes a variable" (fun () ->
      let open Polarity in
      (* Never: a source of no values fits any type; a sink stays Never. *)
      let _, result = parts (inst (S.Function ([ unit ], S.List S.Never))) in
      Alcotest.(check string) "result" "[?X]" (T.to_string result));
    test "Never in a parameter stays Never" (fun () ->
      let open Polarity in
      let params, _ = parts (inst (S.Function ([ S.Never ], S.Num))) in
      Alcotest.(check string) "parameter" "Never" (T.to_string (List.hd params)));
    test "a variable is shared" (fun () ->
      let open Polarity in
      (* One generalization variable is one variable, at any polarity. *)
      let params, result = parts (inst (S.Function ([ S.Var 0 ], S.Var 0))) in
      Duetto.Unify.unify (List.hd params) T.Num;
      Alcotest.(check string) "result" "Num" (T.to_string result));
  (* ---- Labels, == and case (formal core, sections 3.1 and 3.2) ---- *)
  check "a label" "'a" "'a";
  check "a list of labels" "['a, 'b]" "['a | 'b]";
  check "==" "x -> x == 1" "(Num) -> 'true | 'false";
  check "== on any type" "(x, y) -> x == y" "(?X, X) -> 'true | 'false";
  check_error "== on two types" "1 == \"a\"" "The expression at :1:10 has type String, but Num is expected";
  check "case" "case 'a { 'a -> 1, 'b -> 2 }" "Num";
  check "a case on a parameter" "x -> case x { 'a -> 1, 'b -> 2 }" "('a | 'b) -> Num";
  check "a case on ==" "x -> case x == 1 { 'true -> 'yes, 'false -> 'no }" "(Num) -> 'yes | 'no";
  check_error "a label the case does not handle" "case 'c { 'a -> 1, 'b -> 2 }"
    "The label 'c from :1:10 can reach the case at :1:5, which does not handle it";
  check_error "a case that handles only one result of ==" "x -> case x == 1 { 'true -> 0 }"
    "The label 'false from :1:15 can reach the case at :1:10, which does not handle it";
  check_error "a case on a number" "case 1 { 'a -> 1, 'b -> 2 }"
    "The expression at :1:10 has type Num, but 'a | 'b is expected";
  check_error "branches of different types" "x -> case x { 'a -> 1, 'b -> \"s\" }"
    "The expression at :1:34 has type String, but Num is expected";
  check_error "a label a signature does not accept" "xs -> filter(xs, x -> 'maybe)"
    "The label 'maybe from :1:27 can reach 'filter' at :1:11, which does not accept it";

  (* Label sets are shared by every use of a local (formal core, section
     3.2): case R18, with locals in place of fields. *)
  check_file "a local's label set is shared" "v = 'a, f = () -> v, g = () -> [v, 'b]"
    "v: 'a | 'b; f: () -> 'a | 'b; g: () -> ['a | 'b]";
  check_file_error "so one use can break another, as in case R18"
    "v = 'a, f = () -> v, h = () -> case f() { 'a -> 1 }, g = () -> length([v, 'b])"
    "The label 'b from :1:75 can reach the case at :1:32, which does not handle it";
  check_file "a function's parameter gets every label passed to it"
    "f = x -> case x { 'a -> 1, 'b -> 2 }, n = f('a) + f('b)"
    "f: ('a | 'b) -> Num; n: Num";
  check_file_error "a label passed to a case that does not handle it"
    "f = x -> case x { 'a -> 1 }, n = f('b)"
    "The label 'b from :1:36 can reach the case at :1:10, which does not handle it";

  (* Unreachable branches are warnings, judged once all constraints are in
     (formal core, section 3.1). *)
  check_warnings "an unreachable branch, as in case A11" "x = 'a, y = case x { 'a -> 1, 'b -> 2 }"
    [ "The case at :1:13 has a branch for 'b, which never reaches it" ];
  check_warnings "found after a later use" "f = x -> case x { 'a -> 1, 'b -> 2 }, n = f('a)"
    [ "The case at :1:10 has a branch for 'b, which never reaches it" ];
  check_warnings "no warning when every branch is reached"
    "f = x -> case x { 'a -> 1, 'b -> 2 }, n = f('a) + f('b)" [];
  check_warnings "no warning when nothing reaches the case" "f = x -> case x { 'a -> 1, 'b -> 2 }" [];

  ] in
  Alcotest.run "infer" [ ("infer", cases) ]
