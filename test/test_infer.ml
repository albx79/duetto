let failures = ref 0

let fail name fmt =
  incr failures;
  Printf.printf ("FAIL %s\n" ^^ fmt ^^ "\n") name

(* Infers the type of [src] as the value of a binding "e = src". Until
   structs are typed (3e), the expression may use only its own parameters
   and the built-ins. *)
let infer src =
  let core, _ = Duetto.Lower.file (Duetto.Parse.parse (Lexing.from_string ("e = " ^ src))) in
  match core.bindings with
  | [ b ] -> Duetto.Ty.to_string (Duetto.Infer.infer (Duetto.Infer.empty_env ()) b.value)
  | _ -> invalid_arg "infer: expected one binding"

let check name src expected =
  match infer src with
  | actual -> if actual <> expected then fail name "  expected: %s\n  actual:   %s" expected actual
  | exception Duetto.Diagnostic.Error e ->
      fail name "  expected: %s\n  actual error: %s" expected (Duetto.Diagnostic.string_of_error e)

(* Positions count from "e = ", so the source starts at column 5. *)
let check_error name src expected =
  match infer src with
  | actual -> fail name "  expected error: %s\n  actual type: %s" expected actual
  | exception Duetto.Diagnostic.Error e ->
      let actual = Duetto.Diagnostic.string_of_error e in
      if actual <> expected then fail name "  expected error: %s\n  actual error:   %s" expected actual

let () =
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

  if !failures > 0 then exit 1 else print_endline "infer tests passed"
