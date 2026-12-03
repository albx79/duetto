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

(* Infers the types of a file's locals, written "name: type" in source
   order and separated by "; ". *)
let infer_file src =
  let core, _ = Duetto.Lower.file (Duetto.Parse.parse (Lexing.from_string src)) in
  Duetto.Infer.file core
  |> List.map (fun ((v : Duetto.Core.var), t) -> v.name ^ ": " ^ Duetto.Ty.to_string t)
  |> String.concat "; "

let check_file name src expected =
  match infer_file src with
  | actual -> if actual <> expected then fail name "  expected: %s\n  actual:   %s" expected actual
  | exception Duetto.Diagnostic.Error e ->
      fail name "  expected: %s\n  actual error: %s" expected (Duetto.Diagnostic.string_of_error e)

let check_file_error name src expected =
  match infer_file src with
  | actual -> fail name "  expected error: %s\n  actual: %s" expected actual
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

  (* ---- Freshening by polarity (formal core, section 3.2) ---- *)
  let module S = Duetto.Scheme in
  let module T = Duetto.Ty in
  let origin = { Duetto.Position.filename = ""; line = 1; column = 1 } in
  let inst ?polarity ty = Duetto.Infer.instantiate ?polarity ~origin ~name:"f" 0 (S.of_ty ty) in
  let bounds t =
    match T.repr t with
    | T.Labels l -> (T.lower_bound l, T.upper_bound l)
    | _ -> invalid_arg "bounds: not a label set"
  in
  let parts t =
    match T.repr t with
    | T.Function (params, result) -> (params, result)
    | _ -> invalid_arg "parts: not a function"
  in
  let check_bounds name t expected =
    let show (lower, upper) =
      Printf.sprintf "lower [%s], upper %s" (String.concat "; " lower)
        (match upper with None -> "any" | Some u -> "[" ^ String.concat "; " u ^ "]")
    in
    let actual = bounds t in
    if actual <> expected then fail name "  expected: %s\n  actual:   %s" (show expected) (show actual)
  in
  let unit = S.Record ([], S.Closed) in
  let ab = S.Labels [ "a"; "b" ] in

  check_bounds "a result is a source: its labels are the lower bound"
    (snd (parts (inst (S.Function ([ unit ], ab))))) ([ "a"; "b" ], None);
  check_bounds "a parameter is a sink: its labels are the upper bound"
    (List.hd (fst (parts (inst (S.Function ([ ab ], S.Num)))))) ([], Some [ "a"; "b" ]);
  let callback = List.hd (fst (parts (inst (S.Function ([ S.Function ([ ab ], S.Num) ], S.Num))))) in
  check_bounds "a callback's parameter flips back to a source"
    (List.hd (fst (parts callback))) ([ "a"; "b" ], None);
  let callback = List.hd (fst (parts (inst (S.Function ([ S.Function ([ S.Num ], ab) ], S.Num))))) in
  check_bounds "a callback's result is a sink" (snd (parts callback)) ([], Some [ "a"; "b" ]);
  (match T.repr (List.hd (fst (parts (inst (S.Function ([ S.Record ([ ("f", S.List ab) ], S.Closed) ], S.Num)))))) with
   | T.Record ([ (_, T.List l) ], _) ->
       check_bounds "list elements and record fields keep the polarity" l ([], Some [ "a"; "b" ])
   | _ -> fail "list elements and record fields keep the polarity" "  unexpected shape");

  (* The flipped copy, for checking a field against its own signature. *)
  let params, result = parts (inst ~polarity:Duetto.Infer.Negative (S.Function ([ ab ], S.Labels [ "c" ]))) in
  check_bounds "fresh⁻: a parameter is a source" (List.hd params) ([ "a"; "b" ], None);
  check_bounds "fresh⁻: a result is a sink" result ([], Some [ "c" ]);

  (* A sink remembers whose signature restricts it, for messages. *)
  (match T.repr (List.hd (fst (parts (inst (S.Function ([ ab ], S.Num)))))) with
   | T.Labels l ->
       (match (T.label_repr l).upper with
        | [ (_, { T.signature = Some "f"; _ }) ] -> ()
        | _ -> fail "a sink names its signature" "  wrong handler")
   | _ -> fail "a sink names its signature" "  not a label set");

  (* Never: a source of no values fits any type; a sink stays Never. *)
  let _, result = parts (inst (S.Function ([ unit ], S.List S.Never))) in
  if T.to_string result <> "[?X]" then fail "Never in a result becomes a variable" "  %s" (T.to_string result);
  let params, _ = parts (inst (S.Function ([ S.Never ], S.Num))) in
  if T.to_string (List.hd params) <> "Never" then
    fail "Never in a parameter stays Never" "  %s" (T.to_string (List.hd params));

  (* One generalization variable is one variable, at any polarity. *)
  let params, result = parts (inst (S.Function ([ S.Var 0 ], S.Var 0))) in
  Duetto.Unify.unify (List.hd params) T.Num;
  if T.to_string result <> "Num" then fail "a variable is shared" "  %s" (T.to_string result);

  if !failures > 0 then exit 1 else print_endline "infer tests passed"
