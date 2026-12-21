open Duetto

let test name f = Alcotest.test_case name `Quick f
let lower src = fst (Lower.file (Parse.parse (Lexing.from_string src)))
let check src = Check.source (Lexing.from_string src)
let spec src = List.hd (check src).specs
let binding (spec : Spec.checked) name =
  snd (List.find (fun ((v : Core.var), _) -> v.name = name) spec.bindings)
let names requests = List.map (fun (r : Spec.request) -> r.binding.name) requests
let equal name expected actual = Alcotest.(check bool) name true (expected = actual)
let interface = "Ordering(A): { compare: (A, A) -> Num },\n"

let error name src predicate = test name (fun () ->
  match check src with
  | _ -> Alcotest.fail "expected a diagnostic"
  | exception Diagnostic.Error e ->
      if not (predicate e) then Alcotest.fail (Diagnostic.string_of_error e))

let invalid name src expected = error name src (function
  | Diagnostic.Invalid_law { message; position } ->
      Alcotest.(check string) "message" expected message;
      Alcotest.(check bool) "source position" true (position.line > 0);
      true
  | _ -> false)

let () = Alcotest.run "checked spec metadata" [
  "types", [
    test "binding types come from rechecking final signatures" (fun () ->
      let src = {|identity: x -> x,
spec broad { x = some('a | 'b), ensure identity(x) == x },
spec narrow { x = 'a, result = identity(x), ensure result == 'a }|} in
      let core = lower src in
      let first = (Spec.elaborate_full ~index:1 (List.nth core.specs 1)).checked in
      let final = List.nth (Check.file core).specs 1 in
      (match binding first "result", binding final "result", binding final "x" with
       | Spec_type.Labels first, Spec_type.Labels result, Spec_type.Labels x ->
           equal "initial result" ["a"] first.lower;
           equal "signature result" ["a"; "b"] (List.sort compare result.lower);
           equal "signature parameter bound" (Some ["a"; "b"]) x.upper
       | _ -> Alcotest.fail "expected label types");
      equal "binding order" ["x"; "result"]
        (List.map (fun ((v : Core.var), _) -> v.name) final.bindings));
    test "shared unresolved types and empty-list origins survive" (fun () ->
      let s = spec "spec locals { f = x -> x, g = f, xs = [], ys = xs }" in
      equal "function sharing" (binding s "f") (binding s "g");
      (match binding s "f" with
       | Spec_type.Function ([Spec_type.Unresolved a], Spec_type.Unresolved b) ->
           equal "parameter/result sharing" a.id b.id;
           equal "not an empty origin" false a.empty_origin
       | _ -> Alcotest.fail "expected an unresolved identity function");
      equal "list sharing" (binding s "xs") (binding s "ys");
      (match binding s "xs" with
       | Spec_type.List (Spec_type.Unresolved { empty_origin = true; _ }) -> ()
       | _ -> Alcotest.fail "expected a retained empty-list origin");
      equal "no requests" [] s.requests);
    test "snapshot is immutable and retains label sharing and bounds" (fun () ->
      let at = { Position.filename = ""; line = 1; column = 1 } in
      let l = Ty.fresh_labels ~lower:["a", at]
          ~upper:[(["a"; "b"], { Ty.at; kind = Diagnostic.Ensure })] () in
      let freeze = Spec_type.freezer ~type_id:Fun.id ~row_id:Fun.id () in
      let first = freeze l and second = freeze (Ty.List l) in
      (match l with Ty.Labels l -> l.lower <- []; l.upper <- [] | _ -> assert false);
      match first, second with
      | Spec_type.Labels a, Spec_type.List (Spec_type.Labels b) ->
          equal "sharing" a.id b.id;
          equal "lower copied" ["a"] a.lower;
          equal "upper copied" (Some ["a"; "b"]) a.upper
      | _ -> Alcotest.fail "expected frozen labels");
    test "snapshot IDs are independent of previous checks" (fun () ->
      let src = "spec locals { f = x -> x.a, label = 'a, xs = [] }" in
      let first = spec src in
      ignore (spec "spec other { x = some(?A), xs = [] }");
      equal "deterministic metadata" first.bindings (spec src).bindings);
  ];
  "requests and subjects", [
    test "anchoring includes all variables in whole recipe requests" (fun () ->
      let s = spec (interface ^ {|Eq(A): { eq: (A, A) -> 'true | 'false },
spec `Ordering` agrees with `Eq` {
  ord = every(Ordering(?A)), eq = every(Eq(A)),
  x = some(A), opaque = some(?B),
  helper = some({ run: (A) -> B, state: { tag: Num, ..?R }, .. }),
  extra = some({ name: String, ..R }),
  ensure ord.compare(x, x) == 0
}|}) in
      equal "all requests" ["ord"; "eq"; "x"; "opaque"; "helper"; "extra"] (names s.requests);
      equal "recipe requests" ["ord"; "eq"; "helper"] (names s.recipe_requests);
      equal "subjects" ["ord"; "eq"] (names s.subjects);
      equal "both types anchored, including one introduced by data some"
        (List.map fst s.core.type_var_names) s.anchored_types;
      Alcotest.(check int) "named and anonymous rows anchored" 2 (List.length s.anchored_rows);
      let r = fst (List.hd s.core.row_var_names) in
      (match binding s "extra" with
       | Spec_type.Record (_, Spec_type.Rigid_row row) ->
           equal "source row ID" r row.id;
           equal "whole-spec lacks" ["name"; "tag"] row.lacks
       | _ -> Alcotest.fail "expected rigid row");
      (match binding s "x", binding s "ord" with
       | Spec_type.Rigid a,
         Spec_type.Record (["compare", Spec_type.Function ([Spec_type.Rigid b; Spec_type.Rigid c], Spec_type.Num)], _) ->
           equal "source type ID" (fst (List.hd s.core.type_var_names)) a;
           equal "shared anchor" (a, a) (b, c)
       | _ -> Alcotest.fail "expected shared rigid A"));
    test "recipe-free variables remain unanchored" (fun () ->
      let s = spec "spec opaque { x = some(?A), r = some({ ..?R }) }" in
      equal "types" [] s.anchored_types;
      equal "rows" [] s.anchored_rows;
      equal "recipes" [] s.recipe_requests);
    test "nested functions are recipe requests" (fun () ->
      let s = spec "spec nested { fs = some([{ apply: (Num) -> Num }]) }" in
      equal "whole list requested" ["fs"] (names s.recipe_requests));
    test "marks retain occurrences and resolve a shadowed alias" (fun () ->
      let s = spec {|F: (String) -> String,
spec `F` agrees with `F` {
  F = (Num) -> Num,
  f = every(F), ensure f(1) == 1
}|} in
      (match s.core.law_marks, s.subjects with
       | [a; b], [{ kind = Spec.Subject subject; _ }] ->
           equal "display title" "`F` agrees with `F`" s.core.title;
           equal "same declaration" a.declaration b.declaration;
           equal "body-local declaration" 3 a.declaration.start_pos.line;
           equal "separate mark positions" false (a.loc = b.loc);
           equal "subject resolution" a subject;
           equal "non-parameterized alias" 0 a.arity
       | _ -> Alcotest.fail "expected two marks and one subject");
      equal "expanded subject" (Scheme.Function ([Scheme.Num], Scheme.Num))
        (List.hd s.subjects).ty);
    test "marks retain constructor arity and expanded subjects" (fun () ->
      let s = spec (interface ^ "spec `Ordering` reflexive { ord = every(Ordering(?A)) }") in
      equal "arity" 1 (List.hd s.core.law_marks).arity;
      equal "anchor from every" (List.map fst s.core.type_var_names) s.anchored_types);
  ];
  "validation", [
    invalid "unknown title alias" "spec `Missing` law {}" "'Missing' must name a type alias in scope";
    invalid "builtin is not an alias" "spec `Num` law {}" "'Num' must name a type alias in scope";
    error "value name is not a title alias" "f = x -> x, spec `f` law {}"
      (function Diagnostic.Invalid_title_mark _ -> true | _ -> false);
    invalid "every needs a law" (interface ^ "spec ordinary { ord = every(Ordering(Num)) }")
      "'every' is available only in a law spec";
    invalid "mark needs a subject" (interface ^ "spec `Ordering` law { ord = some(Ordering(Num)) }")
      "'Ordering' has no 'every' subject";
    invalid "one subject per alias" (interface ^ "spec `Ordering` law { a = every(Ordering(Num)), b = every(Ordering(Num)) }")
      "'Ordering' has more than one 'every' subject";
    invalid "equal structure does not change marked constructor" (interface ^
      "Other(A): Ordering(A), spec `Ordering` law { o = every(Other(Num)) }")
      "'Other' is not marked in the law's title";
    invalid "function-free every" "Data: { x: Num }, spec `Data` law { x = every(Data) }"
      "'every' requires a function-carrying type";
    invalid "inline every" "F: (Num) -> Num, spec `F` law { x = every((Num) -> Num) }"
      "'every' requires a marked type alias, optionally with arguments";
    invalid "nested every" "F: (Num) -> Num, spec `F` law { x = [every(F)] }"
      "'every' must be the value of a named law-subject binding";
    error "every checks alias arity" (interface ^ "spec `Ordering` law { x = every(Ordering) }")
      (function Diagnostic.Type_arity { expected = 1; actual = 0; _ } -> true | _ -> false);
    error "anchored some remains statically rigid" (interface ^
      "spec rigid { o = some(Ordering(?A)), x = some(A), ensure x == 1 }")
      (function Diagnostic.Type_mismatch _ -> true | _ -> false);
    error "anchored every remains statically rigid" (interface ^
      "spec `Ordering` rigid { o = every(Ordering(?A)), ensure o.compare(1, 1) == 0 }")
      (function Diagnostic.Type_mismatch _ -> true | _ -> false);
    error "anchored rows cannot supply undeclared fields"
      "F(A): (A) -> A, spec `F` rigid { f = every(F({ ..?R })), r = some({ ..R }), ensure r.missing == 1 }"
      (function Diagnostic.Type_mismatch _ -> true | _ -> false);
  ];
  "execution boundary", [
    test "ordinary missing recipes are rejected by grounding" (fun () ->
      let src = "spec recipe { f = some((Num) -> Num) }" in
      let core = lower src in
      let checked = Check.file core in
      List.iter (fun run -> match run () with
        | () -> Alcotest.fail "runner accepted an ungrounded request"
        | exception Diagnostic.Error (Diagnostic.Ungrounded_recipe _) -> ())
        [ (fun () -> ignore (Run.file core checked.specs));
          (fun () -> ignore (Run.source (Lexing.from_string src))) ]);
    test "laws without subjects execute as vacuous" (fun () ->
      let result = Run.source (Lexing.from_string
        "F: (Num) -> Num, spec `F` law { f = every(F) }") in
      Alcotest.(check bool) "pass" true (result.run.outcome = Run.Pass);
      Alcotest.(check int) "vacuity warning" 1 (List.length result.warnings));
  ];
]
