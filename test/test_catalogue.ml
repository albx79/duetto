open Duetto
module C = Run.Catalogue

let test name f = Alcotest.test_case name `Quick f
let equal name expected actual = Alcotest.(check bool) name true (expected = actual)
let check source =
  let lexbuf = Lexing.from_string source in
  Lexing.set_filename lexbuf "laws.duetto";
  let core = fst (Lower.file (Parse.parse lexbuf)) in
  core, (Check.file core).specs
let run ?(seed = 0L) ?(depth = 1) source =
  try
    let core, checked = check source in
    C.file ~seed ~max_depth:depth core checked
  with Diagnostic.Error e -> Alcotest.fail (Diagnostic.string_of_error e)
let named title (result : C.result) =
  List.find (fun (spec : C.spec_result) -> spec.checked.core.title = title) result.specs
let law title result = Option.get (named title result).coverage
let count title result = List.length (named title result).executions
let entries result = Recipe.entries result.C.admission.catalogue
let incomplete (obligation : C.obligation) = match obligation.plans with
  | Recipe.Plans _ -> false | Recipe.Missing _ | Recipe.Incompatible _ -> true

let aliases = "F(A): (A) -> A, G(A): { run: (A) -> A }, "
let numeric = {|id: x -> x + 0,
spec seed { f = id, ensure f(0) == 0 },
|}
let two_types = {|id: x -> x + 0, text: x -> x ++ "",
spec seed { f = id, s = text, ensure f(0) == 0, ensure s("hi") == "hi" },
|}
let unary_law = "spec `F` identity { f = every(F(?A)), x = some(A), ensure f(x) == x }"
let pair_law = "spec `F` agrees with `G` { f = every(F(?A)), g = every(G(A)), x = some(A), ensure f(x) == g.run(x) }"
let auxiliary_law = "spec `F` auxiliary { f = every(F(?A)), g = some(G(A)), x = some(A), ensure f(x) == g.run(x) }"

let () = Alcotest.run "catalogue laws and outcomes" [
  "coverage", [
    test "every admitted subject and compatible auxiliary choice is exercised" (fun () ->
      let result = run (aliases ^ {|id: x -> x + 0, other: x -> x + 0,
spec seed {
  f = id, h = other, g = { run: f }, j = { run: h },
  ensure f(0) == 0, ensure h(0) == 0
}, |} ^ auxiliary_law) in
      equal "pass" C.Pass result.outcome;
      let coverage = law "`F` auxiliary" result in
      equal "two subject obligations" 2 (List.length coverage.obligations);
      equal "two auxiliary choices each" [2; 2]
        (List.map (fun (o : C.obligation) -> List.length o.executions) coverage.obligations);
      equal "four batches" 4 (count "`F` auxiliary" result);
      equal "100 cases per batch" [100; 100; 100; 100]
        (List.map (fun (e : Run.Rounds.execution) -> e.result.completed_cases)
          (named "`F` auxiliary" result).executions));
    test "multi-interface laws cover the full compatible Cartesian product" (fun () ->
      let result = run (aliases ^ {|id: x -> x + 0, other: x -> x + 0,
spec seed {
  f = id, h = other, g = { run: f }, j = { run: h },
  ensure f(0) == 0, ensure h(0) == 0
}, |} ^ pair_law) in
      equal "pass" C.Pass result.outcome;
      equal "four tuples" 4 (List.length (law "`F` agrees with `G`" result).obligations);
      equal "no unmatched subjects" [] (law "`F` agrees with `G`" result).unmatched);
    test "one successful tuple cannot hide unmatched subjects of another type" (fun () ->
      let source = aliases ^ two_types ^ "spec box { f = some(F(Num)), g = { run: f } }, " ^ pair_law in
      let result = run source in
      equal "inconclusive" C.Inconclusive result.outcome;
      let coverage = law "`F` agrees with `G`" result in
      equal "Num pair ran" 1 (count "`F` agrees with `G`" result);
      equal "String subject remains unmatched" 1 (List.length coverage.unmatched);
      equal "not vacuous" false coverage.vacuous);
    test "missing auxiliaries remain obligations even when other subjects pass" (fun () ->
      let result = run (aliases ^ two_types ^
        "spec box { f = some(F(Num)), g = { run: f } }, " ^ auxiliary_law) in
      equal "inconclusive" C.Inconclusive result.outcome;
      let coverage = law "`F` auxiliary" result in
      equal "both subjects retained" 2 (List.length coverage.obligations);
      equal "one unavailable auxiliary combination" 1 (List.length (List.filter incomplete coverage.obligations));
      equal "one executed subject" 1 (count "`F` auxiliary" result));
    test "auxiliaries before subjects use the same compatible substitutions" (fun () ->
      let result = run (aliases ^ two_types ^ "spec box { f = some(F(Num)), g = { run: f } }, " ^
        "spec `F` auxiliary { g = some(G(?A)), f = every(F(A)), x = some(A), ensure f(x) == g.run(x) }") in
      equal "inconclusive" C.Inconclusive result.outcome;
      equal "one executed subject" 1 (count "`F` auxiliary" result);
      equal "both obligations retained" 2 (List.length (law "`F` auxiliary" result).obligations));
    test "structural aliases share applicability, without merging distinct laws" (fun () ->
      let result = run (aliases ^ "Alias(A): (A) -> A, " ^ numeric ^ unary_law ^
        ", spec `Alias` identity { f = every(Alias(?A)), x = some(A), ensure f(x) == x }") in
      equal "pass" C.Pass result.outcome;
      equal "first alias law" 1 (count "`F` identity" result);
      equal "second alias law" 1 (count "`Alias` identity" result));
    test "narrower result labels are subjects and can falsify their laws" (fun () ->
      let result = run {|Ordering(A): { compare: (A, A) -> 'lt | 'eq },
compare: (a, b) -> { ignored = a + b, <<'lt },
spec seed { o = { compare: compare }, ensure o.compare(0, 0) == 'lt },
spec `Ordering` reflexive { o = every(Ordering(?A)), x = some(A), ensure o.compare(x, x) == 'eq }
|} in
      equal "fail" C.Fail result.outcome;
      equal "narrow entry checked" 1 (count "`Ordering` reflexive" result);
      equal "failed law did not revoke recipe" 1 (List.length (entries result)));
    test "nested interfaces do not become subjects through projection" (fun () ->
      let result = run (aliases ^ {|id: x -> x + 0,
spec seed { box = { name: "nested", run: id }, ensure box.run(0) == 0 }, |} ^ unary_law) in
      equal "pass with vacuity" C.Pass result.outcome;
      equal "no top-level F subject" true (law "`F` identity" result).vacuous;
      equal "only the named box is admitted" 1 (List.length (entries result)));
    test "additional origins do not multiply law executions" (fun () ->
      let result = run (aliases ^ numeric ^
        "spec copy { f = some(F(Num)), copied = f }, " ^ unary_law) in
      equal "one typed value" 1 (List.length (entries result));
      equal "one law batch" 1 (count "`F` identity" result);
      equal "many construction origins" true (List.length (List.hd (entries result)).origins > 2));
    test "substitution-created draws can block an otherwise applicable subject" (fun () ->
      let result = run {|Higher(A): (A) -> Num,
apply: f -> f(0),
spec seed { h = apply, ensure h(x -> x + 0) == 0 },
spec `Higher` usable { h = every(Higher(?A)), x = some(A), ensure h(x) == h(x) }|} in
      equal "inconclusive" C.Inconclusive result.outcome;
      let coverage = law "`Higher` usable" result in
      equal "subject retained" false coverage.vacuous;
      match (List.hd coverage.obligations).plans with
      | Recipe.Incompatible [Recipe.Unfilled _] -> ()
      | _ -> Alcotest.fail "expected a missing draw created by substitution");
    test "substitution-uninhabited generation is inconclusive, not vacuous" (fun () ->
      let result = run {|Box(A): { run: (Num) -> Num, empty: [A] }, id: x -> x + 0,
spec seed { b = { run: id, empty: [] }, ensure b.run(0) == 0 },
spec `Box` law { b = every(Box(?A)), x = some(A), ensure x == x }|} in
      equal "inconclusive" C.Inconclusive result.outcome;
      let coverage = law "`Box` law" result in
      equal "subject exists" false coverage.vacuous;
      match (List.hd coverage.obligations).plans with
      | Recipe.Incompatible [Recipe.Emptied _] -> ()
      | _ -> Alcotest.fail "expected an uninhabited substituted input");
  ];
  "vacuity and outcomes", [
    test "all subject sets empty is vacuous, with a warning" (fun () ->
      let result = run (aliases ^ pair_law) in
      equal "vacuity does not prevent pass" C.Pass result.outcome;
      equal "vacuous" true (law "`F` agrees with `G`" result).vacuous;
      equal "no executions" 0 (count "`F` agrees with `G`" result);
      (match result.warnings with
       | [Diagnostic.Vacuous_law { title; _ }] -> equal "law title" "`F` agrees with `G`" title
       | _ -> Alcotest.fail "expected a vacuity warning"));
    test "one nonempty subject set prevents vacuity" (fun () ->
      let result = run (aliases ^ numeric ^ pair_law) in
      equal "inconclusive" C.Inconclusive result.outcome;
      equal "not vacuous" false (law "`F` agrees with `G`" result).vacuous;
      equal "no vacuity warning" [] result.warnings);
    test "incompatible subject types remain inconclusive" (fun () ->
      let result = run (aliases ^ {|id: x -> x + 0, text: x -> x ++ "",
spec seed { f = id, g = { run: text }, ensure f(0) == 0, ensure g.run("a") == "a" }, |} ^ pair_law) in
      equal "inconclusive" C.Inconclusive result.outcome;
      equal "two unmatched subjects" 2 (List.length (law "`F` agrees with `G`" result).unmatched));
    test "no subjects is vacuous even when auxiliary recipes are also absent" (fun () ->
      let result = run (aliases ^ auxiliary_law) in
      equal "pass" C.Pass result.outcome;
      equal "vacuous" true (law "`F` auxiliary" result).vacuous);
    test "a subject with missing auxiliaries makes the run inconclusive" (fun () ->
      let result = run (aliases ^ numeric ^ auxiliary_law) in
      equal "inconclusive" C.Inconclusive result.outcome;
      equal "one blocked obligation" 1 (List.length (law "`F` auxiliary" result).obligations));
    test "successful consumers retain links to unchecked recipe laws" (fun () ->
      let result = run (aliases ^ numeric ^ auxiliary_law ^
        ", spec consume { f = some(F(Num)), ensure f(2) == 2 }") in
      let consumer = named "consume" result in
      equal "consumer itself passed" C.Pass consumer.outcome;
      equal "run incomplete" C.Inconclusive result.outcome;
      equal "one assumption" 1 (List.length consumer.assumptions);
      equal "law index" (named "`F` auxiliary" result).checked.index (List.hd consumer.assumptions).law);
    test "an actual failure takes precedence over incomplete law coverage" (fun () ->
      let result = run (aliases ^ numeric ^ pair_law ^ ", spec broken { ensure 'false }") in
      equal "failure precedence" C.Fail result.outcome;
      equal "law gap remains recorded" C.Inconclusive (named "`F` agrees with `G`" result).outcome);
    test "failed producers contribute nothing and leave laws vacuous" (fun () ->
      let result = run (aliases ^ {|id: x -> x + 0,
spec bad { f = id, ensure f(0) == 0, ensure 'false }, |} ^ unary_law) in
      equal "fail" C.Fail result.outcome;
      equal "empty catalogue" 0 (List.length (entries result));
      equal "law checked nothing" true (law "`F` identity" result).vacuous);
    test "fixture-only production leaves a consumer inconclusive" (fun () ->
      let result = run "spec fixture { f = x -> x + 1 }, spec consume { f = some((Num) -> Num) }" in
      equal "inconclusive" C.Inconclusive result.outcome;
      equal "not run" 0 (count "consume" result));
    test "source-uninhabited generation is still an execution failure" (fun () ->
      let result = run (aliases ^ numeric ^
        "spec `F` law { f = every(F(Num)), x = some(Never) }") in
      equal "failed generation" C.Fail result.outcome;
      match (List.hd (named "`F` law" result).executions).result.outcome with
      | Run.Failed { problem = Run.Generation_error _; _ } -> ()
      | _ -> Alcotest.fail "expected a generation error");
    test "empty programs and recipe-free behavior retain pass/fail semantics" (fun () ->
      equal "empty passes" C.Pass (run "").outcome;
      equal "100 passing cases" C.Pass (run "spec ok { x = some(Num), ensure x == x }").outcome;
      let result = run "spec bad { x = some(Num), ensure x == 0 }" in
      equal "failure" C.Fail result.outcome;
      equal "unchanged early stop" 3 (List.hd (named "bad" result).executions).result.attempted_cases);
  ];
  "preparation and final pass", [
    test "missing ordinary producers and cycles are preparation errors" (fun () ->
      List.iter (fun (source, producer_count) ->
        let core, checked = check source in
        match C.file ~max_depth:1 core checked with
        | _ -> Alcotest.fail "expected a grounding error"
        | exception Diagnostic.Error (Diagnostic.Ungrounded_recipe { producers; _ }) ->
            equal "potential producer count" producer_count (List.length producers)) [
        "spec missing { f = some((Num) -> Num) }", 0;
        "spec cycle { f = some((Num) -> Num), copied = f }", 1;
      ]);
    test "grounding rejection precedes file initialization" (fun () ->
      let core, checked = check "loop = () -> 1 + loop(), bad = loop(), spec missing { f = some((Num) -> Num) }" in
      match C.file ~max_depth:0 core checked with
      | _ -> Alcotest.fail "expected a preparation error"
      | exception Diagnostic.Error (Diagnostic.Ungrounded_recipe _) -> ());
    test "conservative grounding uncertainty becomes runtime inconclusive" (fun () ->
      let result = run {|id: x -> x, lift: f -> xs -> map(xs, f),
spec seed { f = id, ensure f(1) == 1 },
spec grow { f = some((?A) -> A), g = lift(f), xs = some([A]), ensure g(xs) == xs },
spec impossible { f = some(([String]) -> [String]) }|} in
      equal "inconclusive" C.Inconclusive result.outcome;
      equal "unexecuted consumer" 0 (count "impossible" result));
    test "depth boundaries create no obligations for deferred values" (fun () ->
      let result = run ~depth:0 (aliases ^ numeric ^
        "spec grow { f = some(F(Num)), box = { run: f } }, " ^ unary_law) in
      equal "pass at limit" C.Pass result.outcome;
      equal "one admitted entry" 1 (List.length (entries result));
      equal "one subject obligation" 1 (List.length (law "`F` identity" result).obligations);
      equal "deferred values retained" true (result.admission.deferred <> []));
    test "final pass executes outstanding laws without admitting their bindings" (fun () ->
      let core, checked = check (aliases ^ {|make: n -> x -> x + n,
spec seed { f = make(0), ensure f(0) == 0 },
spec `F` law { f = every(F(Num)), new_value = make(2), ensure new_value(0) == 2 }|}) in
      let admission = Run.Rounds.file ~max_depth:1 core checked in
      let initial = List.hd admission.rounds in
      let snapshot = (List.nth admission.rounds 1).snapshot in
      let program = Eval.prepare core in
      let instance = Eval.file program in
      let namespaces = Run.Generator.create_namespaces () in
      let final = C.final_pass ~seed:0L ~catalogue:snapshot ~previous:initial.executions
          ~namespaces program instance.env checked in
      equal "one outstanding subject checked" 1 (List.length final);
      equal "final pass has no admissions" 1 (List.length (Recipe.entries snapshot));
      equal "the produced value would have been admissible" 2 (List.length (Recipe.entries admission.catalogue));
      let again = C.final_pass ~seed:0L ~catalogue:snapshot ~previous:(initial.executions @ final)
          ~namespaces program instance.env checked in
      equal "no duplicate work" [] again);
    test "failed final obligations are not retried" (fun () ->
      let core, checked = check (aliases ^ numeric ^ "spec `F` broken { f = every(F(Num)), ensure 'false }") in
      let admission = Run.Rounds.file ~max_depth:0 core checked in
      let program = Eval.prepare core in
      let instance = Eval.file program in
      let namespaces = Run.Generator.create_namespaces () in
      let first = C.final_pass ~seed:0L ~catalogue:admission.catalogue ~previous:[]
          ~namespaces program instance.env checked in
      equal "one law" 1 (List.length first);
      (match (List.hd first).result.outcome with Run.Failed _ -> () | _ -> Alcotest.fail "expected failure");
      equal "failure is completed work" [] (C.final_pass ~seed:0L ~catalogue:admission.catalogue ~previous:first
        ~namespaces program instance.env checked));
    test "the source API retains compile-time and vacuity warnings" (fun () ->
      let result = C.source ~max_depth:0 (Lexing.from_string
        "F: (Num) -> Num, spec `F` empty { f = every(F) }, spec union { x = some('a | 'a) }") in
      equal "pass" C.Pass result.run.outcome;
      equal "both warning kinds" 2 (List.length result.warnings));
    test "full replay preserves coverage, execution counts and outcomes" (fun () ->
      let source = aliases ^ numeric ^ unary_law in
      let a = run ~seed:42L source and b = run ~seed:42L source in
      equal "same outcome" a.outcome b.outcome;
      equal "same catalogue size" (List.length (entries a)) (List.length (entries b));
      List.iter2 (fun (a : C.spec_result) (b : C.spec_result) ->
        equal "same counts" (List.length a.executions) (List.length b.executions);
        List.iter2 (fun (a : Run.Rounds.execution) (b : Run.Rounds.execution) ->
          equal "same completed work" a.result.completed_cases b.result.completed_cases;
          equal "same instantiation" 0 (Recipe.compare_instantiation a.plan.instantiation b.plan.instantiation))
          a.executions b.executions) a.specs b.specs);
  ];
]
