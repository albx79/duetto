open Duetto

let test name f = Alcotest.test_case name `Quick f
let equal name expected actual = Alcotest.(check bool) name true (expected = actual)
let check source =
  try
    let lexbuf = Lexing.from_string source in
    Lexing.set_filename lexbuf "rounds.duetto";
    let core = fst (Lower.file (Parse.parse lexbuf)) in
    core, (Check.file core).specs
  with Diagnostic.Error e -> Alcotest.fail (Diagnostic.string_of_error e)
let run ?seed ?(depth = 2) source =
  let core, specs = check source in
  Run.Rounds.file ?seed ~max_depth:depth core specs
let grounding source = Recipe.Grounding.analyze (snd (check source))
let executions (run : Run.Rounds.result) =
  List.concat_map (fun (r : Run.Rounds.round) -> r.executions) run.rounds
let named title run = List.filter (fun (e : Run.Rounds.execution) -> e.checked.core.title = title) (executions run)
let titles (round : Run.Rounds.round) =
  List.map (fun (e : Run.Rounds.execution) -> e.checked.core.title) round.executions
let passed (e : Run.Rounds.execution) = match e.result.outcome with
  | Run.Passed -> ()
  | Run.Failed _ -> Alcotest.failf "spec %s failed" e.checked.core.title
let id (entry : Recipe.entry) = (entry.id :> int)
let num n = Eval.Num (Num.of_ints n 1)
let fn = Scheme.Function ([Scheme.Num], Scheme.Num)
let entry catalogue n = List.nth (Recipe.entries catalogue) n
let binding (spec : Spec.checked) name =
  fst (List.find (fun ((v : Core.var), _) -> v.name = name) spec.bindings)
let with_small_stack f =
  let saved = Gc.get () in
  Fun.protect ~finally:(fun () -> Gc.set saved)
    (fun () -> Gc.set { saved with stack_limit = 32768 }; f ())

let growing = {|identity: x -> x,
lift: f -> xs -> map(xs, f),
spec seed { f = identity, ensure f(1) == 1 },
spec grow {
  f = some((?A) -> A), xs = some([A]), g = lift(f), ensure g(xs) == xs
}
|}

(* Evaluate explicit successful cases to isolate admission/depth relaxation
   from when the scheduler happens to discover those same constructions. *)
let depth_fixture () =
  let core, specs = check {|make: n -> x -> x + n,
spec root {
  a = make(0), b = make(1), c = make(2), d = make(3),
  ensure a(0) == 0, ensure b(0) == 1, ensure c(0) == 2, ensure d(0) == 3
},
spec dependent {
  f = some((Num) -> Num), g = some((Num) -> Num), n = some(Num),
  out = make(n), ensure out(0) == n
}|} in
  let program = Eval.prepare core in
  let instance = Eval.file program in
  let evaluate (spec : Spec.checked) supplied =
    let bindings = List.filter_map (function
      | Core.Let (var, value) -> Some { Core.var; value; is_field = false }
      | _ -> None) spec.core.entries in
    let env = Eval.Env.allocate instance.env (List.map fst spec.bindings) in
    Eval.install_lambdas program env bindings;
    List.iter (function
      | Core.Let (var, value) -> Eval.initialize_binding program env { Core.var; value; is_field = false }
      | Core.Some_value (var, _, _) -> Eval.Env.initialize env var (List.assoc var.name supplied)
      | Core.Ensure (expr, _) -> equal "ensure" true (Eval.equal (Eval.expr program env expr) (Eval.Label "true"))
      | Core.Every_value _ -> Alcotest.fail "unexpected subject") spec.core.entries;
    fun name -> Eval.Env.find env (binding spec name) in
  let batch snapshot (spec : Spec.checked) instantiation inputs supplied names =
    let value = evaluate spec supplied in
    let batch = Recipe.begin_batch ~snapshot ~spec ~instantiation ~case_count:1 in
    let batch, excluded = Recipe.pass_case batch ~inputs
        ~values:(List.map (fun name -> binding spec name, fn, value name) names) in
    equal "eligible" [] excluded;
    match Recipe.finish batch with Ok b -> b | _ -> Alcotest.fail "unfinished" in
  let root = List.hd specs and dependent = List.nth specs 1 in
  let root names = batch Recipe.empty root Recipe.no_inputs [] [] names in
  let depend snapshot f g n =
    let instantiation = { Recipe.no_inputs with draws = [
      { Recipe.binding = binding dependent "f"; recipe = f.Recipe.id };
      { Recipe.binding = binding dependent "g"; recipe = g.Recipe.id }] } in
    batch snapshot dependent instantiation
      [{ Recipe.binding = binding dependent "n"; ty = Scheme.Num; value = num n }]
      ["f", f.value; "g", g.value; "n", num n] ["out"] in
  root, depend

let () = Alcotest.run "recipe rounds" [
  "grounding", [
    test "missing producer is distinct from an ungrounded self-cycle" (fun () ->
      let missing = grounding "spec needs { f = some((Num) -> Num) }" in
      equal "no possible specs" [] missing.possible;
      equal "one missing request" 1 (List.length missing.blocked);
      equal "no producer" [] (List.hd missing.blocked).need.producers;
      equal "no cycle" [] missing.cycles;
      let cycle = grounding "spec needs { f = some((Num) -> Num), copied = f }" in
      equal "self-cycle" [[0]] cycle.cycles;
      equal "one construction" 1 (List.length (List.hd cycle.blocked).need.producers));
    test "mutual cycle needs a base, even with an unrelated seed" (fun () ->
      let g = grounding {|text: s -> s ++ "!",
spec unrelated { f = text, ensure f("a") == "a!" },
spec first { a = some({ a: (Num) -> Num }), b = { b: a.a } },
spec second { b = some({ b: (Num) -> Num }), a = { a: b.b } }|} in
      equal "only the unrelated seed" [0] g.possible;
      equal "mutual cycle" [[1; 2]] g.cycles);
    test "a base grounds a cycle without assuming the base passes" (fun () ->
      let g = grounding {|id: x -> x,
spec base { f = id, ensure f(0) == 0, ensure 'false },
spec loop { f = some((Num) -> Num), copied = f }|} in
      equal "potentially reachable" [0; 1] g.possible;
      equal "no gaps" [] g.blocked;
      equal "no ungrounded cycle" [] g.cycles);
    test "polymorphic construction is finite and conservatively loses correlations" (fun () ->
      let source = growing ^ ", spec string_user { f = some(([String]) -> [String]) }" in
      let g = grounding source in
      equal "all potentially reachable" [0; 1; 2] g.possible;
      let result = run ~depth:1 source in
      equal "not actually instantiated" 0 (List.length (named "string_user" result)));
    test "unanchored generics cannot seed a concrete recipe" (fun () ->
      let g = grounding {|id: x -> x,
spec generic { x = some(?A), f = id, ensure f(x) == x },
spec needs { f = some((Num) -> Num) }|} in
      equal "generic spec only" [0] g.possible;
      equal "no concrete producer" [] (List.hd g.blocked).need.producers);
    test "label variance and record fields rule out impossible edges" (fun () ->
      let g = grounding {|tag: n -> 'yes,
spec base { f = tag, box = { run: f }, ensure f(0) == 'yes },
spec wider { f = some((Num) -> 'yes | 'no) },
spec wrong { f = some((Num) -> 'no) },
spec extra { f = some({ run: (Num) -> 'yes, extra: Num }) }|} in
      equal "only compatible consumers" [0; 1] g.possible;
      equal "two missing requirements" 2 (List.length g.blocked));
    test "law gaps remain facts without choosing exemptions" (fun () ->
      let g = grounding "Fn: (Num) -> Num, spec `Fn` law { f = every(Fn) }" in
      equal "missing subject retained" 1 (List.length g.blocked);
      match (List.hd g.blocked).need.request.kind with
      | Spec.Subject _ -> () | _ -> Alcotest.fail "subject metadata lost");
    test "open rows respect whole-spec lacks constraints" (fun () ->
      let g = grounding {|Fn: (Num) -> Num, id: x -> x,
spec seed { f = id, box = { run: f, name: "n" }, ensure f(0) == 0 },
spec compatible { r = some({ run: Fn, ..?R }), other = some({ tag: Num, ..R }) },
spec forbidden { r = some({ run: Fn, ..?R }), other = some({ name: Num, ..R }) }|} in
      equal "only the row with compatible lacks" [0; 1] g.possible;
      equal "one missing request" 1 (List.length g.blocked));
  ];
  "admission depths", [
    test "minimum depths, dependency maxima and deferred admission" (fun () ->
      let root, depend = depth_fixture () in
      let initial, _, _ = Recipe.admit ~max_depth:2 Recipe.empty [root ["a"]] in
      let a = entry initial 0 in
      equal "base depth" 0 a.depth;
      let second, _, _ = Recipe.admit ~max_depth:2 initial [depend initial a a 1] in
      let b = entry second 1 in
      equal "one draw layer" 1 b.depth;
      let third, _, _ = Recipe.admit ~max_depth:2 second [depend second b a 2] in
      let c = entry third 2 in
      equal "deepest dependency" 2 c.depth;
      let blocked, changes, pending = Recipe.admit ~max_depth:2 third [depend third c a 3] in
      equal "at boundary: no admission" [] changes.added;
      equal "candidate retained" 1 (List.length pending);
      let final, changes, pending = Recipe.admit ~max_depth:2 blocked (pending @ [root ["b"]]) in
      equal "deferred now admitted" [3] (List.map (fun (id : Recipe.id) -> (id :> int)) changes.added);
      equal "transitive depth decreases" [1; 2] (List.map (fun (id : Recipe.id) -> (id :> int)) changes.depths_lowered);
      equal "minimum depths" [0; 0; 1; 2] (List.map (fun (e : Recipe.entry) -> e.depth) (Recipe.entries final));
      equal "nothing deferred" 0 (List.length pending);
      equal "old snapshot unchanged" [0; 1; 2]
        (List.map (fun (e : Recipe.entry) -> e.depth) (Recipe.entries blocked));
      equal "both b origins" 2 (List.length (entry final 1).origins));
    test "rebinding preserves actual self-dependencies without raising depth" (fun () ->
      let root, depend = depth_fixture () in
      let snapshot, _ = Recipe.commit Recipe.empty [root ["a"]] in
      let a = entry snapshot 0 in
      let final, changes, pending = Recipe.admit ~max_depth:0 snapshot [depend snapshot a a 0] in
      let a = entry final 0 in
      equal "same entry" [0] (List.map id (Recipe.entries final));
      equal "minimum remains zero" 0 a.depth;
      equal "deeper origin retained" [0; 1] (List.map (Recipe.origin_depth final) a.origins);
      equal "origin added" [a.id] changes.origins_added;
      equal "no depth change" [] changes.depths_lowered;
      equal "no admission blocked" 0 (List.length pending));
    test "reconsideration and recommit are idempotent" (fun () ->
      let root, depend = depth_fixture () in
      let base = root ["a"] in
      let snapshot, _ = Recipe.commit Recipe.empty [base] in
      let a = entry snapshot 0 in
      let candidate = depend snapshot a a 1 in
      let final, _, _ = Recipe.admit ~max_depth:1 snapshot [candidate] in
      let again, changes, _ = Recipe.admit ~max_depth:1 final [base; candidate] in
      equal "IDs unchanged" [0; 1] (List.map id (Recipe.entries again));
      equal "no changes" ([], [], []) (changes.added, changes.origins_added, changes.depths_lowered));
    test "a later admission in the same commit also keeps a deferred deeper origin" (fun () ->
      let root, depend = depth_fixture () in
      let snapshot, _ = Recipe.commit Recipe.empty [root ["a"]] in
      let a = entry snapshot 0 in
      let final, _, pending = Recipe.admit ~max_depth:0 snapshot
          [depend snapshot a a 1; root ["b"]] in
      equal "deeper origin absorbed" 0 (List.length pending);
      equal "both origins retained" [0; 1]
        (List.map (Recipe.origin_depth final) (entry final 1).origins));
  ];
  "rounds", [
    test "snapshots expose new values of an existing type only next round" (fun () ->
      let result = run ~depth:2 {|make: n -> x -> x + n,
spec consume { f = some((Num) -> Num), ensure f(0) == f(0) },
spec grow { f = some((Num) -> Num), g = make(f(0) + 1), ensure g(0) == f(0) + 1 },
spec seed { f = make(0), ensure f(1) == 1 }|} in
      equal "source order cannot expose same-round entries"
        [["seed"]; ["consume"; "grow"]; ["consume"; "grow"]; ["consume"; "grow"]]
        (List.map titles result.rounds);
      equal "one execution per value" 3 (List.length (named "consume" result));
      equal "bounded admissions" [0; 1; 2]
        (List.map (fun (e : Recipe.entry) -> e.depth) (Recipe.entries result.catalogue));
      List.iter (fun (r : Run.Rounds.round) ->
        List.iter (fun (e : Run.Rounds.execution) ->
          passed e;
          List.iter (fun (d : Recipe.draw) -> equal "draw belongs to snapshot" true
            (Option.is_some (Recipe.find r.snapshot d.recipe))) e.plan.instantiation.draws) r.executions)
        result.rounds);
    test "recursive polymorphic construction stops admission, not execution" (fun () ->
      List.iter (fun depth ->
        let result = run ~depth growing in
        equal "one recipe at each depth" (List.init (depth + 1) Fun.id)
          (List.map (fun (e : Recipe.entry) -> e.depth) (Recipe.entries result.catalogue));
        equal "boundary consumer still executes" (depth + 1) (List.length (named "grow" result));
        equal "one recipe-free and 100 generated cases"
          (1 :: List.init (depth + 1) (fun _ -> 100))
          (List.map (fun (e : Run.Rounds.execution) -> e.result.completed_cases) (executions result));
        List.iter passed (executions result)) [0; 1; 3]);
    test "all combinations run once, holding draws fixed through 100 cases" (fun () ->
      let result = run ~depth:0 {|make: n -> x -> x + n,
spec seed { a = make(0), b = make(1), ensure a(1) == 1, ensure b(1) == 2 },
spec pairs { f = some((Num) -> Num), g = some((Num) -> Num), n = some(Num), ensure f(n) == f(n) }|} in
      let pairs = named "pairs" result in
      equal "Cartesian product" 4 (List.length pairs);
      equal "100 for each" [100; 100; 100; 100]
        (List.map (fun (e : Run.Rounds.execution) -> e.result.completed_cases) pairs);
      equal "lexicographic draws" [[0; 0]; [0; 1]; [1; 0]; [1; 1]]
        (List.map (fun (e : Run.Rounds.execution) ->
          List.map (fun (d : Recipe.draw) -> (d.recipe :> int)) e.plan.instantiation.draws) pairs));
    test "failure discards the entire instantiation and other batches survive" (fun () ->
      let result = run {|make: n -> x -> x + n,
spec bad { n = some(Num), f = make(n), ensure n == 0 },
spec good { f = make(1000), ensure f(0) == 1000 },
spec consume { f = some((Num) -> Num), ensure f(0) == 1000 }|} in
      let bad = (List.hd (named "bad" result)).result in
      equal "earlier passing cases were staged" 2 bad.completed_cases;
      equal "failure stops batch" true (bad.attempted_cases < 100);
      (match bad.outcome with Run.Failed _ -> () | _ -> Alcotest.fail "expected failure");
      equal "only independent batch admitted" 1 (List.length (Recipe.entries result.catalogue));
      List.iter passed (named "consume" result);
      List.iter (fun (e : Recipe.entry) ->
        equal "no failed origins" false (List.exists (fun (o : Recipe.origin) ->
          o.producer.title = "bad") e.origins)) (Recipe.entries result.catalogue));
    test "failed instantiations do not rerun and do not revoke inputs" (fun () ->
      let result = run {|make: n -> x -> x + n,
spec seed { a = make(0), b = make(1), ensure a(0) == 0, ensure b(0) == 1 },
spec check { f = some((Num) -> Num), ensure f(0) == 0 }|} in
      equal "exactly two instantiations" 2 (List.length (named "check" result));
      equal "one failure" 1 (List.length (List.filter (fun (e : Run.Rounds.execution) ->
        match e.result.outcome with Run.Failed _ -> true | _ -> false) (named "check" result)));
      equal "inputs retained" 2 (List.length (Recipe.entries result.catalogue)));
    test "laws run first without gating consumer execution or admission" (fun () ->
      let result = run {|Fn: (Num) -> Num, make: n -> x -> x + n,
spec seed { f = make(0), ensure f(0) == 0 },
spec consumer { f = some(Fn), g = make(1), ensure g(0) == 1 },
spec `Fn` impossible { f = every(Fn), ensure f(0) == 999 }|} in
      Alcotest.(check (list string)) "law first" ["`Fn` impossible"; "consumer"] (titles (List.nth result.rounds 1));
      equal "consumer adds recipe despite failing law" 2 (List.length (Recipe.entries result.catalogue));
      equal "each admitted subject exercised" 2 (List.length (named "`Fn` impossible" result)));
    test "substitution-created draws execute whole values" (fun () ->
      let result = run {|apply: f -> f(0), id: x -> x,
spec seed { h = apply, f = id, ensure f(0) == 0, ensure h(f) == 0 },
spec use { h = some((?A) -> Num), x = some(A), ensure h(x) == h(x) }|} in
      let cases = named "use" result in
      equal "both h and f are inputs" [1; 100]
        (List.map (fun (e : Run.Rounds.execution) -> e.plan.case_count) cases);
      List.iter passed cases);
    test "fixtures are excluded even when the grounding graph has a producer" (fun () ->
      let result = run {|spec seed { f = x -> x + 1 }, spec use { f = some((Num) -> Num) }|} in
      equal "potential producer" [0; 1] result.grounding.possible;
      equal "no production recipe" 0 (List.length (Recipe.entries result.catalogue));
      equal "consumer not run" 0 (List.length (named "use" result)));
    test "runtime and generation errors discard staged batches" (fun () ->
      let result = with_small_stack (fun () -> run {|make: n -> x -> x + n,
spec runtime { f = make(0), ensure f(0) == 0, loop = () -> 1 + loop(), broken = loop() },
spec generate { f = make(1), ensure f(0) == 1, n = some(Never) }|}) in
      equal "nothing admitted" 0 (List.length (Recipe.entries result.catalogue));
      equal "both failed" 2 (List.length (List.filter (fun (e : Run.Rounds.execution) ->
        match e.result.outcome with Run.Failed _ -> true | _ -> false) (executions result))));
    test "recipe-free case streams and results match the existing runner" (fun () ->
      let core, checked = check {|spec first { n = some(Num), ensure n == 0 },
spec second { n = some(Num), s = some(String), ensure n == 1 }|} in
      List.iter (fun seed ->
        let complete = Run.file ~seed core checked in
        let result = Run.Rounds.file ~seed ~max_depth:0 core checked in
        let batches = List.concat_map (fun (s : Run.spec_result) ->
          List.map (fun (e : Run.Rounds.execution) -> e.result) s.executions) complete.specs in
        equal "same batches" batches (List.map (fun (e : Run.Rounds.execution) -> e.result) (executions result))) [0L; 42L; -1L]);
    test "opaque inputs and open rows retain their existing case-local generation" (fun () ->
      let result = run {|id: x -> x,
spec seed { f = id, ensure f(0) == 0 },
spec use {
  f = some((Num) -> Num), x = some(?A), y = some(A),
  r = some({ n: Num, ..?R }), s = some({ tag: String, ..R }),
  ensure x == x, ensure y == y, ensure r.n == f(r.n)
}|} in
      List.iter passed (executions result);
      equal "opaque generator keeps the 100 quota" 100 (List.hd (named "use" result)).result.completed_cases;
      equal "only production function admitted" 1 (List.length (Recipe.entries result.catalogue)));
    test "empty files, missing inputs and invalid depth" (fun () ->
      let result = run "" in
      equal "no work" [] (executions result);
      let result = run "spec absent { f = some((Num) -> Num) }" in
      equal "absence does not fabricate a pass" [] (executions result);
      match run ~depth:(-1) "" with
      | _ -> Alcotest.fail "negative depth accepted"
      | exception Invalid_argument _ -> ());
  ];
  "replay", [
    test "new combinations do not shift an existing instantiation stream" (fun () ->
      let root, _ = depth_fixture () in
      let before, _ = Recipe.commit Recipe.empty [root ["a"; "b"]] in
      let after, _ = Recipe.commit before [root ["c"]] in
      let _, checked = check "spec pairs { f = some((Num) -> Num), g = some((Num) -> Num), n = some(Num) }" in
      let spec = List.hd checked in
      let plans catalogue = match Recipe.plan catalogue spec with
        | Recipe.Plans ps -> ps | _ -> Alcotest.fail "expected plans" in
      let first = (List.nth (plans before) 2).instantiation in
      let later = (List.nth (plans after) 3).instantiation in
      equal "same inputs, different enumeration rank" 0 (Recipe.compare_instantiation first later);
      let stream i = List.init 5 (fun n -> Run.Random.instantiation_case_seed
        ~seed:42L ~spec_index:spec.index ~case_number:(n + 1) i) in
      equal "unchanged stream" (stream first) (stream later));
    test "canonical keys ignore ordering, rounds and queue ranks" (fun () ->
      let result = run {|make: n -> x -> x + n,
spec seed { a = make(0), b = make(1), ensure a(0) == 0, ensure b(0) == 1 },
spec use { f = some((?A) -> A), g = some((A) -> A), x = some(A) }|} in
      let spec = (List.hd (named "use" result)).checked in
      let plans catalogue = match Recipe.plan catalogue spec with
        | Recipe.Plans ps -> ps | _ -> Alcotest.fail "missing plans" in
      let ps = plans result.catalogue in
      let key = (List.nth ps 2).instantiation in
      let reverse = { Recipe.types = List.rev key.types; rows = List.rev key.rows; draws = List.rev key.draws } in
      equal "same identity" 0 (Recipe.compare_instantiation key reverse);
      let stream i = Run.Random.instantiation_case_seed ~seed:42L ~spec_index:spec.index ~case_number:7 i in
      equal "same stream" (stream key) (stream reverse);
      equal "distinct inputs choose distinct stream" false (stream key = stream (List.hd ps).instantiation);
      equal "empty key preserves old seed"
        (Run.Random.case_seed ~seed:42L ~spec_index:2 ~case_number:7)
        (Run.Random.instantiation_case_seed ~seed:42L ~spec_index:2 ~case_number:7 Recipe.no_inputs));
    test "full replay reconstructs values, origins and generated inputs" (fun () ->
      let source = {|make: n -> x -> x + n,
spec seed { n = some(Num), f = make(n), ensure f(0) == n },
spec use { f = some((Num) -> Num), n = some(Num), g = make(n + f(0)), ensure g(0) == n + f(0) }|} in
      let a = run ~depth:1 ~seed:42L source and b = run ~depth:1 ~seed:42L source in
      equal "same round sizes" (List.map titles a.rounds) (List.map titles b.rounds);
      let a = Recipe.entries a.catalogue and b = Recipe.entries b.catalogue in
      equal "same entry count" (List.length a) (List.length b);
      List.iter2 (fun (a : Recipe.entry) (b : Recipe.entry) ->
        equal "same identity and depth" (a.id, a.ty, a.depth) (b.id, b.ty, b.depth);
        equal "same value" true (Eval.equal a.value b.value);
        equal "same origin count" (List.length a.origins) (List.length b.origins);
        List.iter2 (fun (a : Recipe.origin) (b : Recipe.origin) ->
          equal "same origin" (a.producer, a.binding, a.case_number) (b.producer, b.binding, b.case_number);
          equal "same instantiation" 0 (Recipe.compare_instantiation a.instantiation b.instantiation);
          equal "same generated inputs" (List.length a.generated_inputs) (List.length b.generated_inputs);
          List.iter2 (fun (a : Recipe.input) (b : Recipe.input) ->
            equal "same generated value" true (Eval.equal a.value b.value)) a.generated_inputs b.generated_inputs)
          a.origins b.origins) a b);
  ];
]
