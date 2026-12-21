open Duetto

let test name f = Alcotest.test_case name `Quick f
let equal name expected actual = Alcotest.(check bool) name true (expected = actual)
let contains text fragment =
  let rec search i = i + String.length fragment <= String.length text &&
    (String.sub text i (String.length fragment) = fragment || search (i + 1)) in
  search 0
let includes fragment text = Alcotest.(check bool) fragment true (contains text fragment)
let excludes fragment text = Alcotest.(check bool) fragment false (contains text fragment)
let index text fragment =
  let rec search i =
    if i + String.length fragment > String.length text then Alcotest.fail ("missing " ^ fragment)
    else if String.sub text i (String.length fragment) = fragment then i else search (i + 1) in
  search 0
let replace text before after =
  let at = index text before in
  String.sub text 0 at ^ after ^ String.sub text (at + String.length before)
    (String.length text - at - String.length before)
let read path =
  let channel = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr channel)
    (fun () -> really_input_string channel (in_channel_length channel))
let run ?seed ?max_depth source =
  let lexbuf = Lexing.from_string source in
  Lexing.set_filename lexbuf "reports.duetto";
  try Run.source ?seed ?max_depth lexbuf with
  | Diagnostic.Error error -> Alcotest.fail (Diagnostic.string_of_error error)
let report ?seed ?max_depth source = Run.Report.to_string (run ?seed ?max_depth source).run
let aliases = "F(A): (A) -> A, G(A): { run: (A) -> A }, "
let seed = "id: x -> x + 0, spec seed { f = id, ensure f(0) == 0 }, "
let law = "spec `F` identity { f = every(F(?A)), x = some(A), ensure f(x) == x }"
let pair = "spec `F` agrees with `G` { f = every(F(?A)), g = every(G(A)), x = some(A), ensure f(x) == g.run(x) }"

let acceptance path = test "ordering fails, links its origin and consumer, then passes when fixed" (fun () ->
  let source = read path in
  let result = run source in
  equal "overall failure" Run.Fail result.run.outcome;
  equal "two distinct typed implementations" 2 (List.length (Recipe.entries result.run.admission.catalogue));
  let text = Run.Report.to_string result.run in
  List.iter (fun f -> includes f text)
    [ "FAIL spec \"`Ordering` is reflexive\""; "PASS spec \"nearby construction\"";
      "draws: ordering = recipe #1"; "assignments: A := 'high | 'low";
      "from spec \"nearby construction\""; "binding ordering"; "case 1";
      "used by spec \"equal tiers compare equal\""; "shares this value with the failed law";
      "Replay with the same source: --seed 0 --max-depth 3"; "Outcome: FAIL" ];
  equal "law precedes failing consumer" true
    (index text "FAIL spec \"`Ordering`" < index text "FAIL spec \"equal tiers");
  let fixed = replace source "'high -> 'gt }, # BUG" "'high -> 'eq }, # BUG" in
  List.iter (fun seed ->
    let result = run ~seed fixed in
    equal "fixed implementation passes" Run.Pass result.run.outcome;
    includes "Outcome: PASS" (Run.Report.to_string result.run)) [0L; 42L; -1L];
  Alcotest.(check string) "full replay" text (report ~seed:0L ~max_depth:3 source))

let tests = [
  "provenance", [
    test "dependency edges connect producers through wrappers to failing consumers" (fun () ->
      let text = report (aliases ^ {|inc: x -> x + 1,
spec seed { f = inc, ensure f(0) == 1 },
spec wrap { f = some(F(Num)), box = { run: f } },
spec consume { box = some(G(Num)), ensure box.run(0) == 0 },
spec `G` identity { box = every(G(?A)), x = some(A), ensure box.run(x) == x }|}) in
      List.iter (fun f -> includes f text)
        [ "from spec \"seed\""; "from spec \"wrap\""; "draws: f = recipe #0";
          "draws: box = recipe #1"; "failed law: spec \"`G` identity\"";
          "used by spec \"consume\""; "shares this value with the failed law" ]);
    test "generated construction inputs and producer cases are retained" (fun () ->
      let text = report {|F: (Num) -> Num, make: n -> x -> x + n,
spec seed { n = some(Num), f = make(n), ensure f(0) == n },
spec consume { f = some(F), ensure f(0) == 0 }|} in
      List.iter (fun f -> includes f text)
        [ "construction inputs for case"; "n = "; "some at reports.duetto:2:17";
          "failed with some recipe combinations and passed with others"; "Outcome: FAIL" ];
      excludes "<function>" text);
    test "self-rebinding origins print finite ID links and aggregate repeated cases" (fun () ->
      let source = aliases ^ seed ^ "spec copy { f = some(F(Num)), copied = f }, " ^ law in
      let text = report source in
      includes "99 additional cases with this origin" text;
      includes "binding copied" text;
      includes "draws: f = recipe #0" text;
      equal "one catalogue entry" 1 (List.length (Recipe.entries (run source).run.admission.catalogue));
      equal "bounded report" true (String.length text < 6000));
    test "anchored row assignments are concrete in reports" (fun () ->
      let text = report {|F(A): (A) -> A, id: x -> x,
spec seed { f = id, ensure f({ n: 1 }) == { n: 1 } },
spec `F` rows { f = every(F({ ..?R })), x = some({ ..R }), ensure f(x) == x }|} in
      includes "assignments: ..R := { n: Num }" text;
      includes "Outcome: PASS" text);
    test "replay includes signed seed and explicit depth, independent of formatting calls" (fun () ->
      let source = aliases ^ seed ^ law in
      let first = report ~seed:(-42L) ~max_depth:0 source in
      ignore (Run.Report.value (Eval.Opaque { namespace = 9999; member = 3 }));
      Alcotest.(check string) "replay" first (report ~seed:(-42L) ~max_depth:0 source);
      includes "--seed -42 --max-depth 0" first);
  ];
  "coverage", [
    test "incompatible subjects name concrete types and their shared variable" (fun () ->
      let text = report (aliases ^ {|id: x -> x + 0, text: x -> x ++ "",
spec seed { f = id, g = { run: text }, ensure f(0) == 0, ensure g.run("a") == "a" }, |} ^ pair) in
      List.iter (fun f -> includes f text)
        [ "INCONCLUSIVE spec \"`F` agrees with `G`\""; "(not run)"; "(Num) -> Num";
          "{ run: (String) -> String }"; "unmatched subjects:";
          "shared type/row arguments must agree: A"; "Outcome: INCONCLUSIVE" ]);
    test "passing consumers identify their unchecked law assumptions" (fun () ->
      let text = report (aliases ^ seed ^
        "spec `F` auxiliary { f = every(F(?A)), g = some(G(A)) }, spec consume { f = some(F(Num)), ensure f(2) == 2 }") in
      List.iter (fun f -> includes f text)
        [ "unchecked obligation: f = recipe #0"; "no admitted recipe for g";
          "passed, assuming unchecked recipe #0: law \"`F` auxiliary\" has incomplete coverage";
          "PASS spec \"consume\""; "Outcome: INCONCLUSIVE" ]);
    test "partial coverage retains an unchecked subject after successful instantiations" (fun () ->
      let text = report (aliases ^ {|id: x -> x + 0, text: x -> x ++ "",
spec seed { f = id, s = text, ensure f(0) == 0, ensure s("a") == "a" },
spec box { f = some(F(Num)), g = { run: f } }, |} ^ pair) in
      includes "PASS instantiation 1" text;
      includes "unmatched subjects: f = recipe #1" text;
      includes "Outcome: INCONCLUSIVE" text);
    test "substitution-created missing draws and empty generated inputs are explained" (fun () ->
      includes "x needs a recipe after substitution: (Num) -> Num"
        (report {|Higher(A): (A) -> Num, apply: f -> f(0),
spec seed { h = apply, ensure h(x -> x + 0) == 0 },
spec `Higher` usable { h = every(Higher(?A)), x = some(A), ensure h(x) == h(x) }|});
      includes "x is uninhabited after substitution: Never"
        (report {|Box(A): { run: (Num) -> Num, empty: [A] }, id: x -> x + 0,
spec seed { b = { run: id, empty: [] }, ensure b.run(0) == 0 },
spec `Box` law { b = every(Box(?A)), x = some(A), ensure x == x }|}));
    test "failure takes precedence without hiding coverage gaps" (fun () ->
      let text = report (aliases ^ seed ^ pair ^ ", spec failure { ensure 'false }") in
      includes "INCONCLUSIVE spec \"`F` agrees with `G`\"" text;
      includes "FAIL spec \"failure\"" text;
      includes "Outcome: FAIL" text);
    test "vacuity reports checked nothing and warnings are delivered once in phases" (fun () ->
      let delivered = ref [] in
      let result = Run.source ~on_warnings:(fun warnings -> delivered := !delivered @ warnings)
        (Lexing.from_string ("Duplicate = 'a | 'a, " ^ aliases ^ law)) in
      equal "compile and runtime warnings" 2 (List.length result.warnings);
      equal "delivered once in order" result.warnings !delivered;
      let text = Run.Report.to_string result.run in
      includes "VACUOUS spec \"`F` identity\"" text;
      includes "no subjects; checked nothing" text;
      includes "Outcome: PASS" text);
  ];
  "admission gaps", [
    test "a failed producer contributes no recipe and leaves the consumer unexecuted" (fun () ->
      let text = report (aliases ^ "id: x -> x + 0, spec seed { f = id, ensure f(0) == 0, ensure 'false }, spec consume { f = some(F(Num)) }") in
      includes "failed instantiation contributed no recipes" text;
      includes "INCONCLUSIVE spec \"consume\"" text;
      includes "no admitted recipe for f: (Num) -> Num" text;
      includes "Outcome: FAIL" text);
    test "fixtures report their exclusion and leave consumers inconclusive" (fun () ->
      let text = report "spec fixture { f = x -> x + 1 }, spec consume { f = some((Num) -> Num) }" in
      includes "not admitted: f" text;
      includes "fixture reaches a spec function at reports.duetto:1:" text;
      includes "Outcome: INCONCLUSIVE" text);
    test "opaque captures are excluded with their reason" (fun () ->
      let text = report {|make: a -> x -> { ignored = a, << x + 0 },
spec seed { a = some(?A), f = make(a), ensure f(0) == 0 },
spec consume { f = some((Num) -> Num) }|} in
      includes "value reaches an opaque token" text;
      includes "Outcome: INCONCLUSIVE" text);
    test "depth reports show deferred construction and increasing depth enables the consumer" (fun () ->
      let source = aliases ^ seed ^ "spec wrap { f = some(F(Num)), box = { run: f } }, spec consume { box = some(G(Num)) }" in
      let limited = report ~max_depth:0 source in
      includes "Depth limit:" limited;
      includes "needs depth 1 (limit 0)" limited;
      includes "Outcome: INCONCLUSIVE" limited;
      includes "Outcome: PASS" (report ~max_depth:1 source));
    test "missing producers and ungrounded cycles retain distinct diagnostics" (fun () ->
      List.iter (fun (source, fragment) ->
        match Run.source (Lexing.from_string source) with
        | _ -> Alcotest.fail "expected a grounding diagnostic"
        | exception Diagnostic.Error error -> includes fragment (Diagnostic.string_of_error error))
        [ "spec missing { f = some((Num) -> Num) }", "no potential producer";
          "spec cycle { f = some((Num) -> Num), copied = f }", "ungrounded producers" ]);
  ];
]

let () =
  let paths, argv = Test_support.Fixture_args.arguments () in
  Alcotest.run ~argv "recipe reports" (("acceptance", List.map acceptance paths) :: tests)
