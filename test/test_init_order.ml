(* Initialization order, independently of typing. These sources need no
   extracted signatures. *)
let test name f = Alcotest.test_case name `Quick f

let check_source ?(filename = "") src =
  let lexbuf = Lexing.from_string src in
  Lexing.set_filename lexbuf filename;
  let core, _ = Duetto.Lower.file (Duetto.Parse.parse lexbuf) in
  Duetto.Init_order.file core

let accepts name src =
  test name (fun () ->
    match check_source src with
    | () -> ()
    | exception Duetto.Diagnostic.Error e ->
        Alcotest.failf "expected success\nactual error: %s" (Duetto.Diagnostic.string_of_error e))

let rejects name src expected =
  test name (fun () ->
    match check_source src with
    | () -> Alcotest.failf "expected initialization error: %s" expected
    | exception Duetto.Diagnostic.Error (Duetto.Diagnostic.Initialization_order _ as e) ->
        Alcotest.(check string) "message" expected (Duetto.Diagnostic.string_of_error e)
    | exception Duetto.Diagnostic.Error e ->
        Alcotest.failf "unexpected error: %s" (Duetto.Diagnostic.string_of_error e))

let () =
  Alcotest.run "init_order"
    [
      ( "accepted",
        [
          accepts "empty file" "";
          accepts "section 3.5: computed function and later lambdas"
            "make_adder = n -> x -> x + n,\nf = make_adder(1),\ng = x -> h(f(x)),\nh = x -> x * 2";
          accepts "a later lambda is hoisted" "answer = f(1), f = n -> n + 1";
          accepts "unused lambda may mention a later constant" "f = n -> c, c = 1";
          accepts "check at the call, not the lambda declaration"
            "f = n -> c, c = 1, answer = f(1)";
          accepts "computed function alias after its captures are ready"
            "f = n -> c, c = 1, alias = f, answer = alias(0)";
          accepts "transitive dependency initialized before use"
            "f = n -> g(n), g = n -> c, c = 1, answer = f(0)";
          accepts "self recursion terminates in the analysis"
            "f = n -> f(n), answer = f(0)";
          accepts "mutual recursion terminates in the analysis"
            "f = n -> g(n), g = n -> f(n), answer = f(0)";
          accepts "a recursive group with an initialized capture"
            "f = n -> g(n) + c, g = n -> f(n), c = 1, answer = g(0)";
          accepts "unrelated sibling does not add captures"
            "f = n -> late, g = n -> n, answer = g(0), late = 1";
          accepts "fields participate in safe initialization"
            "f: n -> c, c: 1, answer: f(0)";
          accepts "parameter shadows the later file constant"
            "f = c -> c, answer = f(1), c = 2";
          accepts "callee parameter shadows an unrelated lambda"
            "f = g -> g(1), g = n -> late, answer = f(n -> n), late = 1";
          accepts "a lambda's own bindings are initialized during the call"
            "answer = f(), f = () -> { n = 1, <<n }";
        ] );
      ( "rejected",
        [
          rejects "section 3.5: self read through two lambdas"
            "f = x -> g(x),\nf_res = f(1),\ng = x -> x * f_res"
            "'f_res' at :2:1 is used before it is initialized:\n  f_res calls f, f calls g, g reads f_res";
          rejects "later constant"
            "f = n -> c,\nanswer = f(1),\nc = 1"
            "'c' at :3:1 is used before it is initialized:\n  answer calls f, f reads c";
          rejects "self read through one lambda"
            "f = n -> answer,\nanswer = f(1)"
            "'answer' at :2:1 is used before it is initialized:\n  answer calls f, f reads answer";
          rejects "an early use of a later lambda"
            "answer = f(1),\nf = n -> c,\nc = 1"
            "'c' at :3:1 is used before it is initialized:\n  answer calls f, f reads c";
          rejects "file fields are reads too"
            "f = n -> c,\na: f(1),\nc: 2"
            "'c' at :3:1 is used before it is initialized:\n  a calls f, f reads c";
          rejects "lambda field is followed too"
            "f: n -> c,\na = f(1),\nc = 2"
            "'c' at :3:1 is used before it is initialized:\n  a calls f, f reads c";
          rejects "a function alias is computed"
            "f = n -> c,\nalias = f,\nc = 1"
            "'c' at :3:1 is used before it is initialized:\n  alias mentions f, f reads c";
          rejects "lambda stored in a list counts as a mention"
            "f = n -> c,\nfunctions = [f],\nc = 1"
            "'c' at :3:1 is used before it is initialized:\n  functions mentions f, f reads c";
          rejects "lambda passed to a built-in counts as a mention"
            "f = n -> c,\nvalues = map([1], f),\nc = 1"
            "'c' at :3:1 is used before it is initialized:\n  values mentions f, f reads c";
          rejects "lambda passed to a user function counts as a mention"
            "apply = (fn, n) -> fn(n),\nf = n -> c,\nanswer = apply(f, 1),\nc = 1"
            "'c' at :4:1 is used before it is initialized:\n  answer mentions f, f reads c";
          rejects "a call in an equality operand counts"
            "f = n -> c,\nsame = 1 == f(0),\nc = 1"
            "'c' at :3:1 is used before it is initialized:\n  same calls f, f reads c";
          rejects "projection traverses its receiver"
            "f = n -> c,\nanswer = f(0).value,\nc = { value: 1 }"
            "'c' at :3:1 is used before it is initialized:\n  answer calls f, f reads c";
          rejects "all case branches count"
            "f = n -> c,\nanswer = case 'true { 'true -> 0, 'false -> f(0) },\nc = 1"
            "'c' at :3:1 is used before it is initialized:\n  answer calls f, f reads c";
          rejects "case scrutinee counts"
            "f = n -> c,\nanswer = case f(0) { 'true -> 1, 'false -> 0 },\nc = 'true"
            "'c' at :3:1 is used before it is initialized:\n  answer calls f, f reads c";
          rejects "anonymous callback mentions file lambdas"
            "f = n -> c,\nvalues = map([1], n -> f(n)),\nc = 1"
            "'c' at :3:1 is used before it is initialized:\n  values calls f, f reads c";
          rejects "cycle does not hide an unavailable capture"
            "f = n -> g(n),\ng = n -> f(n) + c,\nanswer = f(0),\nc = 1"
            "'c' at :4:1 is used before it is initialized:\n  answer calls f, f calls g, g reads c";
        ] );
      ( "nested scopes",
        [
          rejects "section 3.5 inside a block"
            "result = {\n  f = x -> g(x),\n  f_res = f(1),\n  g = x -> x * f_res,\n  <<f_res\n}"
            "'f_res' at :3:3 is used before it is initialized:\n  f_res calls f, f calls g, g reads f_res";
          accepts "a safe recursive block"
            "result = { f = n -> g(n), g = n -> f(n), <<f(0) }";
          rejects "nested initializer reaches a later file binding"
            "x = { y = f(1), <<y },\nf = n -> z,\nz = 1"
            "'z' at :3:1 is used before it is initialized:\n  x calls f, f reads z";
          accepts "nested initializer with the file dependency ready"
            "f = n -> z, z = 1, x = { y = f(1), <<y }";
          rejects "a nested record's own field is too early"
            "r = {\n  get: () -> value,\n  first: get(),\n  value: 1\n}"
            "'value' at :4:3 is used before it is initialized:\n  first calls get, get reads value";
          accepts "a nested record's own field is ready"
            "r = { get: () -> value, value: 1, first: get() }";
          accepts "a record exports a lambda after its captures are ready"
            "r = { get: () -> value, value = 1 }";
          rejects "value mentions in nested records are conservative"
            "r = {\n  get = () -> value,\n  saved: [get],\n  value = 1\n}"
            "'value' at :4:3 is used before it is initialized:\n  saved mentions get, get reads value";
          rejects "computed record captures cannot contain themselves"
            "r = {\n  get = () -> saved,\n  saved: { fn: get }\n}"
            "'saved' at :3:3 is used before it is initialized:\n  saved mentions get, get reads saved";
          rejects "multiple eager scopes retain their enclosing entry"
            "run = () -> {\n  f = () -> z,\n  x = { y = { <<f() }, <<y },\n  z = 1,\n  <<x\n}"
            "'z' at :4:3 is used before it is initialized:\n  x calls f, f reads z";
          accepts "multiple eager scopes with an earlier capture"
            "run = () -> { f = () -> z, z = 1, x = { y = { <<f() }, <<y }, <<x }";
          rejects "a call in a block result is checked"
            "run = () -> {\n  f = () -> z,\n  x = { <<f() },\n  z = 1,\n  <<x\n}"
            "'z' at :4:3 is used before it is initialized:\n  x calls f, f reads z";
          accepts "block result runs after all its own entries"
            "x = { f = () -> c, c = 1, <<f() }";
          accepts "lambda returned by a block has initialized captures"
            "x = { f = () -> c, c = 1, <<f }";
          accepts "a block inside a result retains completed outer entries"
            "x = { f = () -> c, c = 1, <<{ <<f() } }";
          accepts "an inner binding shadows the outer later constant"
            "run = () -> { c = 1, x = { f = c -> c, <<f(2) }, <<x }";
          accepts "shadowed names retain their resolved identity"
            "run = () -> { c = 1, x = { c = { c }, <<c }, <<x }";
        ] );
      ( "nested expressions",
        List.map
          (fun (name, before, after) ->
            rejects name
              (before ^ "{\n  get = () -> c,\n  value = get(),\n  c = 1,\n  <<value\n}" ^ after)
              "'c' at :4:3 is used before it is initialized:\n  value calls get, get reads c")
          [ ("block inside a list", "answer = [", "]");
            ("block inside a call argument", "answer = length(", ")");
            ("block inside a projection", "answer = ", ".value");
            ("block inside an equality operand", "answer = ", " == 1");
            ("block inside a case scrutinee", "answer = case ", " { 'true -> 1, 'false -> 0 }");
            ("block inside an unselected case branch",
             "answer = case 'true { 'true -> 0, 'false -> ", " }") ] );
      ( "lambda boundaries",
        [
          accepts "body's outer capture is checked at the call"
            "f = () -> { y = g(), <<y }, g = () -> c, c = 1, answer = f()";
          rejects "body's outer capture is not forgotten at the call"
            "f = () -> { y = g(), <<y },\ng = () -> c,\nanswer = f(),\nc = 1"
            "'c' at :4:1 is used before it is initialized:\n  answer calls f, f calls g, g reads c";
          accepts "own computed bindings are not prerequisites of a call"
            "answer = f(), f = () -> { get = () -> n, n = 1, value = get(), <<value }";
          accepts "own nested record fields are not prerequisites of a call"
            "answer = f(), f = () -> { r = { get: () -> n, n = 1 }, <<r }";
          rejects "own computed bindings still have their order checked"
            "f = () -> {\n  get = () -> n,\n  value = get(),\n  n = 1,\n  <<value\n}"
            "'n' at :4:3 is used before it is initialized:\n  value calls get, get reads n";
          rejects "unused lambda bodies are checked too"
            "f = () -> {\n  value = get(),\n  get = () -> n,\n  n = 1,\n  <<value\n}"
            "'n' at :4:3 is used before it is initialized:\n  value calls get, get reads n";
          accepts "recursive call initializes a different invocation's locals"
            "f = () -> { x = f(), <<x }, answer = f()";
          accepts "recursive call's nested locals are not current prerequisites"
            "f = () -> { r = { x: f() }, <<r }, answer = f()";
          accepts "returned closure captures a local initialized by its call"
            "f = () -> { get = () -> n, n = 1, <<get }, answer = f()";
          accepts "nested lambda defers a capture until its own use"
            "f = () -> { inner = () -> { value = get(), <<value }, get = () -> n, n = 1, <<inner() }, answer = f()";
          rejects "nested lambda exposes an early capture at its own use"
            "f = () -> {\n  inner = () -> { value = get(), <<value },\n  get = () -> n,\n  answer = inner(),\n  n = 1,\n  <<answer\n}"
            "'n' at :5:3 is used before it is initialized:\n  answer calls inner, inner calls get, get reads n";
          accepts "anonymous callback's own computed locals are initialized inside it"
            "answer = map([1], n -> { get = () -> value, value = n, <<get() })";
          rejects "anonymous callback's own initialization is checked"
            "answer = map([1], n -> {\n  get = () -> value,\n  first = get(),\n  value = n,\n  <<first\n})"
            "'value' at :4:3 is used before it is initialized:\n  first calls get, get reads value";
          accepts "nested lambda parameters shadow file names"
            "f = () -> { get = c -> c, <<get(1) }, answer = f(), c = 2";
          accepts "inner lambda parameters are available at their own calls"
            "f = () -> { get = n -> { value = n, <<value }, <<get(1) }, answer = f()";
        ] );
      ( "specs",
        [
          rejects "ensure before a captured some"
            "spec s {\n  f = () -> x,\n  ensure f() == 1,\n  x = some(Num)\n}"
            "'x' at :4:3 is used before it is initialized:\n  ensure at :3:3 calls f, f reads x";
          accepts "ensure after a captured some"
            "spec s { f = () -> x, x = some(Num), ensure f() == x }";
          rejects "ordinary spec local before a captured some"
            "spec s {\n  f = () -> x,\n  y = f(),\n  x = some(Num)\n}"
            "'x' at :4:3 is used before it is initialized:\n  y calls f, f reads x";
          rejects "ensure before a captured ordinary local"
            "spec s {\n  f = () -> x,\n  ensure f() == 1,\n  x = 1\n}"
            "'x' at :4:3 is used before it is initialized:\n  ensure at :3:3 calls f, f reads x";
          rejects "ensure's transitive recursive dependencies"
            "spec s {\n  f = () -> g(),\n  g = () -> f() + x,\n  ensure f() == 1,\n  x = some(Num)\n}"
            "'x' at :5:3 is used before it is initialized:\n  ensure at :4:3 calls f, f calls g, g reads x";
          rejects "a spec local that reaches itself"
            "spec s {\n  f = () -> x,\n  x = f()\n}"
            "'x' at :3:3 is used before it is initialized:\n  x calls f, f reads x";
          rejects "spec's lambda value mentions are conservative"
            "spec s {\n  f = () -> x,\n  saved = [f],\n  x = some(Num)\n}"
            "'x' at :4:3 is used before it is initialized:\n  saved mentions f, f reads x";
          rejects "ensure can pass a lambda without calling it directly"
            "spec s {\n  f = n -> x,\n  ensure length(map([1], f)) == 1,\n  x = some(Num)\n}"
            "'x' at :4:3 is used before it is initialized:\n  ensure at :3:3 mentions f, f reads x";
          accepts "spec sees a computed file field declared later"
            "spec s { ensure answer == 1 }, answer: 1";
          accepts "spec's call sees a file lambda's later captures"
            "spec s { ensure answer() == 1 }, answer: () -> c, c: 1";
          accepts "file is ready even in a spec's nested lambda"
            "spec s { f = () -> { value = answer(), <<value }, ensure f() == 1 }, answer: () -> c, c: 1";
          accepts "some is ready throughout nested computations after its entry"
            "spec s { x = some(Num), f = () -> { y = x, <<y }, ensure f() == x }";
          accepts "spec lambda's own some-free locals are initialized on call"
            "spec s { f = () -> { get = () -> x, x = 1, <<get() }, ensure f() == 1 }";
          rejects "spec lambda's own early read is checked"
            "spec s {\n  f = () -> {\n    get = () -> x,\n    y = get(),\n    x = 1,\n    <<y\n  },\n  ensure f() == 1\n}"
            "'x' at :5:5 is used before it is initialized:\n  y calls get, get reads x";
          rejects "nested spec initializer retains the enclosing spec entry"
            "spec s {\n  f = () -> x,\n  y = { <<f() },\n  x = some(Num)\n}"
            "'x' at :4:3 is used before it is initialized:\n  y calls f, f reads x";
          accepts "independent spec scopes can reuse names"
            "spec one { f = () -> x, x = some(Num), ensure f() == x }, spec two { f = () -> x, x = some(String), ensure f() == x }";
        ] );
      ( "witnesses",
        [
          rejects "shortest chain wins over a longer earlier branch"
            "a = () -> b() + c(),\nb = () -> d(),\nc = () -> late,\nd = () -> late,\nanswer = a(),\nlate = 1"
            "'late' at :6:1 is used before it is initialized:\n  answer calls a, a calls c, c reads late";
          rejects "reference order breaks ties, not declaration order"
            "a = () -> b() + c(),\nc = () -> second,\nb = () -> first,\nanswer = a(),\nfirst = 1,\nsecond = 2"
            "'first' at :5:1 is used before it is initialized:\n  answer calls a, a calls b, b reads first";
          rejects "computed bindings are checked in source order"
            "f = () -> z,\ng = () -> y,\na = f(),\nb = g(),\ny = 1,\nz = 1"
            "'z' at :6:1 is used before it is initialized:\n  a calls f, f reads z";
          test "declarations, initializer and occurrence positions survive" (fun () ->
            match check_source ~filename:"init.duetto" "f = n -> c,\nx = f(1),\nc = 1" with
            | () -> Alcotest.fail "expected initialization error"
            | exception Duetto.Diagnostic.Error
                (Duetto.Diagnostic.Initialization_order { binding; initializing; chain }) ->
                let position = Duetto.Position.to_string in
                Alcotest.(check (pair string string)) "unavailable declaration"
                  ("c", "init.duetto:3:1") (binding.name, position binding.position);
                let declaration = function
                  | Duetto.Diagnostic.Binding b -> (b.name, position b.position)
                  | _ -> Alcotest.fail "expected a binding"
                in
                Alcotest.(check (pair string string)) "initializer"
                  ("x", "init.duetto:2:1") (declaration initializing);
                let steps =
                  List.map
                    (fun (step : Duetto.Diagnostic.initialization_step) ->
                      (snd (declaration step.source), position step.target.position, position step.at))
                    chain
                in
                Alcotest.(check (list (triple string string string))) "reference chain"
                  [ ("init.duetto:2:1", "init.duetto:1:1", "init.duetto:2:5");
                    ("init.duetto:1:1", "init.duetto:3:1", "init.duetto:1:10") ]
                  steps
            | exception Duetto.Diagnostic.Error e ->
                Alcotest.failf "unexpected error: %s" (Duetto.Diagnostic.string_of_error e));
        ] );
    ]
