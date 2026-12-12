(* Step 8a: initialization of file bindings, independently of typing.
   These sources need no specs or extracted signatures. *)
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
                Alcotest.(check (pair string string)) "initializer"
                  ("x", "init.duetto:2:1") (initializing.name, position initializing.position);
                let steps =
                  List.map
                    (fun (step : Duetto.Diagnostic.initialization_step) ->
                      (position step.source.position, position step.target.position, position step.at))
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
