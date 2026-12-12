(* Step 9a: capture metadata, independently of typing and execution. Every
   source is lowered and initialization-checked; expected capture lists
   follow lambda sites in source order and bindings in resolved-id order. *)
module Core = Duetto.Core
module Eval = Duetto.Eval
module Captures = Eval.Captures

let test name f = Alcotest.test_case name `Quick f

let lower ?(filename = "") source =
  let lexbuf = Lexing.from_string source in
  Lexing.set_filename lexbuf filename;
  let core, _ = Duetto.Lower.file (Duetto.Parse.parse lexbuf) in
  Duetto.Init_order.file core;
  core

let prepare source = Eval.prepare (lower source)

let capture_names (program : Eval.program) =
  Captures.Sites.bindings program.captures
  |> List.map (fun (_, vars) -> List.map (fun (v : Core.var) -> v.name) vars)

let check name source expected =
  test name (fun () ->
    Alcotest.(check (list (list string))) "captures" expected (capture_names (prepare source)))

let capture_ids (program : Eval.program) (lambda : Core.expr) =
  Captures.find program.captures lambda.loc.start_pos
  |> List.map (fun (v : Core.var) -> v.id)

let () =
  Alcotest.run "eval"
    [
      ( "direct captures",
        [
          check "empty file" "" [];
          check "computed values without lambdas" "n = 1, s = \"s\", xs = [n], r = { n }" [];
          check "closed lambda" "f = x -> x" [ [] ];
          check "built-ins and literals are constants"
            "f = () -> [length([]), 1]" [ [] ];
          check "direct external value" "c = 1, f = x -> x + c" [ [ "c" ] ];
          check "later computed capture" "f = x -> x + c, c = 1" [ [ "c" ] ];
          check "captures are deduplicated and sorted by id"
            "a = 1, b = 2, f = x -> b + a + b" [ [ "a"; "b" ] ];
          check "all case branches contribute captures"
            "a = 1, b = 2, f = () -> case 'a { 'a -> a, 'b -> b }" [ [ "a"; "b" ] ];
          check "references under every expression form"
            "xs = [1], n = 2, tag = 'a, r = { value: 3 }, f = () -> [r.value, length(xs), case tag { 'a -> n, 'b -> n }, (x -> n)(0)]"
            [ [ "xs"; "n"; "tag"; "r" ]; [ "n" ] ];
          check "computed function alias is captured as a value"
            "g = x -> c, c = 1, alias = g, f = x -> alias(x)"
            [ [ "c" ]; [ "alias" ] ];
        ] );
      ( "sibling reachability",
        [
          check "self recursion has no external capture"
            "f = x -> f(x)" [ [] ];
          check "mutual recursion has no external capture"
            "f = x -> g(x), g = x -> f(x)" [ []; [] ];
          check "capture reached through a later sibling"
            "f = x -> g(x), g = x -> c, c = 1" [ [ "c" ]; [ "c" ] ];
          check "returning a sibling also follows its captures"
            "f = () -> g, g = x -> c, c = 1" [ [ "c" ]; [ "c" ] ];
          check "transitive chain"
            "a = 1, b = 2, f = x -> g(x) + a, g = x -> h(x), h = x -> b"
            [ [ "a"; "b" ]; [ "b" ]; [ "b" ] ];
          check "cycles collect every reachable external capture"
            "a = 1, b = 2, f = n -> case n == 0 { 'true -> a, 'false -> g(n - 1) }, g = n -> h(n), h = n -> case n == 0 { 'true -> b, 'false -> f(n - 1) }"
            [ [ "a"; "b" ]; [ "a"; "b" ]; [ "a"; "b" ] ];
          check "a diamond shares one capture"
            "f = x -> g(x) + h(x), g = x -> last(x), h = x -> last(x), last = x -> c, c = 1"
            [ [ "c" ]; [ "c" ]; [ "c" ]; [ "c" ] ];
          check "file fields participate in the group"
            "f: x -> g(x), g: x -> c, c: 1" [ [ "c" ]; [ "c" ] ];
          check "section 5.1: even reaches odd's capture"
            "make = n -> { even = k -> case k == 0 { 'true -> 'true, 'false -> odd(k - 1) }, odd = k -> case k == n { 'true -> 'false, 'false -> even(k - 1) }, <<even }"
            [ []; [ "n" ]; [ "n" ] ];
          check "section 5.1: unrelated sibling adds no capture"
            "make = n -> { id = x -> x, scale = y -> y * n, <<id }"
            [ []; []; [ "n" ] ];
          check "nested fields participate in the group"
            "make = n -> { f: x -> g(x), g: x -> n }"
            [ []; [ "n" ]; [ "n" ] ];
        ] );
      ( "lexical boundaries",
        [
          check "section 5.1: curried adder"
            "adder = n -> x -> x + n" [ []; [ "n" ] ];
          check "dependencies beneath a nested lambda reach the outer lambda"
            "c = 1, make = n -> x -> c + x" [ [ "c" ]; [ "c" ] ];
          check "an outer parameter is available to an inner lambda"
            "f = x -> y -> x + y" [ []; [ "x" ] ];
          check "lambda locals are excluded from the outer captures"
            "make = n -> { x = n + 1, inner = () -> x, <<inner }"
            [ []; [ "x" ] ];
          check "outer lambda group members are captured as values"
            "outer = x -> c, c = 1, make = () -> { inner = x -> outer(x), <<inner }"
            [ [ "c" ]; [ "c" ]; [ "outer" ] ];
          check "an anonymous lambda captures a referenced function value"
            "g = x -> c, c = 1, fs = [x -> g(x)]"
            [ [ "c" ]; [ "g" ] ];
          check "sibling references beneath an anonymous lambda"
            "c = 1, f = () -> x -> g(x), g = x -> c"
            [ [ "c" ]; [ "g" ]; [ "c" ] ];
          check "sibling references beneath a nested struct"
            "f = () -> { inner = x -> g(x), <<inner }, g = x -> c, c = 1"
            [ [ "c" ]; [ "g" ]; [ "c" ] ];
          check "computed function binding is outside the sibling group"
            "wrap = f -> f, c = 1, built = wrap(x -> c), use = () -> built"
            [ []; [ "c" ]; [ "built" ] ];
          check "parameter shadows a file capture"
            "c = 1, f = c -> c" [ [] ];
          check "parameter shadows a sibling"
            "g = x -> c, c = 1, f = g -> g(0)" [ [ "c" ]; [] ];
          check "nested declarations shadow outer captures"
            "c = 1, make = () -> { c = 2, f = () -> c, <<f }"
            [ []; [ "c" ] ];
          test "a same-named parameter retains its resolved id" (fun () ->
            let core = lower "x = 1, make = x -> y -> x" in
            let program = Eval.prepare core in
            match core.bindings with
            | [ outer; { value = { node = Core.Lambda ([ param ], inner); _ }; _ } ] ->
                Alcotest.(check (list int)) "parameter capture" [ param.id ] (capture_ids program inner);
                Alcotest.(check bool) "distinct from file binding" true (param.id <> outer.var.id)
            | _ -> Alcotest.fail "expected a curried lambda");
          test "a same-named local retains its resolved id" (fun () ->
            let core = lower "c = 1, make = () -> { c = 2, f = () -> c, <<f }" in
            let program = Eval.prepare core in
            match core.bindings with
            | [ outer; { value = { node = Core.Lambda ([], { node = Core.Struct s; _ }); _ }; _ } ] ->
                (match s.bindings with
                 | [ local; f ] ->
                     Alcotest.(check (list int)) "local capture" [ local.var.id ] (capture_ids program f.value);
                     Alcotest.(check bool) "distinct from file binding" true (local.var.id <> outer.var.id)
                 | _ -> Alcotest.fail "expected two block bindings")
            | _ -> Alcotest.fail "expected a block in a lambda");
        ] );
      ( "lambda discovery",
        [
          check "call callee and argument lambdas"
            "c = 1, value = (f -> f)(x -> c)" [ []; [ "c" ] ];
          check "projection receiver"
            "c = 1, value = { f: x -> c }.f" [ [ "c" ] ];
          check "both equality operands have distinct sites"
            "c = 1, same = (x -> c) == (x -> c)" [ [ "c" ]; [ "c" ] ];
          check "every case branch is indexed"
            "c = 1, value = case 'a { 'a -> x -> c, 'b -> x -> c }"
            [ [ "c" ]; [ "c" ] ];
          check "case scrutinee"
            "c = 1, value = case { f = () -> c, <<'a } { 'a -> 0 }" [ [ "c" ] ];
          check "block result"
            "c = 1, value = { <<x -> c }" [ [ "c" ] ];
        ] );
      ( "specs",
        [
          check "some bindings are external captures of spec lambdas"
            "spec s { f = () -> g(), g = () -> x, x = some(Num), ensure f() == x }"
            [ [ "x" ]; [ "x" ] ];
          check "spec lambda captures a file function as a value"
            "source: () -> c, c: 1, spec s { f = () -> source(), ensure f() == c }"
            [ [ "c" ]; [ "source" ] ];
          check "anonymous lambda inside an ensure"
            "api: x -> x, spec s { item = some(Num), ensure api((() -> item)()) == item }"
            [ []; [ "item" ] ];
          check "ordinary spec locals can be captured"
            "spec s { f = () -> x, x = 1, ensure f() == x }" [ [ "x" ] ];
          check "preparation does not execute ensures"
            "spec s { ensure 'false }" [];
          test "same-named captures in separate specs have different ids" (fun () ->
            let core = lower
                "spec a { f = () -> x, x = some(Num), ensure f() == x }, spec b { f = () -> x, x = some(Num), ensure f() == x }"
            in
            let program = Eval.prepare core in
            let spec_capture (spec : Core.spec) =
              match spec.entries with
              | Core.Let (_, f) :: Core.Some_value (x, _, _) :: _ ->
                  Alcotest.(check (list int)) "spec's own capture" [ x.id ] (capture_ids program f);
                  x.id
              | _ -> Alcotest.fail "expected a lambda and some binding"
            in
            match core.specs with
            | [ a; b ] ->
                let a_id = spec_capture a and b_id = spec_capture b in
                Alcotest.(check bool) "separate spec bindings" true (a_id <> b_id)
            | _ -> Alcotest.fail "expected two specs");
        ] );
      ( "preparation",
        [
          test "sites retain filename, line and column" (fun () ->
            let program = Eval.prepare (lower ~filename:"capture.duetto" "# heading\nadder = n ->\n x -> x + n") in
            let sites = Captures.Sites.bindings program.captures |> List.map (fun (site, _) -> Duetto.Position.to_string site) in
            Alcotest.(check (list string)) "sites"
              [ "capture.duetto:2:9"; "capture.duetto:3:2" ] sites);
          test "metadata is deterministic and leaves the core unchanged" (fun () ->
            let source =
              "c = 1, make = n -> { f = x -> g(x), g = x -> n + c, <<f }"
            in
            let core = lower source in
            let before = Core.to_string core in
            let snapshot (program : Eval.program) =
              Captures.Sites.bindings program.captures
              |> List.map (fun (site, vars) ->
                   (Duetto.Position.to_string site, List.map (fun (v : Core.var) -> v.id) vars))
            in
            let first = snapshot (Eval.prepare core) in
            Alcotest.(check (list (pair string (list int)))) "same core" first (snapshot (Eval.prepare core));
            Alcotest.(check (list (pair string (list int)))) "same source" first (snapshot (prepare source));
            Alcotest.(check string) "unchanged core" before (Core.to_string core));
        ] );
    ]
