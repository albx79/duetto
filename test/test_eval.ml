(* Capture metadata is tested independently of typing and execution:
   expected lists follow lambda sites in source order and bindings in
   resolved-id order. Runtime tests additionally check every source before
   evaluating it. *)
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

let checked_program ?filename source =
  let core = lower ?filename source in
  ignore (Duetto.Check.file core);
  Eval.prepare core

let run source =
  let program = checked_program source in
  (program, Eval.file program)

let binding (program : Eval.program) name =
  List.find (fun (binding : Core.binding) -> binding.var.name = name) program.core.bindings

let lookup program (instance : Eval.instance) name =
  Eval.Env.find instance.env (binding program name).var

(* A finite observation for test output. Never compare or print a whole
   closure environment, which includes recursive links through slots. *)
let rec value_text = function
  | Eval.Num n -> Duetto.Num.to_string n
  | Eval.String s -> Printf.sprintf "%S" s
  | Eval.Label label -> "'" ^ label
  | Eval.List items -> "[" ^ String.concat ", " (List.map value_text items) ^ "]"
  | Eval.Record fields ->
      let fields = Eval.Fields.bindings fields in
      "{" ^ String.concat ", " (List.map (fun (name, value) -> name ^ ": " ^ value_text value) fields) ^ "}"
  | Eval.Closure _ -> "<closure>"
  | Eval.Builtin builtin -> "%" ^ Duetto.Builtins.to_string builtin
  | Eval.Opaque { namespace; member } -> Printf.sprintf "<opaque %d:%d>" namespace member

let check_value expected value = Alcotest.(check string) "value" expected (value_text value)

let runtime name source result expected =
  test name (fun () ->
    let program, instance = run source in
    check_value expected (lookup program instance result))

let internal_error expected f =
  match f () with
  | _ -> Alcotest.fail "expected an internal invariant failure"
  | exception Invalid_argument message -> Alcotest.(check string) "internal error" expected message

let with_small_stack f =
  let saved = Gc.get () in
  Fun.protect ~finally:(fun () -> Gc.set saved)
    (fun () -> Gc.set { saved with stack_limit = 32768 }; f ())

let stack_error expected f =
  with_small_stack (fun () ->
    match f () with
    | _ -> Alcotest.fail "expected a stack exhaustion diagnostic"
    | exception Duetto.Diagnostic.Error (Duetto.Diagnostic.Runtime_stack_overflow _ as error) ->
        Alcotest.(check string) "diagnostic" expected (Duetto.Diagnostic.string_of_error error)
    | exception Duetto.Diagnostic.Error error ->
        Alcotest.failf "unexpected diagnostic: %s" (Duetto.Diagnostic.string_of_error error)
    | exception Stack_overflow -> Alcotest.fail "uncaught Stack_overflow")

let invoice path =
  test path (fun () ->
    let channel = open_in_bin path in
    let source = Fun.protect ~finally:(fun () -> close_in_noerr channel)
        (fun () -> really_input_string channel (in_channel_length channel))
    in
    let lexbuf = Lexing.from_string source in
    Lexing.set_filename lexbuf path;
    let core, lowering_warnings = Duetto.Lower.file (Duetto.Parse.parse lexbuf) in
    let checked = Duetto.Check.file core in
    Alcotest.(check (list string)) "warnings" []
      (List.map Duetto.Diagnostic.string_of_warning (lowering_warnings @ checked.warnings));
    let instance = Eval.file (Eval.prepare core) in
    let call name args expected =
      let value = Eval.apply (Eval.field instance.exports name) args in
      Alcotest.(check string) name expected (value_text value)
    in
    let num n = Eval.Num (Duetto.Num.of_string n) in
    let label l = Eval.Label l in
    let record fields = Eval.Record
        (List.fold_left (fun fields (name, value) -> Eval.Fields.add name value fields) Eval.Fields.empty fields)
    in
    let item name price quantity = record
        [ "name", Eval.String name; "price", num price; "quantity", num quantity ]
    in
    let items = Eval.List [ item "pen" "1.5" "4"; item "notebook" "3" "2" ] in
    (match instance.exports with
     | Eval.Record fields ->
         Alcotest.(check (list string)) "public fields"
           [ "count_where"; "discount_rate"; "heading"; "invoice"; "line_total"; "names";
             "overdue"; "shipping"; "ships_free"; "split"; "subtotal"; "tax" ]
           (List.map fst (Eval.Fields.bindings fields))
     | _ -> Alcotest.fail "expected a file record");
    call "discount_rate" [ label "member" ] "0.1";
    call "line_total" [ item "pen" "1.5" "4" ] "6";
    call "subtotal" [ items ] "12";
    call "subtotal" [ Eval.List [] ] "0";
    call "tax" [ num "100" ] "22";
    call "ships_free" [ label "staff" ] "'true";
    call "ships_free" [ label "member" ] "'false";
    call "shipping" [ label "member" ] "4.9";
    call "shipping" [ label "staff" ] "0";
    call "invoice" [ items; label "member" ]
      "{delivery: 4.9, discount: 1.2, net: 12, total: 18.076, vat: 2.376}";
    call "heading" [ record [ "name", Eval.String "Ada"; "id", num "1" ] ] "\"Invoice for Ada\"";
    call "names" [ items ] "[\"pen\", \"notebook\"]";
    call "count_where"
      [ Eval.List [ label "staff"; label "member"; label "staff" ]; Eval.field instance.exports "ships_free" ] "2";
    call "overdue" [ num "100"; num "2" ] "104.04";
    call "split" [ num "1000"; num "3" ] "{each: 333, extra: 1}")

let () =
  let examples, argv = Test_support.Fixture_args.arguments () in
  Alcotest.run ~argv "eval"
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
      ( "runtime values",
        [
          runtime "numeric literal" "answer = 42" "answer" "42";
          runtime "string literal" "answer = \"hello\"" "answer" "\"hello\"";
          runtime "label literal" "answer = 'ready" "answer" "'ready";
          runtime "empty list" "answer = []" "answer" "[]";
          runtime "lists keep their elements" "answer = [[1, 2], [3]]" "answer" "[[1, 2], [3]]";
          runtime "record contains only its fields"
            "answer = { hidden = 1, visible: hidden }" "answer" "{visible: 1}";
          runtime "nested projection"
            "record = { child: { value: 2 } }, answer = record.child.value" "answer" "2";
          runtime "primitive function is a value"
            "get = () -> length, answer = get()" "answer" "%length";
          runtime "primitive function can pass through a parameter"
            "id = f -> f, answer = id(map)" "answer" "%map";
          runtime "closures can be stored in data"
            "id = x -> x, answer = [{ fn: id }]" "answer" "[{fn: <closure>}]";
          test "opaque value passes through a captured parameter" (fun () ->
            let program, instance = run "keep = x -> { get: () -> x }" in
            let opaque = Eval.Opaque { namespace = 7; member = 2 } in
            let record = Eval.apply (lookup program instance "keep") [ opaque ] in
            check_value "<opaque 7:2>" (Eval.apply (Eval.field record "get") []));
        ] );
      ( "scope initialization",
        [
          test "empty file exports an empty record" (fun () ->
            let _, instance = run "" in
            check_value "{}" instance.exports);
          test "file keeps private bindings and exports only fields" (fun () ->
            let program, instance = run
                "T: Num, hidden = 1, answer: hidden, spec s { ensure answer == 1 }"
            in
            check_value "{answer: 1}" instance.exports;
            check_value "1" (lookup program instance "hidden"));
          runtime "computed bindings are initialized in source order"
            "first = 1, second = first, answer = [second, first]" "answer" "[1, 1]";
          runtime "computed file fields read initialized fields"
            "a: 1, b: a, spec s { ensure a == 1, ensure b == 1 }" "b" "1";
          runtime "computed nested fields read initialized fields"
            "r = { a: 1, b: a }, answer = r.b" "answer" "1";
          runtime "block result runs after its bindings"
            "answer = { first = 1, second = first, <<[second, first] }" "answer" "[1, 1]";
          runtime "block result can build a record"
            "answer = { hidden = 2, <<{ visible: hidden } }" "answer" "{visible: 2}";
          runtime "lambda is available before its source entry"
            "answer = id(2), id = x -> x" "answer" "2";
          runtime "nested lambda is hoisted"
            "answer = { first = id(2), id = x -> x, <<first }" "answer" "2";
          runtime "every sibling is installed before computations"
            "f = () -> g(), answer = f(), g = () -> 1" "answer" "1";
          runtime "later computed capture is not read at closure creation"
            "f = () -> later, later = 1, answer = f()" "answer" "1";
          runtime "transitive sibling capture is ready at the call"
            "f = () -> g(), g = () -> later, later = 1, answer = f()" "answer" "1";
          runtime "nested later capture"
            "answer = { f = () -> later, later = 2, <<f() }" "answer" "2";
          runtime "nested lambda field reads a private local"
            "r = { read: () -> hidden, hidden = 2 }, answer = r.read()" "answer" "2";
          runtime "an unused recursive body is deferred"
            "f = x -> f(x), answer = 1" "answer" "1";
          runtime "file initialization leaves specs for the runner"
            "spec s { ensure 'false }, answer = 1" "answer" "1";
          test "scope setup defers computed entries" (fun () ->
            let program = checked_program "x = 1, f = () -> x" in
            let env = Eval.enter_scope program Eval.Env.empty program.core.bindings in
            check_value "<closure>" (Eval.Env.find env (binding program "f").var);
            internal_error "Eval: binding 'x#0' at :1:1 is read before initialization"
              (fun () -> Eval.Env.find env (binding program "x").var);
            Eval.initialize_binding program env (binding program "x");
            check_value "1" (Eval.Env.find env (binding program "x").var));
          test "transitive identity captures share the later slot without reading it" (fun () ->
            let program = checked_program "f = () -> g(), g = () -> later, later = 1" in
            let env = Eval.enter_scope program Eval.Env.empty program.core.bindings in
            let f = Eval.Env.find env (binding program "f").var in
            match f with
            | Eval.Closure { captures = [ captured ]; _ } ->
                Alcotest.(check int) "captured binding" (binding program "later").var.id captured.var.id;
                Alcotest.(check bool) "shared scope slot" true
                  (captured == Eval.Env.slot env (binding program "later").var);
                Alcotest.(check bool) "capture initially uninitialized" true (Option.is_none captured.contents);
                Eval.initialize_binding program env (binding program "later");
                check_value "1" (Eval.Env.read captured);
                check_value "1" (Eval.apply f [])
            | _ -> Alcotest.fail "expected a closure with one identity capture");
          test "scope operations can interleave a spec's generated binding" (fun () ->
            let program = checked_program
                "spec s { f = () -> x, x = some(Num), ensure f() == x }"
            in
            match program.core.specs with
            | [ { entries = Core.Let (f, value) :: Core.Some_value (x, _, _) :: _; _ } ] ->
                let env = Eval.Env.allocate Eval.Env.empty [ f; x ] in
                Eval.install_lambdas program env [ { Core.var = f; is_field = false; value } ];
                let closure = Eval.Env.find env f in
                Eval.Env.initialize env x (Eval.Num (Duetto.Num.of_string "1"));
                check_value "1" (Eval.apply closure [])
            | _ -> Alcotest.fail "expected a spec with a lambda and some binding");
        ] );
      ( "closure calls",
        [
          runtime "multiple parameters"
            "pick = (first, second) -> second, answer = pick(1, 2)" "answer" "2";
          runtime "zero arguments"
            "f = () -> 2, answer = f()" "answer" "2";
          runtime "explicit empty-record argument to a zero-parameter lambda"
            "f = () -> 2, answer = f({})" "answer" "2";
          runtime "no arguments pass an empty record to a unary lambda"
            "id = x -> x, answer = id()" "answer" "{}";
          runtime "a parameter shadows a file local"
            "x = 1, id = x -> x, answer = id(2)" "answer" "2";
          runtime "a block local shadows a file local"
            "x = 1, answer = { x = 2, read = () -> x, <<read() }" "answer" "2";
          runtime "a callback is an ordinary closure"
            "call = (f, x) -> f(x), answer = call(x -> x, 2)" "answer" "2";
          runtime "an escaping lambda retains its parameter"
            "make = x -> () -> x, f = make(1), answer = f()" "answer" "1";
          runtime "an escaping lambda retains a computed local"
            "make = x -> { local = x, get = () -> local, <<get }, f = make(1), answer = f()"
            "answer" "1";
          runtime "later invocations preserve earlier parameter captures"
            "make = x -> () -> x, first = make(1), second = make(2), answer = [first(), second(), first()]"
            "answer" "[1, 2, 1]";
          runtime "later invocations preserve earlier struct locals"
            "make = x -> { local = x, get = () -> local, <<get }, first = make(1), second = make(2), answer = [first(), second(), first()]"
            "answer" "[1, 2, 1]";
          runtime "callbacks use the defining invocation's environment"
            "make = x -> { f = () -> x, run = g -> g(), <<{ f, run } }, a = make(1), b = make(2), answer = [b.run(a.f), a.run(b.f)]"
            "answer" "[1, 2]";
          test "mutually recursive closures share initialized sibling slots" (fun () ->
            let program, instance = run "f = x -> g(x), g = x -> f(x)" in
            match lookup program instance "f", lookup program instance "g" with
            | Eval.Closure f, Eval.Closure g ->
                Alcotest.(check int) "f has no external captures" 0 (List.length f.captures);
                Alcotest.(check int) "g has no external captures" 0 (List.length g.captures);
                Alcotest.(check bool) "f sees g's slot" true
                  (Eval.Env.slot f.env (binding program "g").var == Eval.Env.slot instance.env (binding program "g").var);
                Alcotest.(check bool) "g sees f's slot" true
                  (Eval.Env.slot g.env (binding program "f").var == Eval.Env.slot instance.env (binding program "f").var)
            | _ -> Alcotest.fail "expected two closures");
          test "a closure retains its originating program" (fun () ->
            let a_program, a = run "make = x -> () -> x" in
            let b_program, b = run "call = f -> f(2)" in
            let f = Eval.apply (lookup b_program b "call") [ lookup a_program a "make" ] in
            check_value "2" (Eval.apply f []));
        ] );
      ( "environment invariants",
        [
          test "a slot is initialized once" (fun () ->
            let program = checked_program "x = 1" in
            let var = (binding program "x").var in
            let env = Eval.Env.allocate Eval.Env.empty [ var ] in
            Eval.Env.initialize env var (Eval.Label "first");
            internal_error "Eval: binding 'x#0' at :1:1 is already initialized"
              (fun () -> Eval.Env.initialize env var (Eval.Label "second"));
            check_value "'first" (Eval.Env.find env var));
          test "allocating a scope preserves the enclosing environment" (fun () ->
            let program = checked_program "x = 1, y = x" in
            let x = (binding program "x").var and y = (binding program "y").var in
            let outer = Eval.Env.allocate Eval.Env.empty [ x ] in
            Eval.Env.initialize outer x (Eval.Label "outer");
            let inner = Eval.Env.allocate outer [ y ] in
            Eval.Env.initialize inner y (Eval.Label "inner");
            check_value "'outer" (Eval.Env.find inner x);
            internal_error "Eval: binding 'y#1' at :1:8 is not allocated"
              (fun () -> Eval.Env.find outer y));
          test "an existing binding cannot be allocated again" (fun () ->
            let program = checked_program "x = 1" in
            let var = (binding program "x").var in
            let env = Eval.Env.allocate Eval.Env.empty [ var ] in
            internal_error "Eval: binding 'x#0' at :1:1 is already allocated"
              (fun () -> Eval.Env.allocate env [ var ]));
          test "separate file initializations allocate independent slots" (fun () ->
            let program = checked_program "x = 1, get = () -> x" in
            let first = Eval.file program and second = Eval.file program in
            let x = (binding program "x").var in
            Alcotest.(check bool) "fresh slots" true
              (Eval.Env.slot first.env x != Eval.Env.slot second.env x);
            check_value "1" (Eval.apply (lookup program first "get") []);
            check_value "1" (Eval.apply (lookup program second "get") []));
        ] );
      ( "primitive dispatch",
        List.map
          (fun (name, expression, expected) -> runtime name ("answer = " ^ expression) "answer" expected)
          [ ("addition", "7 + 2", "9");
            ("subtraction", "7 - 2", "5");
            ("multiplication", "7 * 2", "14");
            ("division", "8 / 2", "4");
            ("remainder", "7 % 2", "1");
            ("negation", "-7", "-7") ]
        @ [
          runtime "string concatenation"
            "prefix = \"Hello, \", answer = prefix ++ \"Ada\"" "answer" "\"Hello, Ada\"";
          runtime "empty string concatenation"
            "answer = [\"\" ++ \"x\", \"x\" ++ \"\", \"\" ++ \"\"]" "answer" "[\"x\", \"x\", \"\"]";
          runtime "length of empty and nonempty lists"
            "answer = [length([]), length([{ n: 1 }, { n: 2 }])]" "answer" "[0, 2]";
          runtime "primitive passed to a user function"
            "call = (f, xs) -> f(xs), answer = call(length, [1, 2])" "answer" "2";
          runtime "primitive projected from a record"
            "r = { size: length }, answer = r.size([1, 2])" "answer" "2";
        ] );
      ( "list primitives",
        [
          runtime "fold receives accumulator then element in list order"
            "answer = fold([\"a\", \"b\", \"c\"], \"start:\", (acc, x) -> acc ++ x)"
            "answer" "\"start:abc\"";
          runtime "fold accumulator has a different type from its elements"
            "answer = fold(['a, 'b], \"\", (acc, x) -> acc ++ (case x { 'a -> \"A\", 'b -> \"B\" }))"
            "answer" "\"AB\"";
          runtime "fold empty list returns its initial value"
            "answer = fold([], \"seed\", (acc, x) -> \"called\")" "answer" "\"seed\"";
          runtime "fold callbacks retain their captures"
            "suffix = \"!\", append = (acc, x) -> acc ++ x ++ suffix, answer = fold([\"a\", \"b\"], \"\", append)"
            "answer" "\"a!b!\"";
          test "fold accepts a primitive callback" (fun () ->
            let num n = Eval.Num (Duetto.Num.of_string n) in
            check_value "3"
              (Eval.apply (Eval.Builtin Duetto.Builtins.Fold)
                 [ Eval.List [ num "1"; num "2" ]; num "0"; Eval.Builtin Duetto.Builtins.Add ]));
          runtime "map preserves element order"
            "answer = map([\"a\", \"b\"], x -> \"pre\" ++ x)" "answer" "[\"prea\", \"preb\"]";
          runtime "map changes element type"
            "answer = map(['a, 'b], x -> case x { 'a -> 1, 'b -> 2 })" "answer" "[1, 2]";
          runtime "map empty list"
            "answer = map([], x -> x + 1)" "answer" "[]";
          runtime "map accepts a primitive callback"
            "answer = map([[], [1, 2]], length)" "answer" "[0, 2]";
          runtime "map accepts a zero-parameter callback on unit values"
            "f = () -> \"unit\", answer = map([{}, {}], f)" "answer" "[\"unit\", \"unit\"]";
          runtime "closures produced by map retain distinct callback invocations"
            "records = map([1, 2], n -> { get: () -> n }), answer = map(records, r -> r.get())"
            "answer" "[1, 2]";
          runtime "nested map calls"
            "answer = map([[1, 2], []], xs -> map(xs, x -> x * 2))" "answer" "[[2, 4], []]";
          runtime "filter keeps whole records in order"
            "answer = filter([{ keep: 'true, n: 1 }, { keep: 'false, n: 2 }, { keep: 'true, n: 3 }], x -> x.keep)"
            "answer" "[{keep: 'true, n: 1}, {keep: 'true, n: 3}]";
          runtime "filter empty list"
            "answer = filter([], x -> 'true)" "answer" "[]";
          runtime "filter keeps every element"
            "answer = filter([1, 2], x -> 'true)" "answer" "[1, 2]";
          runtime "filter removes every element"
            "answer = filter([1, 2], x -> 'false)" "answer" "[]";
          runtime "filter can use its label argument as the predicate result"
            "answer = filter(['false, 'true, 'false, 'true], x -> x)" "answer" "['true, 'true]";
          runtime "filter callbacks retain their defining invocation"
            "make = keep -> x -> keep, yes = make('true), no = make('false), answer = [filter([1], yes), filter([2], no)]"
            "answer" "[[1], []]";
          runtime "filter accepts a zero-parameter predicate on unit values"
            "f = () -> 'true, answer = filter([{}], f)" "answer" "[{}]";
        ] );
      ( "label case",
        [
          runtime "case selects the matching label rather than the first branch"
            "answer = case 'b { 'a -> 1, 'b -> 2 }" "answer" "2";
          runtime "case evaluates its scrutinee"
            "pick = () -> 'right, answer = case pick() { 'left -> 1, 'right -> 2 }" "answer" "2";
          runtime "an unselected recursive branch is not evaluated"
            "loop = () -> 1 + loop(), choose = tag -> case tag { 'stop -> 2, 'go -> loop() }, answer = choose('stop)"
            "answer" "2";
          runtime "a selected branch initializes its block"
            "choose = tag -> case tag { 'left -> { text = \"L\", <<text }, 'right -> \"R\" }, answer = choose('left)"
            "answer" "\"L\"";
          runtime "an unselected block's initializers are not evaluated"
            "loop = () -> 1 + loop(), answer = case 'yes { 'yes -> 2, 'no -> { n = loop(), <<n } }"
            "answer" "2";
          runtime "closures returned by case retain the current invocation"
            "make = (tag, n) -> case tag { 'left -> () -> n, 'right -> () -> 0 }, a = make('left, 1), b = make('left, 2), answer = [a(), b()]"
            "answer" "[1, 2]";
          runtime "self recursion terminates through label transitions"
            "f = tag -> case tag { 'go -> f('stop), 'stop -> 2 }, answer = f('go)"
            "answer" "2";
          runtime "mutual recursion terminates through label transitions"
            "f = tag -> case tag { 'go -> g('go), 'stop -> 1 }, g = tag -> case tag { 'go -> f('stop), 'stop -> 2 }, answer = f('go)"
            "answer" "1";
        ] );
      ( "evaluation order",
        (* Checked sources, deliberately staged before their computed
           bindings are ready. The first premature read makes execution
           order observable without adding effects or native callbacks. *)
        [
          test "call callee is evaluated before arguments" (fun () ->
            let program = checked_program "id = x -> x,\nf = id,\nx = 1,\nanswer = f(x)" in
            let env = Eval.enter_scope program Eval.Env.empty program.core.bindings in
            internal_error "Eval: binding 'f#1' at :2:1 is read before initialization"
              (fun () -> Eval.expr program env (binding program "answer").value));
          test "arguments are evaluated left to right" (fun () ->
            let program = checked_program "f = (a, b) -> a,\nx = 1,\ny = 2,\nanswer = f(x, y)" in
            let env = Eval.enter_scope program Eval.Env.empty program.core.bindings in
            internal_error "Eval: binding 'x#1' at :2:1 is read before initialization"
              (fun () -> Eval.expr program env (binding program "answer").value));
          test "list items are evaluated left to right" (fun () ->
            let program = checked_program "x = 1,\ny = 2,\nanswer = [x, y]" in
            let env = Eval.enter_scope program Eval.Env.empty program.core.bindings in
            internal_error "Eval: binding 'x#0' at :1:1 is read before initialization"
              (fun () -> Eval.expr program env (binding program "answer").value));
        ]
        @ List.map
            (fun builtin ->
              test (Duetto.Builtins.to_string builtin ^ " calls callbacks left to right") (fun () ->
                let params = match builtin with Duetto.Builtins.Fold -> "(acc, tag)" | _ -> "tag" in
                let program = checked_program
                    ("read = " ^ params ^ " -> case tag { 'a -> x, 'b -> y },\nx = 'true,\ny = 'false")
                in
                let env = Eval.enter_scope program Eval.Env.empty program.core.bindings in
                let callback = Eval.Env.find env (binding program "read").var in
                let items = Eval.List [ Eval.Label "a"; Eval.Label "b" ] in
                let args = match builtin with
                  | Duetto.Builtins.Fold -> [ items; Eval.Label "true"; callback ]
                  | _ -> [ items; callback ]
                in
                internal_error "Eval: binding 'x#1' at :2:1 is read before initialization"
                  (fun () -> Eval.apply (Eval.Builtin builtin) args)))
            [ Duetto.Builtins.Fold; Duetto.Builtins.Map; Duetto.Builtins.Filter ] );
      ( "primitive and case invariants",
        [
          test "primitive argument mismatch is an internal error" (fun () ->
            internal_error "Eval: arguments do not match primitive '+'"
              (fun () -> Eval.apply (Eval.Builtin Duetto.Builtins.Add) [ Eval.Label "bad"; Eval.Label "bad" ]));
          test "a primitive without arguments still receives unit" (fun () ->
            internal_error "Eval: arguments do not match primitive 'neg'"
              (fun () -> Eval.apply (Eval.Builtin Duetto.Builtins.Neg) []));
          test "filter requires a boolean label" (fun () ->
            let program, instance = run "predicate = x -> 'maybe" in
            internal_error "Eval: filter predicate did not return 'true or 'false"
              (fun () -> Eval.apply (Eval.Builtin Duetto.Builtins.Filter)
                  [ Eval.List [ Eval.unit ]; lookup program instance "predicate" ]));
          test "case on a non-label is an internal error" (fun () ->
            let program, instance = run "choose = x -> case x { 'a -> 1 }" in
            internal_error "Eval: case at :1:15 has a non-label scrutinee"
              (fun () -> Eval.apply (lookup program instance "choose") [ Eval.unit ]));
          test "a missing case branch is an internal error" (fun () ->
            let program, instance = run "choose = x -> case x { 'a -> 1 }" in
            internal_error "Eval: case at :1:15 has no branch for 'b"
              (fun () -> Eval.apply (lookup program instance "choose") [ Eval.Label "b" ]));
        ] );
      ( "structural equality",
        [
          runtime "numbers compare by value"
            "answer = [1 == 1, 1 == 2]" "answer" "['true, 'false]";
          runtime "bottom uses wheel equality"
            "answer = (0 / 0) == (0 / 0)" "answer" "'true";
          runtime "strings compare by value"
            "answer = [\"same\" == \"same\", \"left\" == \"right\"]" "answer" "['true, 'false]";
          runtime "labels compare by value"
            "answer = ['a == 'a, 'a == 'b]" "answer" "['true, 'false]";
          runtime "list length, order and elements matter"
            "answer = [[] == [], [1, 2] == [1, 2], [1] == [1, 2], [1, 2] == [2, 1], [1, 2] == [1, 3]]"
            "answer" "['true, 'true, 'false, 'false, 'false]";
          runtime "record field order is irrelevant"
            "answer = { a: 1, b: \"s\" } == { b: \"s\", a: 1 }" "answer" "'true";
          runtime "record field values matter"
            "answer = { a: 1 } == { a: 2 }" "answer" "'false";
          runtime "empty records are equal" "answer = {} == {}" "answer" "'true";
          runtime "nested data compares recursively"
            "answer = [{ a: [1, 2], b: {} }] == [{ b: {}, a: [1, 2] }]" "answer" "'true";
          runtime "equality includes fields hidden by an open row"
            "same = (a, b) -> { id = a.id, <<a == b }, answer = [same({ id: 1, hidden: 2 }, { id: 1, hidden: 2 }), same({ id: 1, hidden: 2 }, { id: 1, hidden: 3 })]"
            "answer" "['true, 'false]";
          runtime "equality results can control a case"
            "choose = (a, b) -> case a == b { 'true -> \"same\", 'false -> \"different\" }, answer = [choose(1, 1), choose(1, 2)]"
            "answer" "[\"same\", \"different\"]";
          runtime "equality works inside a list callback"
            "answer = filter([1, 2, 1], x -> x == 1)" "answer" "[1, 1]";
          test "record field sets must match" (fun () ->
            let record fields = Eval.Record
                (List.fold_left (fun fields (name, value) -> Eval.Fields.add name value fields) Eval.Fields.empty fields)
            in
            Alcotest.(check bool) "extra field" false (Eval.equal Eval.unit (record [ "a", Eval.unit ]));
            Alcotest.(check bool) "different name" false
              (Eval.equal (record [ "a", Eval.unit ]) (record [ "b", Eval.unit ])));
          test "different runtime value kinds compare unequal" (fun () ->
            List.iter (fun (a, b) -> Alcotest.(check bool) "different kinds" false (Eval.equal a b))
              [ Eval.Label "true", Eval.String "true"; Eval.List [], Eval.unit;
                Eval.Num (Duetto.Num.of_string "1"), Eval.String "1" ]);
        ] );
      ( "function equality",
        [
          runtime "a closure equals itself" "f = x -> x, answer = f == f" "answer" "'true";
          runtime "identical lambda text at different sites is different"
            "f = x -> x, g = x -> x, answer = f == g" "answer" "'false";
          runtime "eta expansion changes identity"
            "f = x -> x, g = x -> f(x), answer = f == g" "answer" "'false";
          runtime "section 5.1: rebuilt adders"
            "adder = n -> x -> x + n, answer = [adder(1) == adder(1), adder(1) == adder(2)]"
            "answer" "['true, 'false]";
          runtime "section 5.1: captures reached through a sibling"
            "make = n -> { even = k -> case k == 0 { 'true -> 'true, 'false -> odd(k - 1) }, odd = k -> case k == n { 'true -> 'false, 'false -> even(k - 1) }, <<even }, answer = [make(1) == make(1), make(1) == make(2)]"
            "answer" "['true, 'false]";
          runtime "section 5.1: unrelated siblings do not affect identity"
            "make = n -> { id = x -> x, scale = y -> y * n, <<id }, answer = make(1) == make(2)"
            "answer" "'true";
          runtime "uncaptured locals in the same environment are ignored"
            "make = n -> { other = n, id = x -> x, <<id }, answer = make(1) == make(2)"
            "answer" "'true";
          runtime "mutually recursive closures compare without traversing their environments"
            "f = x -> g(x), g = x -> f(x), answer = [f == f, g == g, f == g]"
            "answer" "['true, 'true, 'false]";
          runtime "captures are read after computed initialization"
            "f = () -> later, later = 1, answer = f == f" "answer" "'true";
          runtime "captured records compare structurally"
            "make = r -> () -> r, answer = [make({ a: 1, b: 2 }) == make({ b: 2, a: 1 }), make({ a: 1, b: 2 }) == make({ b: 3, a: 1 })]"
            "answer" "['true, 'false]";
          runtime "captured functions compare recursively"
            "wrap = f -> x -> f(x), id = x -> x, other = x -> x, answer = [wrap(id) == wrap(id), wrap(id) == wrap(other)]"
            "answer" "['true, 'false]";
          runtime "every capture contributes to identity"
            "make = (a, b) -> () -> [a, b], answer = [make(1, 2) == make(1, 2), make(1, 2) == make(1, 3), make(1, 2) == make(2, 1)]"
            "answer" "['true, 'false, 'false]";
          runtime "captured functions include their own captures"
            "wrap = f -> () -> f(), make = n -> () -> n, answer = [wrap(make(1)) == wrap(make(1)), wrap(make(1)) == wrap(make(2))]"
            "answer" "['true, 'false]";
          runtime "lists of closures compare by function identity"
            "make = n -> () -> n, answer = [[make(1), make(2)] == [make(1), make(2)], [make(1), make(2)] == [make(2), make(1)]]"
            "answer" "['true, 'false]";
          runtime "records of closures compare by function identity"
            "make = n -> { get: () -> n }, answer = [make(1) == make(1), make(1) == make(2)]"
            "answer" "['true, 'false]";
          runtime "primitive identity survives aliases"
            "alias = length, answer = length == alias" "answer" "'true";
          runtime "a primitive differs from a wrapper lambda"
            "wrapper = xs -> length(xs), answer = length == wrapper" "answer" "'false";
          test "different primitives compare unequal" (fun () ->
            Alcotest.(check bool) "primitive identifiers" false
              (Eval.equal (Eval.Builtin Duetto.Builtins.Add) (Eval.Builtin Duetto.Builtins.Sub)));
          test "function identity is independent of file initialization allocation" (fun () ->
            let program = checked_program "n = 1, get = () -> n" in
            let a = Eval.file program and b = Eval.file program in
            Alcotest.(check bool) "rebuilt closures" true
              (Eval.equal (lookup program a "get") (lookup program b "get")));
          test "function identity is independent of preparation allocation" (fun () ->
            let source = "n = 1, get = () -> n" in
            let a_program, a = run source and b_program, b = run source in
            Alcotest.(check bool) "replayed source" true
              (Eval.equal (lookup a_program a "get") (lookup b_program b "get")));
          test "filenames distinguish sites with the same coordinates" (fun () ->
            let a = Eval.file (checked_program ~filename:"a.duetto" "f = x -> x") in
            let b = Eval.file (checked_program ~filename:"b.duetto" "f = x -> x") in
            let closure (instance : Eval.instance) = match Eval.Vars.bindings instance.env with
              | [ _, slot ] -> Eval.Env.read slot
              | _ -> Alcotest.fail "expected one file binding"
            in
            Alcotest.(check bool) "different files" false (Eval.equal (closure a) (closure b)));
          test "equality reads designated captures rather than short-circuiting on allocation" (fun () ->
            let program = checked_program "f = () -> x,\nx = 1" in
            let env = Eval.enter_scope program Eval.Env.empty program.core.bindings in
            let f = Eval.Env.find env (binding program "f").var in
            internal_error "Eval: binding 'x#1' at :2:1 is read before initialization"
              (fun () -> Eval.equal f f);
            Eval.initialize_binding program env (binding program "x");
            Alcotest.(check bool) "initialized capture" true (Eval.equal f f));
        ] );
      ( "opaque equality",
        [
          test "namespace and member both determine identity" (fun () ->
            let opaque namespace member = Eval.Opaque { namespace; member } in
            Alcotest.(check bool) "same token" true (Eval.equal (opaque 1 2) (opaque 1 2));
            Alcotest.(check bool) "different member" false (Eval.equal (opaque 1 2) (opaque 1 3));
            Alcotest.(check bool) "different namespace" false (Eval.equal (opaque 1 2) (opaque 2 2)));
          test "polymorphic equality handles token collisions" (fun () ->
            let program, instance = run "same = (a, b) -> a == b" in
            let same = lookup program instance "same" in
            let opaque member = Eval.Opaque { namespace = 1; member } in
            check_value "'true" (Eval.apply same [ opaque 0; opaque 0 ]);
            check_value "'false" (Eval.apply same [ opaque 0; opaque 1 ]));
          test "opaque values participate in closure identity" (fun () ->
            let program, instance = run "make = x -> () -> x" in
            let make = lookup program instance "make" in
            let closure member = Eval.apply make [ Eval.Opaque { namespace = 1; member } ] in
            Alcotest.(check bool) "same abstract capture" true (Eval.equal (closure 0) (closure 0));
            Alcotest.(check bool) "different abstract capture" false (Eval.equal (closure 0) (closure 1)));
        ] );
      ( "equality evaluation order",
        [
          test "equality evaluates its left operand first" (fun () ->
            let program = checked_program "x = 1,\ny = 2,\nanswer = x == y" in
            let env = Eval.enter_scope program Eval.Env.empty program.core.bindings in
            internal_error "Eval: binding 'x#0' at :1:1 is read before initialization"
              (fun () -> Eval.expr program env (binding program "answer").value));
          test "equality evaluates its right operand" (fun () ->
            let program = checked_program "x = 1,\ny = 2,\nanswer = x == y" in
            let env = Eval.enter_scope program Eval.Env.empty program.core.bindings in
            Eval.initialize_binding program env (binding program "x");
            internal_error "Eval: binding 'y#1' at :2:1 is read before initialization"
              (fun () -> Eval.expr program env (binding program "answer").value));
        ] );
      ( "stack diagnostics",
        [
          test "file initialization identifies the overflowing initializer" (fun () ->
            let core = lower ~filename:"stack.duetto" "loop = () -> 1 + loop(),\nanswer = loop()" in
            ignore (Duetto.Check.file core);
            let program = Eval.prepare core in
            stack_error "Evaluation at stack.duetto:2:10 ran out of stack" (fun () -> Eval.file program));
          test "expression evaluation identifies its entry expression" (fun () ->
            let core = lower ~filename:"stack.duetto" "loop = () -> 1 + loop(),\nprobe = () -> loop()" in
            ignore (Duetto.Check.file core);
            let program = Eval.prepare core in
            let instance = Eval.file program in
            match (binding program "probe").value.node with
            | Core.Lambda (_, body) ->
                stack_error "Evaluation at stack.duetto:2:15 ran out of stack"
                  (fun () -> Eval.expr program instance.env body)
            | _ -> Alcotest.fail "expected a probe lambda");
          test "direct closure application identifies the lambda site" (fun () ->
            let core = lower ~filename:"stack.duetto" "loop = () -> 1 + loop(), id = x -> x" in
            ignore (Duetto.Check.file core);
            let program = Eval.prepare core in
            let instance = Eval.file program in
            stack_error "Evaluation at stack.duetto:1:8 ran out of stack"
              (fun () -> Eval.apply (lookup program instance "loop") []);
            check_value "2" (Eval.apply (lookup program instance "id") [ Eval.Num (Duetto.Num.of_string "2") ]));
          test "primitive callbacks report a caller-supplied source position" (fun () ->
            let program, instance = run "loop = x -> 1 + loop(x)" in
            let at = { Duetto.Position.filename = "caller.duetto"; line = 3; column = 5 } in
            stack_error "Evaluation at caller.duetto:3:5 ran out of stack"
              (fun () -> Eval.apply ~at (Eval.Builtin Duetto.Builtins.Map)
                  [ Eval.List [ Eval.unit ]; lookup program instance "loop" ]));
          test "direct primitive calls may have no source expression" (fun () ->
            let program, instance = run "loop = x -> 1 + loop(x)" in
            stack_error "Evaluation ran out of stack"
              (fun () -> Eval.apply (Eval.Builtin Duetto.Builtins.Map)
                  [ Eval.List [ Eval.unit ]; lookup program instance "loop" ]));
          test "direct equality reports exhaustion with the supplied context" (fun () ->
            (* Cyclic, so the comparison overflows any stack size: Gc's
               stack_limit does not bound native code in OCaml 4.14. *)
            let rec a = Eval.List [ a ] in
            let at = { Duetto.Position.filename = "compare.duetto"; line = 2; column = 3 } in
            stack_error "Evaluation at compare.duetto:2:3 ran out of stack" (fun () -> Eval.equal ~at a a));
          test "entry guards preserve tail recursion" (fun () ->
            let program, instance = run
                "count = n -> case n == 0 { 'true -> 0, 'false -> count(n - 1) }"
            in
            with_small_stack (fun () ->
              check_value "0" (Eval.apply (lookup program instance "count") [ Eval.Num (Duetto.Num.of_string "10000") ])));
        ] );
      ( "examples",
        match examples with
        | [] -> [ test "invoice fixture supplied" (fun () -> Alcotest.fail "no invoice fixture was passed") ]
        | paths -> List.map invoice paths );
    ]
