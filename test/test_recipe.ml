open Duetto

let test name f = Alcotest.test_case name `Quick f
let equal name expected actual = Alcotest.(check bool) name true (expected = actual)
let num n = Eval.Num (Num.of_ints n 1)
let function_ty = Scheme.Function ([Scheme.Num], Scheme.Num)
let concrete ty = match Recipe.Type.of_scheme ty with
  | Some ty -> ty | None -> Alcotest.fail "expected a concrete type"
let finished batch = match Recipe.finish batch with
  | Ok batch -> batch | Error _ -> Alcotest.fail "expected a completed batch"
let invalid f = match f () with
  | _ -> Alcotest.fail "expected a caller error"
  | exception Invalid_argument _ -> ()

type fixture = { program : Eval.program; instance : Eval.instance; specs : Spec.checked list }
let prepare ?(filename = "recipes.duetto") source =
  try
  let lexbuf = Lexing.from_string source in
  Lexing.set_filename lexbuf filename;
  let core = fst (Lower.file (Parse.parse lexbuf)) in
  let checked = Check.file core in
  let program = Eval.prepare core in
  { program; instance = Eval.file program; specs = checked.specs }
  with Diagnostic.Error error -> Alcotest.fail (Diagnostic.string_of_error error)
let binding (spec : Spec.checked) name =
  fst (List.find (fun ((v : Core.var), _) -> v.name = name) spec.bindings)
let input spec name value =
  let request = List.find (fun (r : Spec.request) -> r.binding.name = name) spec.Spec.requests in
  { Recipe.binding = request.binding; ty = request.ty; value }

(* Evaluate one already checked case with explicit inputs. These tests use
   the evaluator directly; source recipe scheduling remains disabled. *)
let evaluate fixture (spec : Spec.checked) supplied =
  let bindings = List.filter_map (function
    | Core.Let (var, value) -> Some { Core.var; value; is_field = false }
    | _ -> None) spec.core.entries in
  let env = Eval.Env.allocate fixture.instance.env (List.map fst spec.bindings) in
  Eval.install_lambdas fixture.program env bindings;
  List.iter (function
    | Core.Let (var, value) ->
        Eval.initialize_binding fixture.program env { Core.var; value; is_field = false }
    | Core.Some_value (var, _, _) | Core.Every_value (var, _, _, _) ->
        Eval.Env.initialize env var (List.assoc var.name supplied)
    | Core.Ensure (expr, _) ->
        equal "fixture ensure" (Eval.Label "true") (Eval.expr fixture.program env expr)) spec.core.entries;
  fun name -> Eval.Env.find env (binding spec name)

let source = {|make: n -> x -> x + n,
other: n -> x -> x + n,
wrap: f -> x -> f(x),
keep: secret -> x -> { ignored = secret, <<x + 1 },
consume: f -> { n = f(0), <<x -> x + n },
spec producer {
  n = some(Num), secret = some(?A), row = some({ ..?R }),
  add = make(n), again = make(n), different = other(n),
  box = { cache: [n], run: add },
  stub = x -> x + 1, wrapped = wrap(stub), nested = wrap(wrap(stub)),
  hidden = keep({ funcs: [stub] }), escaped = consume(stub),
  unused = { ignored = stub, <<make(n) },
  opaque = keep(secret), hidden_opaque = keep(row),
  ensure add(1) == n + 1, ensure escaped(2) == 3,
  ensure different(1) == n + 1, ensure wrapped(2) == 3, ensure opaque(0) == 1
},
spec consumer { f = some((Num) -> Num), copied = f },
spec identity { f = make(0), ensure f(1) == 1 },
spec independent { f = some((Num) -> Num), copied = make(0), ensure copied(1) == 1 }
|}

let producer_case ?(n = 1) fixture =
  let spec = List.hd fixture.specs in
  let secret = Eval.Opaque { namespace = 7; member = 1 } in
  let row = Eval.Record (Eval.Fields.singleton "hidden" secret) in
  let value = evaluate fixture spec ["n", num n; "secret", secret; "row", row] in
  spec, value, [input spec "n" (num n); input spec "secret" secret; input spec "row" row]

let begin_batch ?(snapshot = Recipe.empty) ?(instantiation = Recipe.no_inputs) ?(cases = 1) spec =
  Recipe.begin_batch ~snapshot ~spec ~instantiation ~case_count:cases
let passing ?snapshot ?instantiation spec inputs values =
  let batch, rejected = Recipe.pass_case (begin_batch ?snapshot ?instantiation spec) ~inputs ~values in
  equal "no exclusions" [] rejected;
  finished batch
let one catalogue = match Recipe.entries catalogue with
  | [entry] -> entry | _ -> Alcotest.fail "expected one catalogue entry"

let fn params result = Scheme.Function (params, result)
let record fields = Scheme.Record (fields, Scheme.Closed)
let labels labels = Scheme.Labels labels

(* A catalogue whose entry IDs are the positions of [types], with distinct
   production-only values. *)
let catalogue = function
  | [] -> Recipe.empty
  | types ->
      let names = List.mapi (fun i _ -> "e" ^ string_of_int i) types in
      let fixture = prepare ("spec seed { "
        ^ String.concat ", " (List.map (fun name -> name ^ " = length") names) ^ " }") in
      let spec = List.hd fixture.specs in
      let values = List.mapi (fun i ty ->
        binding spec (List.nth names i), ty, Eval.List [Eval.Builtin Builtins.Length; num i]) types in
      fst (Recipe.commit Recipe.empty [passing spec [] values])

let checked source = List.hd (prepare source).specs
let plans snapshot spec = match Recipe.plan snapshot spec with
  | Recipe.Plans plans -> plans
  | Recipe.Missing _ | Recipe.Incompatible _ -> Alcotest.fail "expected plans"
let draws (plan : Recipe.plan) =
  List.map (fun (draw : Recipe.draw) -> draw.binding.name, (draw.recipe :> int)) plan.instantiation.draws
let all_draws snapshot spec = List.map draws (plans snapshot spec)
let generated (plan : Recipe.plan) =
  List.map (fun ((request : Spec.request), ty) -> request.binding.name, ty) plan.generated
let type_id (spec : Spec.checked) name =
  fst (List.find (fun (_, n) -> n = name) spec.core.type_var_names)
let outcome = function
  | Recipe.Plans _ -> "plans"
  | Recipe.Missing requests ->
      "missing " ^ String.concat " " (List.map (fun (r : Spec.request) -> r.binding.name) requests)
  | Recipe.Incompatible obstacles ->
      let show ty = Scheme.to_string (Scheme.of_ty ty) in
      String.concat "; " ("incompatible" :: List.map (function
        | Recipe.Unfilled { request; ty } -> "unfilled " ^ request.binding.name ^ ": " ^ show ty
        | Recipe.Emptied { request; ty } -> "emptied " ^ request.binding.name ^ ": " ^ show ty
        | Recipe.Undetermined request -> "undetermined " ^ request.binding.name) obstacles)
let ordering_spec = {|spec laws {
  ord = some({ compare: (?A, A) -> Num }), eq = some({ same: (A, A) -> Num }), x = some(A)
}|}
let compare_ty a = record ["compare", fn [a; a] Scheme.Num]
let same_ty a = record ["same", fn [a; a] Scheme.Num]
let ordering_types = [
  compare_ty Scheme.Num;
  record ["compare", fn [Scheme.Num; Scheme.String] Scheme.Num];
  same_ty Scheme.String;
  same_ty Scheme.Num;
  compare_ty Scheme.String;
]

let () = Alcotest.run "recipes" [
  "concrete types", [
    test "canonical fields and labels recurse through containers and functions" (fun () ->
      let a = Scheme.Record (["z", Scheme.Labels ["b"; "a"; "a"];
                             "f", Scheme.List (Scheme.Function ([], Scheme.Num))], Scheme.Closed) in
      let b = Scheme.Record (["f", Scheme.List (Scheme.Function ([Scheme.Record ([], Scheme.Closed)], Scheme.Num));
                             "z", Scheme.Labels ["a"; "b"]], Scheme.Closed) in
      equal "canonical identity" 0 (Recipe.Type.compare (concrete a) (concrete b));
      equal "function-carrying" true (Recipe.Type.contains_function (concrete a)));
    test "open rows and variables are not concrete, even in function positions" (fun () ->
      List.iter (fun ty -> equal "not concrete" None (Recipe.Type.of_scheme ty))
        [Scheme.Var 0; Scheme.List (Scheme.Var 1); Scheme.Record ([], Scheme.Row_var 2);
         Scheme.Function ([Scheme.Var 3], Scheme.Num);
         Scheme.Function ([Scheme.Num], Scheme.Record ([], Scheme.Row_var 4))]);
    test "compatibility is distinct from typed identity" (fun () ->
      let a = concrete (Scheme.Function ([Scheme.Num], Scheme.Labels ["a"])) in
      let b = concrete (Scheme.Function ([Scheme.Num], Scheme.Labels ["a"; "b"])) in
      equal "different concrete types" false (Recipe.Type.compare a b = 0);
      equal "Never is concrete" (Some (concrete Scheme.Never)) (Recipe.Type.of_scheme Scheme.Never));
    test "aliases have no catalogue identity" (fun () ->
      let fixture = prepare "F(A): (A) -> Num, G(A): F(A), spec aliases { f = some(F(Num)), g = some(G(Num)) }" in
      let requests = (List.hd fixture.specs).requests in
      equal "expanded aliases" 0 (Recipe.Type.compare
        (concrete (List.nth requests 0).ty) (concrete (List.nth requests 1).ty)));
  ];
  "production behavior", [
    test "production functions and spec-assembled containers are eligible" (fun () ->
      let fixture = prepare source in
      let _, value, _ = producer_case fixture in
      List.iter (fun name -> equal name (Ok ()) (Recipe.behavior (value name)))
        ["add"; "again"; "different"; "box"; "escaped"; "unused"];
      equal "builtin" (Ok ()) (Recipe.behavior (Eval.Builtin Builtins.Length)));
    test "spec lambdas infect wrappers and captures transitively" (fun () ->
      let fixture = prepare source in
      let _, value, _ = producer_case fixture in
      let site = match value "stub" with Eval.Closure c -> c.site | _ -> assert false in
      List.iter (fun name -> equal name (Error (Recipe.Spec_closure site)) (Recipe.behavior (value name)))
        ["stub"; "wrapped"; "nested"; "hidden"]);
    test "opaque captures are excluded even when the exposed type is concrete" (fun () ->
      let fixture = prepare source in
      let spec, value, inputs = producer_case fixture in
      let _, rejected = Recipe.pass_case (begin_batch spec) ~inputs
          ~values:(List.map (fun name -> binding spec name, function_ty, value name) ["opaque"; "hidden_opaque"]) in
      equal "opaque exclusions" [Recipe.Opaque_value; Recipe.Opaque_value] (List.map snd rejected));
    test "all reachable data is checked, including hidden record/list contents" (fun () ->
      let opaque = Eval.Opaque { namespace = 3; member = 0 } in
      let value = Eval.Record (Eval.Fields.of_seq (List.to_seq
          ["run", Eval.Builtin Builtins.Length; "data", Eval.List [Eval.List [opaque]]])) in
      equal "nested token" (Error Recipe.Opaque_value) (Recipe.behavior value));
    test "recursive production groups do not traverse lexical cycles" (fun () ->
      let fixture = prepare {|make: n -> {
  even = x -> case x == 0 { 'true -> n, 'false -> odd(x - 1) },
  odd = x -> even(x - 1), <<even
}, spec recursion { f = make(1), ensure f(2) == 1 }|} in
      let spec = List.hd fixture.specs in
      equal "recursive group" (Ok ()) (Recipe.behavior ((evaluate fixture spec []) "f")));
    test "closure provenance follows its originating program" (fun () ->
      let fixture = prepare source in
      let _, value, _ = producer_case fixture in
      let other = prepare ~filename:"wrapper.duetto"
          "wrap: f -> x -> f(x), spec sample { f = wrap(x -> x + 1), ensure f(0) == 1 }" in
      let wrap = List.find (fun (b : Core.binding) -> b.var.name = "wrap") other.program.core.bindings in
      let wrap = Eval.Env.find other.instance.env wrap.var in
      equal "cross-program production capture" (Ok ()) (Recipe.behavior (Eval.apply wrap [value "add"]));
      match Recipe.behavior (Eval.apply wrap [value "stub"]) with
      | Error (Recipe.Spec_closure site) -> equal "original file" "recipes.duetto" site.filename
      | _ -> Alcotest.fail "lost spec provenance across programs");
  ];
  "admission", [
    test "all cases must pass, and staging never changes a snapshot" (fun () ->
      let fixture = prepare source in
      let spec, value, inputs = producer_case fixture in
      let batch = begin_batch ~cases:2 spec in
      let batch, _ = Recipe.pass_case batch ~inputs ~values:[binding spec "add", function_ty, value "add"] in
      equal "incomplete" (Error (Recipe.Incomplete {completed = 1; required = 2})) (Recipe.finish batch);
      equal "empty snapshot" [] (Recipe.entries Recipe.empty);
      let batch, _ = Recipe.pass_case batch ~inputs ~values:[binding spec "add", function_ty, value "add"] in
      let catalogue, changes = Recipe.commit Recipe.empty [finished batch] in
      let entry = one catalogue in
      equal "one distinct typed value" [entry.id] changes.added;
      equal "origins for both cases" [1; 2] (List.map (fun (o : Recipe.origin) -> o.case_number) entry.origins));
    test "failure discards earlier cases and does not retract other batches" (fun () ->
      let fixture = prepare source in
      let spec, value, inputs = producer_case fixture in
      let values = [binding spec "add", function_ty, value "add"] in
      let successful = passing spec inputs values in
      let catalogue, _ = Recipe.commit Recipe.empty [successful] in
      let staged, _ = Recipe.pass_case (begin_batch ~cases:100 spec) ~inputs ~values in
      let failed = Recipe.fail staged in
      equal "aborted" (Error Recipe.Failed) (Recipe.finish failed);
      invalid (fun () -> Recipe.pass_case failed ~inputs ~values);
      equal "existing admission retained" 1 (List.length (Recipe.entries catalogue)));
    test "retains every distinct value from a 100-case producer batch" (fun () ->
      let fixture = prepare source in
      let spec = List.hd fixture.specs in
      let batch = ref (begin_batch ~cases:100 spec) in
      for n = 0 to 99 do
        let _, value, inputs = producer_case ~n fixture in
        let next, rejected = Recipe.pass_case !batch ~inputs
            ~values:[binding spec "add", function_ty, value "add"] in
        equal "eligible" [] rejected;
        batch := next
      done;
      let catalogue, changes = Recipe.commit Recipe.empty [finished !batch] in
      equal "100 entries" 100 (List.length (Recipe.entries catalogue));
      equal "100 additions" 100 (List.length changes.added));
    test "eligible types are concrete and function-carrying; unnamed values are ignored" (fun () ->
      let fixture = prepare source in
      let spec, value, inputs = producer_case fixture in
      let batch, rejected = Recipe.pass_case (begin_batch spec) ~inputs ~values:
          [binding spec "add", Scheme.Function ([Scheme.Var 0], Scheme.Var 0), value "add";
           binding spec "n", Scheme.Num, value "n";
           binding spec "box", Scheme.Record (["run", function_ty], Scheme.Row_var 0), value "box"] in
      equal "exclusions" [Recipe.Function_free_type; Recipe.Non_concrete_type; Recipe.Non_concrete_type]
        (List.map snd rejected);
      let catalogue, _ = Recipe.commit Recipe.empty [finished batch] in
      equal "no accidental discovery of other functions" [] (Recipe.entries catalogue));
    test "a typed empty container is function-carrying without a closure instance" (fun () ->
      let fixture = prepare "spec empty { fs = [length] }" in
      let spec = List.hd fixture.specs in
      (* The storage boundary accepts a checked, concretely typed value from
         its caller, whatever binding produced it. *)
      let ready = passing spec [] [binding spec "fs", Scheme.List function_ty, Eval.List []] in
      let catalogue, _ = Recipe.commit Recipe.empty [ready] in
      equal "retained empty list" true (Eval.equal (one catalogue).value (Eval.List [])));
    test "foreign and repeated bindings and invalid lifecycle calls are rejected" (fun () ->
      let fixture = prepare source in
      let spec, value, inputs = producer_case fixture in
      let candidate = binding spec "add", function_ty, value "add" in
      invalid (fun () -> begin_batch ~cases:0 spec);
      invalid (fun () -> Recipe.pass_case (begin_batch spec) ~inputs ~values:[candidate; candidate]);
      let foreign = (List.hd fixture.program.core.bindings).var in
      invalid (fun () -> Recipe.pass_case (begin_batch spec) ~inputs ~values:[foreign, function_ty, value "add"]);
      let complete, _ = Recipe.pass_case (begin_batch spec) ~inputs ~values:[candidate] in
      invalid (fun () -> Recipe.pass_case complete ~inputs ~values:[candidate]));
  ];
  "identity and provenance", [
    test "same-site equal captures merge; different sites and captures stay distinct" (fun () ->
      let fixture = prepare source in
      let spec, value, inputs = producer_case fixture in
      let ready = passing spec inputs (List.map (fun name -> binding spec name, function_ty, value name)
          ["different"; "again"; "add"]) in
      let catalogue, changes = Recipe.commit Recipe.empty [ready] in
      let entries = Recipe.entries catalogue in
      equal "two sites" 2 (List.length entries);
      equal "two additions" 2 (List.length changes.added);
      let first = List.hd entries in
      equal "source binding order" ["add"; "again"]
        (List.map (fun (o : Recipe.origin) -> o.binding.name) first.origins);
      equal "reuses first value" true (first.value == value "add");
      let catalogue, changes = Recipe.commit catalogue [ready] in
      equal "recommit additions" [] changes.added;
      equal "recommit origins" [] changes.origins_added;
      equal "no duplicate origins" 2 (List.length (List.hd (Recipe.entries catalogue)).origins));
    test "equal values at different concrete types remain separate" (fun () ->
      let fixture = prepare "spec lengths { narrow = length, broad = length }" in
      let spec = List.hd fixture.specs in
      let ty labels = Scheme.Function ([Scheme.List (Scheme.Labels labels)], Scheme.Num) in
      let ready = passing spec []
          [binding spec "narrow", ty ["a"], Eval.Builtin Builtins.Length;
           binding spec "broad", ty ["a"; "b"], Eval.Builtin Builtins.Length] in
      let catalogue, _ = Recipe.commit Recipe.empty [ready] in
      equal "two typed values" 2 (List.length (Recipe.entries catalogue)));
    test "canonical record types and structural values deduplicate together" (fun () ->
      let fixture = prepare "spec records { a = { f: length, tag: 'a }, b = { tag: 'a, f: length } }" in
      let spec = List.hd fixture.specs in
      let value = evaluate fixture spec [] in
      let f = Scheme.Function ([Scheme.List Scheme.Num], Scheme.Num) in
      let ready = passing spec []
          [binding spec "a", Scheme.Record (["f", f; "tag", Scheme.Labels ["b"; "a"]], Scheme.Closed), value "a";
           binding spec "b", Scheme.Record (["tag", Scheme.Labels ["a"; "b"]; "f", f], Scheme.Closed), value "b"] in
      let catalogue, _ = Recipe.commit Recipe.empty [ready] in
      equal "two origins" 2 (List.length (one catalogue).origins));
    test "provenance retains producer, binding, case, substitutions, and generated inputs" (fun () ->
      let fixture = prepare {|spec seeds {
  first = length, second = length, record = { f: length, a: 1, z: "s" },
  ensure first([1]) == 1, ensure second(["s"]) == 1, ensure record.f([1]) == 1
}, spec consumer {
  first = some((?A) -> Num), second = some((?B) -> Num),
  record = some({ f: (A) -> Num, ..?R }), x = some(A), y = some(B), copied = first
}|} in
      let seed = List.hd fixture.specs in
      let value = evaluate fixture seed [] in
      let a = Scheme.List Scheme.Num and b = Scheme.List Scheme.String in
      let fn ty = Scheme.Function ([ty], Scheme.Num) in
      let record_ty = Scheme.Record (["f", fn a; "a", Scheme.Num; "z", Scheme.String], Scheme.Closed) in
      let ready = passing seed [] [binding seed "first", fn a, value "first";
        binding seed "second", fn b, value "second"; binding seed "record", record_ty, value "record"] in
      let snapshot, _ = Recipe.commit Recipe.empty [ready] in
      let spec = List.nth fixture.specs 1 in
      let find name = List.find (fun (e : Recipe.entry) ->
        (List.hd e.origins).binding.name = name) (Recipe.entries snapshot) in
      let ids = spec.core.type_var_names in
      let a_id = fst (List.find (fun (_, name) -> name = "A") ids) in
      let b_id = fst (List.find (fun (_, name) -> name = "B") ids) in
      let r_id = fst (List.hd spec.core.row_var_names) in
      let instantiation = {
        Recipe.types = [b_id, concrete b; a_id, concrete a];
        rows = [r_id, ["z", concrete Scheme.String; "a", concrete Scheme.Num]];
        draws = List.map (fun name -> { Recipe.binding = binding spec name; recipe = (find name).id })
          ["record"; "second"; "first"] } in
      let x = Eval.List [num 1] and y = Eval.List [Eval.String "s"] in
      let value = evaluate fixture spec
          ["first", (find "first").value; "second", (find "second").value;
           "record", (find "record").value; "x", x; "y", y] in
      let inputs = [{ Recipe.binding = binding spec "x"; ty = a; value = x };
                    { Recipe.binding = binding spec "y"; ty = b; value = y }] in
      let ready = passing ~snapshot ~instantiation spec inputs [binding spec "copied", fn a, value "copied"] in
      let catalogue, _ = Recipe.commit snapshot [ready] in
      let entry = Option.get (Recipe.find catalogue (find "first").id) in
      let origin = List.nth entry.origins 1 in
      equal "producer" (spec.index, spec.core.title, spec.core.loc)
        (origin.producer.index, origin.producer.title, origin.producer.loc);
      equal "binding" (binding spec "copied") origin.binding;
      equal "case" 1 origin.case_number;
      equal "canonical type IDs" [a_id; b_id] (List.map fst origin.instantiation.types);
      equal "canonical row fields" ["a"; "z"] (List.map fst (snd (List.hd origin.instantiation.rows)));
      equal "input order" ["x"; "y"]
        (List.map (fun (input : Recipe.input) -> input.binding.name) origin.generated_inputs);
      List.iter2 (fun (expected : Recipe.input) (actual : Recipe.input) ->
        equal "input type" expected.ty actual.ty;
        equal "input value" true (Eval.equal expected.value actual.value)) inputs origin.generated_inputs);
    test "drawing and rebinding preserves identity and old snapshots" (fun () ->
      let fixture = prepare source in
      let producer, value, inputs = producer_case fixture in
      let ready = passing producer inputs [binding producer "add", function_ty, value "add"] in
      let snapshot, _ = Recipe.commit Recipe.empty [ready] in
      let original = one snapshot in
      let consumer = List.nth fixture.specs 1 in
      let draw = { Recipe.binding = binding consumer "f"; recipe = original.id } in
      let instantiation = { Recipe.no_inputs with draws = [draw] } in
      invalid (fun () -> begin_batch ~instantiation consumer);
      let value = evaluate fixture consumer ["f", original.value] in
      let ready = passing ~snapshot ~instantiation consumer []
          [binding consumer "copied", function_ty, value "copied"] in
      invalid (fun () -> Recipe.commit Recipe.empty [ready]);
      let catalogue, changes = Recipe.commit snapshot [ready] in
      let entry = one catalogue in
      equal "same ID" original.id entry.id;
      equal "same retained value" true (original.value == entry.value);
      equal "no new recipe" [] changes.added;
      equal "origin update only" [entry.id] changes.origins_added;
      equal "snapshot origins unchanged" 1 (List.length (one snapshot).origins);
      equal "two origins" 2 (List.length entry.origins);
      let origin = List.nth entry.origins 1 in
      equal "actual dependency including self-reference" [draw] origin.instantiation.draws);
    test "separate instantiations and producer specs retain independent origins" (fun () ->
      let fixture = prepare source in
      let spec, value, inputs = producer_case ~n:0 fixture in
      let first, _ = Recipe.pass_case (begin_batch ~cases:2 spec) ~inputs
          ~values:[binding spec "add", function_ty, value "add"] in
      let _, value, inputs = producer_case ~n:1 fixture in
      let first, _ = Recipe.pass_case first ~inputs ~values:[binding spec "add", function_ty, value "add"] in
      let snapshot, _ = Recipe.commit Recipe.empty [finished first] in
      let consumer = List.nth fixture.specs 3 in
      let batches = List.map (fun (entry : Recipe.entry) ->
        let value = evaluate fixture consumer ["f", entry.value] in
        let instantiation = { Recipe.no_inputs with
          draws = [{ Recipe.binding = binding consumer "f"; recipe = entry.id }] } in
        passing ~snapshot ~instantiation consumer []
          [binding consumer "copied", function_ty, value "copied"]) (Recipe.entries snapshot) in
      let other = List.nth fixture.specs 2 in
      let value = evaluate fixture other [] in
      let third = passing other [] [binding other "f", function_ty, value "f"] in
      let catalogue, _ = Recipe.commit snapshot (batches @ [third]) in
      equal "four independent origins" 4 (List.length (List.hd (Recipe.entries catalogue)).origins));
  ];
  "matching", [
    test "label sets and Never follow polarity" (fun () ->
      let spec = checked "In: 'a | 'b, Out: 'x | 'y, spec c { f = some((In) -> Out) }" in
      let snapshot = catalogue [
        fn [labels ["a"; "b"; "c"]] (labels ["x"]);
        fn [labels ["a"]] (labels ["x"]);
        fn [labels ["a"; "b"]] (labels ["x"; "y"; "z"]);
        fn [Scheme.Never] (labels ["x"]);
        fn [labels ["a"; "b"]] Scheme.Never;
      ] in
      equal "wider parameters, narrower or Never results" [["f", 0]; ["f", 4]] (all_draws snapshot spec);
      let spec = checked "spec c { f = some((Never) -> Num) }" in
      let snapshot = catalogue [fn [Scheme.String] Scheme.Num; fn [Scheme.Num] Scheme.String] in
      equal "a Never parameter accepts any entry parameter" [["f", 0]] (all_draws snapshot spec));
    test "records are exact without a row" (fun () ->
      let spec = checked "spec c { r = some({ run: (Num) -> Num }) }" in
      let run = fn [Scheme.Num] Scheme.Num in
      let snapshot = catalogue [record ["run", run; "extra", Scheme.Num]; record ["run", run]] in
      equal "exact field set" [["r", 1]] (all_draws snapshot spec));
    test "repeated variables bind exactly, across requests" (fun () ->
      let spec = checked ordering_spec in
      let ps = plans (catalogue ordering_types) spec in
      equal "consistent combinations" [["ord", 0; "eq", 3]; ["ord", 4; "eq", 2]] (List.map draws ps);
      let a = type_id spec "A" in
      equal "type arguments" [[a, Scheme.Num]; [a, Scheme.String]]
        (List.map (fun (p : Recipe.plan) -> List.map (fun (id, ty) -> id, Recipe.Type.to_scheme ty)
          p.instantiation.types) ps);
      equal "anchored some" [["x", Scheme.Num]; ["x", Scheme.String]] (List.map generated ps));
    test "a variable does not take a narrower label set" (fun () ->
      let spec = checked "spec c { f = some((?A) -> A) }" in
      let snapshot = catalogue [fn [labels ["a"; "b"]] (labels ["a"]); fn [labels ["a"]] (labels ["a"])] in
      equal "exact binding" [["f", 1]] (all_draws snapshot spec));
    test "missing candidates differ from incompatible combinations" (fun () ->
      let spec = checked ordering_spec in
      let pick ids = catalogue (List.map (List.nth ordering_types) ids) in
      equal "no entry serves eq" "missing eq" (outcome (Recipe.plan (pick [0; 4]) spec));
      equal "empty catalogue" "missing ord eq" (outcome (Recipe.plan Recipe.empty spec));
      equal "Num ordering, String equality" "incompatible" (outcome (Recipe.plan (pick [0; 2]) spec)));
    test "rows take leftover fields, avoiding the lacks set" (fun () ->
      let spec = checked "spec c { r = some({ run: (Num) -> Num, ..?R }), s = some({ tag: Num, ..R }) }" in
      let run = fn [Scheme.Num] Scheme.Num in
      let snapshot = catalogue [
        record ["name", Scheme.String; "run", run];
        record ["run", run; "tag", Scheme.Num];
        record ["run", run];
      ] in
      let ps = plans snapshot spec in
      equal "tag is in the lacks set" [["r", 0]; ["r", 2]] (List.map draws ps);
      equal "substituted rows"
        [["s", record ["tag", Scheme.Num; "name", Scheme.String]]; ["s", record ["tag", Scheme.Num]]]
        (List.map generated ps);
      let spec = checked "spec c { a = some({ f: (Num) -> Num, ..?R }), b = some({ g: (Num) -> Num, ..R }) }" in
      let snapshot = catalogue [
        record ["f", run; "x", Scheme.Num];
        record ["g", run; "x", Scheme.String];
        record ["g", run; "x", Scheme.Num];
      ] in
      equal "one row for both requests" [["a", 0; "b", 2]] (all_draws snapshot spec));
    test "a some that carries a function after substitution is drawn" (fun () ->
      let spec = checked "spec c { r = some({ run: (Num) -> Num, ..?R }), s = some({ tag: Num, ..R }) }" in
      let run = fn [Scheme.Num] Scheme.Num in
      let snapshot = catalogue [
        record ["extra", run; "run", run];
        record ["extra", run; "tag", Scheme.Num];
        record ["extra", run; "tag", Scheme.String];
      ] in
      let ps = plans snapshot spec in
      equal "whole-value draw" [["r", 0; "s", 1]] (List.map draws ps);
      equal "nothing generated" [1] (List.map (fun (p : Recipe.plan) -> p.case_count) ps);
      let spec = checked "spec c { f = some((?A) -> Num), g = some(A) }" in
      let snapshot = catalogue [fn [run] Scheme.Num; run] in
      equal "A := (Num) -> Num, or A := Num" [["f", 0; "g", 1]; ["f", 1]] (all_draws snapshot spec);
      equal "no entry for the new draw" "incompatible; unfilled g: (Num) -> Num"
        (outcome (Recipe.plan (catalogue [fn [run] Scheme.Num]) spec)));
    test "every entry and combination, one entry filling two requests" (fun () ->
      let spec = checked "spec c { f = some((Num) -> Num), g = some((Num) -> Num) }" in
      let snapshot = catalogue (List.init 3 (fun _ -> fn [Scheme.Num] Scheme.Num)) in
      equal "three entries" 3 (List.length (Recipe.entries snapshot));
      equal "lexicographic product"
        (List.concat_map (fun f -> List.map (fun g -> ["f", f; "g", g]) [0; 1; 2]) [0; 1; 2])
        (all_draws snapshot spec);
      let spec = checked "spec c { f = some((Num) -> Num) }" in
      let snapshot = catalogue (List.init 100 (fun _ -> fn [Scheme.Num] Scheme.Num)) in
      equal "100 instantiations" 100 (List.length (plans snapshot spec)));
    test "opaque and anchored variables, and case quotas after substitution" (fun () ->
      let spec = checked {|spec c {
  ord = some({ compare: (?A, A) -> Num }), x = some(A), y = some(?B), z = some({ ..?S })
}|} in
      let snapshot = catalogue [compare_ty Scheme.Num] in
      let p = List.hd (plans snapshot spec) in
      equal "only A is substituted" [type_id spec "A"] (List.map fst p.instantiation.types);
      equal "no anchored rows" [] p.instantiation.rows;
      let row = match List.assoc "z" (generated p) with
        | Scheme.Record ([], (Scheme.Row_var _ as row)) -> row | _ -> Alcotest.fail "expected an opaque row" in
      equal "generated" ["x", Scheme.Num; "y", Scheme.Var (type_id spec "B"); "z", Scheme.Record ([], row)]
        (generated p);
      equal "100 cases" 100 p.case_count;
      let quota source = List.map (fun (p : Recipe.plan) -> p.case_count) (plans snapshot (checked source)) in
      equal "draws only" [1] (quota "spec c { ord = some({ compare: (?A, A) -> Num }) }");
      equal "opaque tokens only" [100] (quota "spec c { ord = some({ compare: (Num, Num) -> Num }), y = some(?B) }");
      equal "recipe-free with some" [100] (quota "spec c { n = some(Num) }");
      equal "recipe-free without some" [1] (quota "spec c { n = 1, ensure n == 1 }"));
    test "a substitution that leaves nothing to generate is incompatible" (fun () ->
      let spec = checked "spec c { f = some((?A) -> Num), x = some(A) }" in
      let snapshot = catalogue [fn [Scheme.Never] Scheme.Num; fn [labels []] Scheme.Num; fn [Scheme.Num] Scheme.Num] in
      equal "only the inhabited argument" [["f", 2]] (all_draws snapshot spec);
      equal "no inhabited argument" "incompatible; emptied x: Never"
        (outcome (Recipe.plan (catalogue [fn [Scheme.Never] Scheme.Num]) spec));
      let spec = checked "spec c { f = some((Num) -> Num), x = some(Never) }" in
      equal "uninhabited in the source: left to the generator" [["x", Scheme.Never]]
        (List.map generated (plans (catalogue [fn [Scheme.Num] Scheme.Num]) spec)));
    test "an entry that does not determine a variable is rejected" (fun () ->
      let spec = checked "spec c { f = some(() -> [?A]), x = some(A) }" in
      let empty = record [] in
      let snapshot = catalogue [fn [empty] Scheme.Never; fn [empty] (Scheme.List Scheme.Num)] in
      equal "only the determining entry" [["f", 1]] (all_draws snapshot spec);
      equal "undetermined" "incompatible; undetermined f"
        (outcome (Recipe.plan (catalogue [fn [empty] Scheme.Never]) spec)));
    test "subject tuples retain variables that auxiliary draws can determine" (fun () ->
      let snapshot = catalogue [fn [record []] Scheme.Never; fn [Scheme.Num] Scheme.Num] in
      let spec = checked {|F(A): () -> [A], spec `F` anchored {
        f = every(F(?A)), g = some((A) -> A), x = some(A), ensure g(x) == x
      }|} in
      let tuples = Recipe.subject_combinations snapshot spec in
      equal "one subject tuple, before anchoring" 1 (List.length tuples);
      (match Recipe.plan ~fixed:(List.hd tuples) snapshot spec with
       | Recipe.Plans [plan] -> equal "auxiliary anchors A" ["x", Scheme.Num] (generated plan)
       | _ -> Alcotest.fail "expected a complete anchored plan");
      let spec = checked "F(A): () -> [A], spec `F` undetermined { f = every(F(?A)), x = some(A) }" in
      let tuples = Recipe.subject_combinations snapshot spec in
      equal "undetermined subject remains an obligation" 1 (List.length tuples);
      equal "missing anchoring is reported" "incompatible; undetermined f"
        (outcome (Recipe.plan ~fixed:(List.hd tuples) snapshot spec)));
    test "binding types follow polarity and the instantiation" (fun () ->
      let spec = checked ordering_spec in
      let p = List.hd (plans (catalogue ordering_types) spec) in
      let open Spec_type in
      let set ?upper lower = Labels { id = 0; lower; upper } in
      let a = type_id spec "A" in
      let ty = Function ([set ~upper:["a"; "b"] ["a"]; set ["c"]; Rigid a],
                         Record (["out", set ~upper:["x"; "y"] ["x"];
                                  "none", List (Unresolved { id = 0; empty_origin = true })], Closed)) in
      equal "concrete" (fn [labels ["a"; "b"]; labels ["c"]; Scheme.Num]
                          (record ["out", labels ["x"]; "none", Scheme.List Scheme.Never]))
        (Recipe.binding_type spec p.instantiation ty);
      List.iter (fun ty -> equal "not concrete" None
          (Recipe.Type.of_scheme (Recipe.binding_type spec p.instantiation ty)))
        [Rigid (a + 100); Function ([Unresolved { id = 0; empty_origin = false }], Num);
         Record ([], Unresolved_row { id = 0; lacks = [] })];
      let x = List.assoc (binding spec "x") spec.bindings in
      equal "checked binding" Scheme.Num (Recipe.binding_type spec p.instantiation x));
    test "begin_batch accepts exactly the plans of its draws" (fun () ->
      let spec = checked ordering_spec in
      let snapshot = catalogue ordering_types in
      let p = List.hd (plans snapshot spec) in
      let start instantiation = ignore (begin_batch ~snapshot ~instantiation spec) in
      start p.instantiation;
      start { p.instantiation with draws = List.rev p.instantiation.draws };
      let draw name id = { Recipe.binding = binding spec name; recipe = (List.nth (Recipe.entries snapshot) id).id } in
      let a = type_id spec "A" in
      List.iter (fun instantiation -> invalid (fun () -> start instantiation)) [
        { p.instantiation with types = [a, concrete Scheme.String] };
        { p.instantiation with types = [] };
        { p.instantiation with draws = [draw "ord" 0] };
        { p.instantiation with draws = [draw "ord" 0; draw "eq" 2] };
        { p.instantiation with draws = p.instantiation.draws @ [draw "x" 0] };
        { p.instantiation with rows = [0, []] };
        Recipe.no_inputs;
      ]);
  ];
]
