module Core = Duetto.Core
module Eval = Duetto.Eval
module Run = Duetto.Run
module Random = Run.Random
module Generator = Run.Generator
module Report = Run.Report
module Names = Duetto.Ty.Names

let test name f = Alcotest.test_case name `Quick f

let checked_core ?(filename = "generator.duetto") source =
  try
    let lexbuf = Lexing.from_string source in
    Lexing.set_filename lexbuf filename;
    let core, _ = Duetto.Lower.file (Duetto.Parse.parse lexbuf) in
    ignore (Duetto.Check.file core);
    core
  with Duetto.Diagnostic.Error error ->
    Alcotest.failf "source did not check: %s" (Duetto.Diagnostic.string_of_error error)

let prepared source =
  List.mapi (fun index spec -> Run.prepare_spec ~index spec) (checked_core source).specs

let spec source = List.hd (prepared source)

let generate context input =
  match Generator.generate context input with
  | Ok value -> value
  | Error error -> Alcotest.failf "unexpected generation error for %s" error.binding.name

let context ?(seed = Run.default_seed) ?(case_number = 1) prepared =
  Generator.create ~namespaces:(Generator.create_namespaces ()) ~seed ~case_number prepared

let sample ?seed ?case_number (prepared : Run.prepared_spec) =
  let context = context ?seed ?case_number prepared in
  List.map (generate context) prepared.some_values

let cases prepared f =
  let namespaces = Generator.create_namespaces () in
  for case_number = 1 to 100 do
    let context = Generator.create ~namespaces ~case_number prepared in
    f (List.map (generate context) prepared.Run.some_values)
  done

(* A finite observation of generated values, independent of Run.Report. *)
let rec value_text = function
  | Eval.Num n -> Duetto.Num.to_string n
  | Eval.String s -> Printf.sprintf "%S" s
  | Eval.Label label -> "'" ^ label
  | Eval.List items -> "[" ^ String.concat ", " (List.map value_text items) ^ "]"
  | Eval.Record fields ->
      "{" ^ String.concat ", "
        (List.map (fun (name, value) -> name ^ ": " ^ value_text value) (Eval.Fields.bindings fields)) ^ "}"
  | Eval.Opaque { namespace; member } -> Printf.sprintf "<%d:%d>" namespace member
  | Eval.Closure _ | Eval.Builtin _ -> Alcotest.fail "generated a function"

let check_values expected actual =
  Alcotest.(check (list string)) "generated values" expected (List.map value_text actual)

let record = function
  | Eval.Record fields -> fields
  | _ -> Alcotest.fail "expected a record"

let items = function
  | Eval.List items -> items
  | _ -> Alcotest.fail "expected a list"

let opaque = function
  | Eval.Opaque token -> token
  | _ -> Alcotest.fail "expected an opaque token"

let hidden known value =
  List.fold_left (fun fields name -> Eval.Fields.remove name fields) (record value) known

let field name value = Eval.Fields.find name (record value)

let add_seen seen value = if not (List.mem value !seen) then seen := value :: !seen

let check_seen expected seen =
  Alcotest.(check (list int)) "observed choices" expected (List.sort compare !seen)

let invalid_argument message f =
  match f () with
  | _ -> Alcotest.fail "expected an invariant failure"
  | exception Invalid_argument actual -> Alcotest.(check string) "invariant" message actual

let domains =
  "spec domains { n = some(Num), s = some(String), tag = some('red | 'green | 'blue), \
   xs = some([Num]), r = some({ z: String, a: Num }) }"

let run_file ?seed core = Run.file ?seed core (Duetto.Check.file core).specs

let batches (result : Run.result) =
  List.map (fun (spec : Run.spec_result) -> match spec.executions with
    | [e] -> e.Run.Rounds.result
    | _ -> Alcotest.fail "expected one recipe-free instantiation") result.specs

let execute ?seed source = run_file ?seed (checked_core source)

let run_source ?seed ?on_warnings ?(filename = "source.duetto") source =
  let lexbuf = Lexing.from_string source in
  Lexing.set_filename lexbuf filename;
  Run.source ?seed ?on_warnings lexbuf

let only_spec (result : Run.result) =
  match (batches result) with
  | [ spec ] -> spec
  | _ -> Alcotest.fail "expected one spec result"

let check_counts quota attempted completed (result : Run.batch_result) =
  Alcotest.(check int) "case quota" quota result.case_count;
  Alcotest.(check int) "attempted cases" attempted result.attempted_cases;
  Alcotest.(check int) "completed cases" completed result.completed_cases

let check_pass quota result =
  check_counts quota quota quota result;
  match result.Run.outcome with
  | Run.Passed -> ()
  | Run.Failed _ -> Alcotest.failf "spec '%s' did not pass" result.spec.title

let check_failure quota case_number result =
  check_counts quota case_number (case_number - 1) result;
  match result.Run.outcome with
  | Run.Failed failure ->
      Alcotest.(check int) "failure case number" case_number failure.case_number;
      failure
  | Run.Passed -> Alcotest.fail "expected a spec problem"

let input_values (failure : Run.failure) =
  List.map (fun (input : Run.input) -> input.value) failure.inputs

let check_inputs names values (failure : Run.failure) =
  Alcotest.(check (list string)) "ordered input names" names
    (List.map (fun (input : Run.input) -> input.var.name) failure.inputs);
  check_values values (input_values failure)

let check_ensure_failure (failure : Run.failure) =
  match failure.problem with
  | Run.Ensure_failed loc -> loc
  | _ -> Alcotest.fail "expected an ensure failure"

let with_small_stack f =
  let saved = Gc.get () in
  Fun.protect ~finally:(fun () -> Gc.set saved)
    (fun () -> Gc.set { saved with stack_limit = 32768 }; f ())

let check_stack_diagnostic expected = function
  | Duetto.Diagnostic.Runtime_stack_overflow { position } ->
      Alcotest.(check (option string)) "runtime position" (Some (Duetto.Position.to_string expected))
        (Option.map Duetto.Position.to_string position)
  | error -> Alcotest.failf "unexpected diagnostic: %s" (Duetto.Diagnostic.string_of_error error)

let contains text fragment =
  let rec search i =
    i + String.length fragment <= String.length text
    && (String.sub text i (String.length fragment) = fragment || search (i + 1))
  in
  search 0

let check_contains fragment text = Alcotest.(check bool) fragment true (contains text fragment)
let check_absent fragment text = Alcotest.(check bool) fragment false (contains text fragment)

let report_source ?seed source =
  run_file ?seed (checked_core ~filename:"reports.duetto" source) |> Report.to_string

let check_roundtrip value =
  let rendered = Report.value value in
  let core = checked_core ("answer = " ^ rendered) in
  let instance = Eval.file (Eval.prepare core) in
  let actual = Eval.Env.find instance.env (List.hd core.bindings).var in
  Alcotest.(check bool) ("round-trip " ^ rendered) true (Eval.equal value actual)

let invoice path =
  test path (fun () ->
    let channel = open_in_bin path in
    let source = Fun.protect ~finally:(fun () -> close_in_noerr channel)
        (fun () -> really_input_string channel (in_channel_length channel))
    in
    List.iter (fun seed ->
      let source_result = run_source ~seed ~filename:path source in
      Alcotest.(check int) "no warnings" 0 (List.length source_result.warnings);
      let result = source_result.run in
      Alcotest.(check int64) "replay seed" seed result.admission.seed;
      Alcotest.(check int) "all invoice specs" 13 (List.length (batches result));
      Alcotest.(check (list int)) "invoice case quotas"
        [ 1; 100; 1; 1; 1; 1; 100; 1; 100; 100; 100; 1; 1 ]
        (List.map (fun (spec : Run.batch_result) -> spec.case_count) (batches result));
      List.iter (fun (spec : Run.batch_result) -> check_pass spec.case_count spec) (batches result))
      [ Run.default_seed; 42L; -1L ])

let () =
  let examples, argv = Test_support.Fixture_args.arguments () in
  Alcotest.run ~argv "run"
    [
      ( "random",
        [
          test "splitmix64 fixed vectors and signed seeds" (fun () ->
            List.iter
              (fun (seed, expected) ->
                let random = Random.create seed in
                let actual = List.init (List.length expected) (fun _ -> Random.next random) in
                Alcotest.(check (list int64)) "64-bit outputs" expected actual)
              [
                (0L, [ 0xe220a8397b1dcdafL; 0x6e789e6aa1b965f4L; 0x06c45d188009454fL;
                       0xf88bb8a8724c81ecL; 0x1b39896a51a8749bL ]);
                (1L, [ 0x910a2dec89025cc1L; 0xbeeb8da1658eec67L; 0xf893a2eefb32555eL;
                       0x71c18690ee42c90bL; 0x71bb54d8d101b5b9L ]);
                (-1L, [ 0xe4d971771b652c20L; 0xe99ff867dbf682c9L; 0x382ff84cb27281e9L;
                        0x6d1db36ccba982d2L; 0xb4a0472e578069aeL ]);
                (Int64.min_int, [ 0x481ec0a212a9f3dbL; 0xc46fa638a6309012L; 0x61a685ffc80a8140L;
                                  0x592e268383e356f9L; 0x0c8881ee746884d3L ]);
                (Int64.max_int, [ 0x2a67d7552e039ea7L; 0xf20c01408082f947L; 0xec159351af424190L;
                                  0x2020319894995bfbL; 0x532168fd38c3f6cbL ]);
              ]);
          test "bounded draw vectors" (fun () ->
            List.iter
              (fun (seed, expected) ->
                let random = Random.create seed in
                let actual = List.map (Random.bounded random) [ 1; 2; 3; 4; 6; 99; 1000000007; 3; 6; 4 ] in
                Alcotest.(check (list int)) "bounded draws" expected actual)
              [ 0L, [ 0; 0; 0; 2; 3; 24; 774617449; 1; 5; 3 ];
                -1L, [ 0; 0; 0; 1; 3; 27; 140609454; 1; 0; 2 ] ]);
          test "bounded rejection discards the incomplete bin" (fun () ->
            (* This bound needs a 63-bit native int. Ordinary generator
               bounds and the vectors above work identically on 32-bit hosts. *)
            if Sys.int_size = 63 then begin
              let random = Random.create 0L in
              let bound = Int64.to_int 0x2000000000000001L in
              let actual = List.init 8 (fun _ -> Int64.of_int (Random.bounded random bound)) in
              Alcotest.(check (list int64)) "rejection vector"
                [ 1229575180688221908L; 1674300251883483897L; 2037276660749189363L;
                  713204291417887092L; 198731905159091611L; 1863404229348448336L;
                  1350928630709526147L; 101774575883120504L ] actual
            end);
          test "per-case derivation vectors" (fun () ->
            Alcotest.(check int64) "default seed" 0L Run.default_seed;
            List.iter
              (fun (seed, spec_index, case_number, expected) ->
                let actual = Random.case_seed ~seed ~spec_index ~case_number in
                Alcotest.(check int64) "initial case state" expected actual)
              [ 0L, 0, 1, 0xa706dd2f4d197e6fL;
                0L, 0, 2, 0xb382a305f4414f5eL;
                0L, 1, 1, 0x46b73e79f0c37c00L;
                -1L, 0, 1, 0x5dc20aa7b2a27137L;
                Int64.min_int, 3, 100, 0xbed6a26d6851a9d1L ]);
          test "invalid bounds and indices" (fun () ->
            List.iter
              (fun bound -> invalid_argument "Run.Random.bounded: non-positive bound"
                  (fun () -> Random.bounded (Random.create 0L) bound))
              [ 0; -1 ];
            List.iter
              (fun (spec_index, case_number) ->
                invalid_argument "Run.Random.case_seed: invalid spec index or case number"
                  (fun () -> Random.case_seed ~seed:0L ~spec_index ~case_number))
              [ -1, 1; 0, 0; 0, -1 ]);
        ] );
      ( "preparation",
        [
          test "source order and case quotas" (fun () ->
            let specs = prepared
                "spec empty {}, spec constant { n = 1, ensure n == 1 }, \
                 spec generated { x = some(Num), n = 1, y = some(String) }, \
                 spec uninhabited { x = some(Never) }"
            in
            Alcotest.(check (list int)) "indices" [ 0; 1; 2; 3 ]
              (List.map (fun (s : Run.prepared_spec) -> s.index) specs);
            Alcotest.(check (list int)) "quotas" [ 1; 1; 100; 100 ]
              (List.map (fun (s : Run.prepared_spec) -> s.case_count) specs);
            let generated = List.nth specs 2 in
            Alcotest.(check (list string)) "some bindings" [ "x"; "y" ]
              (List.map (fun (s : Run.some_value) -> s.var.name) generated.some_values));
          test "nested variables, rows and complete later lacks" (fun () ->
            let prepared = spec
                "spec metadata { a = some({ z: ?A, ..?R }), \
                 b = some([{ box: { extra_0: A, ..R }, value: ?B, ..?S }]), \
                 c = some({ extra_1: String, ..R }) }"
            in
            Alcotest.(check (list string)) "type names" [ "A"; "B" ]
              (List.map snd prepared.type_variables);
            Alcotest.(check (list (option string))) "row names" [ Some "R"; Some "S" ]
              (List.map (fun (row : Run.row) -> row.name) prepared.rows);
            Alcotest.(check (list (list string))) "complete lacks"
              [ [ "extra_0"; "extra_1"; "z" ]; [ "box"; "value" ] ]
              (List.map (fun (row : Run.row) -> Names.elements row.lacks) prepared.rows));
          test "aliases expand and anonymous rows stay distinct" (fun () ->
            let prepared = spec
                "Open: { value: Num, .. }, spec aliases { a = some(Open), b = some(Open), c = some({ .. }) }"
            in
            Alcotest.(check int) "three distinct rows" 3 (List.length prepared.rows);
            Alcotest.(check (list (option string))) "anonymous names" [ None; None; None ]
              (List.map (fun (row : Run.row) -> row.name) prepared.rows);
            let ids = List.map (fun (row : Run.row) -> row.id) prepared.rows in
            Alcotest.(check int) "unique ids" 3 (List.length (List.sort_uniq compare ids));
            List.iteri
              (fun index (input : Run.some_value) ->
                match input.ty with
                | Duetto.Scheme.Record (_, Duetto.Scheme.Row_var id) ->
                    Alcotest.(check int) "expanded row id" (List.nth ids index) id
                | _ -> Alcotest.fail "alias was not expanded")
              prepared.some_values);
          test "function types are refused during runner preparation" (fun () ->
            (* The generator-only preparation API requires recipe matching
               to happen first, even for functions nested inside lists. *)
            let core = (spec "spec invalid { x = some(Num) }").core in
            let input = match core.entries with
              | [ Core.Some_value (var, _, loc) ] -> var, loc
              | _ -> Alcotest.fail "missing some"
            in
            let var, loc = input in
            let function_ty = Duetto.Scheme.Function ([], Duetto.Scheme.Num) in
            List.iter
              (fun ty ->
                let core = { core with entries = [ Core.Some_value (var, ty, loc) ] } in
                match Run.prepare_spec ~index:0 core with
                | _ -> Alcotest.fail "expected a generator preparation error"
                | exception Invalid_argument _ -> ())
              [ function_ty; Duetto.Scheme.List function_ty ]);
        ] );
      ( "concrete values and replay",
        [
          test "fixed traversal across every concrete generator" (fun () ->
            let prepared = spec domains in
            check_values [ "0"; "\"babc\""; "'green"; "[0.5, 0]"; "{a: 0, z: \"baaba\"}" ]
              (sample prepared);
            check_values [ "0"; "\"abc\""; "'green"; "[0, 0.5, 0.5, 0]"; "{a: 0.5, z: \"caacc\"}" ]
              (sample ~case_number:2 prepared);
            check_values [ "0.5"; "\"\""; "'green"; "[]"; "{a: 1, z: \"a\"}" ]
              (sample ~case_number:7 prepared));
          test "numeric alternatives and whole-number endpoints" (fun () ->
            let prepared = spec "spec numbers { n = some(Num) }" in
            let expected = [ "0"; "0"; "1"; "1"; "31"; "55"; "0.5"; "0.5"; "29"; "0.5" ] in
            Alcotest.(check (list string)) "all four alternatives" expected
              (List.init 10 (fun i -> value_text (List.hd (sample ~case_number:(i + 1) prepared))));
            check_values [ "2" ] (sample ~case_number:505 prepared);
            check_values [ "100" ] (sample ~case_number:613 prepared));
          test "string, label and list domains include all choices" (fun () ->
            let string_lengths = ref [] and list_lengths = ref [] and labels = ref [] in
            cases (spec domains)
              (function
                | [ Eval.Num _; Eval.String text; Eval.Label label; Eval.List values; r ] ->
                    add_seen string_lengths (String.length text);
                    String.iter (fun c -> Alcotest.(check bool) "alphabet" true (String.contains "abc" c)) text;
                    add_seen labels label;
                    add_seen list_lengths (List.length values);
                    List.iter (function Eval.Num _ -> () | _ -> Alcotest.fail "non-numeric element") values;
                    Alcotest.(check (list string)) "exact fields" [ "a"; "z" ]
                      (List.map fst (Eval.Fields.bindings (record r)))
                | _ -> Alcotest.fail "wrong generated shape");
            check_seen [ 0; 1; 2; 3; 4; 5 ] string_lengths;
            check_seen [ 0; 1; 2; 3; 4; 5 ] list_lengths;
            Alcotest.(check (list string)) "all labels" [ "blue"; "green"; "red" ] (List.sort compare !labels));
          test "exact empty records, singleton labels and nested aliases" (fun () ->
            let prepared = spec
                "Pair(T): { second: [T], first: T }, spec exact { empty = some({}), \
                 tag = some('only), nested = some(Pair({ value: String })) }"
            in
            cases prepared (function
              | [ empty; Eval.Label "only"; pair ] ->
                  Alcotest.(check bool) "empty record" true (Eval.Fields.is_empty (record empty));
                  let values = field "first" pair :: items (field "second" pair) in
                  List.iter (fun value -> match field "value" value with
                    | Eval.String _ -> () | _ -> Alcotest.fail "wrong aliased field") values
              | _ -> Alcotest.fail "wrong generated shape"));
          test "seeds replay independently of intervening work" (fun () ->
            let prepared = spec domains in
            List.iter
              (fun seed ->
                let expected = List.init 20 (fun i -> List.map value_text (sample ~seed ~case_number:(i + 1) prepared)) in
                ignore (sample ~seed:123L prepared);
                let actual = List.init 20 (fun i -> List.map value_text (sample ~seed ~case_number:(i + 1) prepared)) in
                Alcotest.(check (list (list string))) "seed replay" expected actual)
              [ 0L; 42L; -1L; Int64.min_int; Int64.max_int ];
            Alcotest.(check bool) "changing the seed varies inputs" false
              (List.map value_text (sample prepared) = List.map value_text (sample ~seed:42L prepared)));
          test "earlier case and spec draw counts cannot change another stream" (fun () ->
            let prepared = spec domains in
            let later = Run.prepare_spec ~index:1 prepared.core in
            let expected_case = List.map value_text (sample ~case_number:2 prepared) in
            let expected_spec = List.map value_text (sample later) in
            let early = context prepared in
            ignore (generate early (List.hd prepared.some_values));
            Alcotest.(check (list string)) "after a partial case" expected_case
              (List.map value_text (sample ~case_number:2 prepared));
            for _ = 1 to 20 do ignore (List.map (generate early) prepared.some_values) done;
            Alcotest.(check (list string)) "after a long case" expected_case
              (List.map value_text (sample ~case_number:2 prepared));
            Alcotest.(check (list string)) "next spec" expected_spec (List.map value_text (sample later));
            Alcotest.(check bool) "spec index varies inputs" false
              (List.map value_text (sample prepared) = expected_spec));
        ] );
      ( "opaque pools and rows",
        [
          test "variables share three-token pools through nested types" (fun () ->
            let prepared = spec
                "spec pools { a = some(?A), b = some(A), \
                 nested = some({ xs: [A], inner: { value: A } }), other = some(?B) }"
            in
            let seen = ref [] and equal = ref false and different = ref false in
            cases prepared (function
              | [ a; b; nested; other ] ->
                  let a_token = opaque a in
                  let values = a :: b :: field "value" (field "inner" nested) :: items (field "xs" nested) in
                  List.iter (fun value ->
                    let token = opaque value in
                    Alcotest.(check int) "shared A namespace" a_token.namespace token.namespace;
                    Alcotest.(check bool) "member range" true (token.member >= 0 && token.member < 3);
                    add_seen seen token.member) values;
                  Alcotest.(check bool) "B is disjoint" true ((opaque other).namespace <> a_token.namespace);
                  if Eval.equal_value a b then equal := true else different := true
              | _ -> Alcotest.fail "wrong generated shape");
            check_seen [ 0; 1; 2 ] seen;
            Alcotest.(check bool) "equal samples occur" true !equal;
            Alcotest.(check bool) "unequal samples occur" true !different);
          test "case and spec pools use a run-owned namespace allocator" (fun () ->
            let specs = prepared "spec one { x = some(?A) }, spec two { x = some(?A) }" in
            let first = List.hd specs and second = List.nth specs 1 in
            let namespaces = Generator.create_namespaces () in
            let draw prepared case_number =
              let context = Generator.create ~namespaces ~case_number prepared in
              (opaque (generate context (List.hd prepared.Run.some_values))).namespace
            in
            let first_id = draw first 1 in
            let second_id = draw first 2 in
            let third_id = draw second 1 in
            Alcotest.(check int) "three fresh pools" 3
              (List.length (List.sort_uniq compare [ first_id; second_id; third_id ]));
            check_values (List.map value_text (sample first)) (sample first));
          test "shared row shapes use all lacks but sample fresh field values" (fun () ->
            let prepared = spec
                "spec rows { p = some({ marker: Num, ..?R }), \
                 q = some({ extra_0: String, nested: { extra_1: Num, ..R }, ..R }), \
                 xs = some([{ ..R }]) }"
            in
            let sizes = ref [] and varied = ref false in
            cases prepared (function
              | [ p; q; xs ] ->
                  let hidden_fields = hidden [ "marker" ] p :: hidden [ "extra_0"; "nested" ] q
                      :: hidden [ "extra_1" ] (field "nested" q) :: List.map record (items xs)
                  in
                  let first = List.hd hidden_fields in
                  let names = List.map fst (Eval.Fields.bindings first) in
                  add_seen sizes (List.length names);
                  Alcotest.(check (list string)) "skip later and nested lacks"
                    (List.init (List.length names) (fun i -> "extra_" ^ string_of_int (i + 2))) names;
                  let pools fields =
                    List.map (fun (_, value) -> (opaque value).namespace) (Eval.Fields.bindings fields)
                  in
                  let namespaces = pools first in
                  Alcotest.(check int) "each field has a separate pool" (List.length namespaces)
                    (List.length (List.sort_uniq compare namespaces));
                  List.iter (fun fields ->
                    Alcotest.(check (list string)) "shared shape" names
                      (List.map fst (Eval.Fields.bindings fields));
                    Alcotest.(check (list int)) "shared field types" namespaces (pools fields);
                    if not (Eval.equal_value (Eval.Record first) (Eval.Record fields)) then varied := true)
                    hidden_fields
              | _ -> Alcotest.fail "wrong generated shape");
            check_seen [ 0; 1; 2 ] sizes;
            Alcotest.(check bool) "hidden values vary within a case" true !varied);
          test "anonymous rows have independent shapes and pools" (fun () ->
            let prepared = spec "spec independent { a = some({ .. }), b = some({ .. }) }" in
            let different = ref false in
            cases prepared (function
              | [ a; b ] ->
                  let a = record a and b = record b in
                  if Eval.Fields.cardinal a <> Eval.Fields.cardinal b then different := true;
                  Eval.Fields.iter (fun _ value ->
                    Eval.Fields.iter (fun _ other ->
                      Alcotest.(check bool) "disjoint row pools" true
                        ((opaque value).namespace <> (opaque other).namespace)) b) a
              | _ -> Alcotest.fail "wrong generated shape");
            Alcotest.(check bool) "independent row sizes" true !different);
          test "rows and type variables have disjoint pools in nested lists" (fun () ->
            let prepared = spec
                "spec nested { xs = some([{ value: ?A, ..?R }]), y = some({ value: A, ..R }) }"
            in
            let lengths = ref [] in
            cases prepared (function
              | [ xs; y ] ->
                  let xs = items xs in
                  add_seen lengths (List.length xs);
                  let type_pool = (opaque (field "value" y)).namespace in
                  let row_pools value =
                    List.map (fun (_, v) -> (opaque v).namespace)
                      (Eval.Fields.bindings (hidden [ "value" ] value))
                  in
                  let expected = row_pools y in
                  List.iter (fun pool -> Alcotest.(check bool) "row versus A" true (pool <> type_pool)) expected;
                  List.iter (fun value ->
                    Alcotest.(check int) "A in every element" type_pool (opaque (field "value" value)).namespace;
                    Alcotest.(check (list int)) "R in every element" expected (row_pools value)) xs
              | _ -> Alcotest.fail "wrong generated shape");
            check_seen [ 0; 1; 2; 3; 4; 5 ] lengths);
          test "opaque values and row descriptors replay with a fresh allocator" (fun () ->
            let prepared = spec
                "spec replay { x = some(?A), p = some({ value: A, ..?R }), qs = some([{ ..R }]) }"
            in
            List.iter (fun seed ->
              List.iter (fun case_number ->
                check_values (List.map value_text (sample ~seed ~case_number prepared))
                  (sample ~seed ~case_number prepared)) [ 1; 2; 3; 50; 100 ]) [ 0L; -1L; 42L ]);
        ] );
      ( "uninhabited types",
        [
          test "required Never, aliases and nested fields return structured errors" (fun () ->
            List.iter (fun (source, path) ->
              let prepared = spec source in
              let input = List.hd prepared.some_values in
              match Generator.generate (context prepared) input with
              | Ok _ -> Alcotest.fail "uninhabited type generated a value"
              | Error error ->
                  Alcotest.(check string) "spec title" "bad" error.spec_title;
                  Alcotest.(check bool) "spec position" true (error.spec_loc = prepared.core.loc);
                  Alcotest.(check bool) "resolved binding" true (error.binding = input.var);
                  Alcotest.(check string) "some position" "generator.duetto:2:7"
                    (Duetto.Position.to_string error.some_loc.start_pos);
                  Alcotest.(check bool) "expanded type" true (error.ty = input.ty);
                  Alcotest.(check (list string)) "type path" path error.path)
              [ "spec bad {\n  x = some(Never) }", [];
                "Empty: Never, spec bad {\n  x = some(Empty) }", [];
                "spec bad {\n  x = some({ good: Num, nested: { bad: Never }, later: Never }) }", [ "nested"; "bad" ];
                "Empty: { missing: Never }, spec bad {\n  x = some({ wrapped: Empty }) }", [ "wrapped"; "missing" ] ]);
          test "an empty label set is uninhabited" (fun () ->
            (* Empty label sets have no separate surface spelling. *)
            let core = checked_core "spec bad { x = some(Never) }" in
            let original = List.hd core.specs in
            let entries = List.map (function
              | Core.Some_value (var, _, loc) -> Core.Some_value (var, Duetto.Scheme.Labels [], loc)
              | entry -> entry) original.entries
            in
            let core = { core with specs = [ { original with entries } ] } in
            ignore (Duetto.Check.file core);
            let prepared = Run.prepare_spec ~index:0 (List.hd core.specs) in
            match Generator.generate (context prepared) (List.hd prepared.some_values) with
            | Error error -> Alcotest.(check (list string)) "root path" [] error.path
            | Ok _ -> Alcotest.fail "empty label set generated a value");
          test "uninhabited list elements force only that list empty" (fun () ->
            let prepared = spec
                "Empty: { missing: Never }, spec lists { a = some([Never]), b = some([Empty]), \
                 nested = some([[Never]]), r = some({ xs: [Never], good: Num }) }"
            in
            let outer_lengths = ref [] in
            cases prepared (function
              | [ Eval.List []; Eval.List []; Eval.List nested; r ] ->
                  add_seen outer_lengths (List.length nested);
                  List.iter (fun value -> check_values [ "[]" ] [ value ]) nested;
                  check_values [ "[]" ] [ field "xs" r ];
                  (match field "good" r with Eval.Num _ -> () | _ -> Alcotest.fail "wrong field type")
              | _ -> Alcotest.fail "uninhabited element list was nonempty");
            check_seen [ 0; 1; 2; 3; 4; 5 ] outer_lengths);
          test "uninhabited generation and forced empty lists consume no draws" (fun () ->
            let prepared = spec "spec draws { bad = some(Never), xs = some([Never]), n = some(Num) }" in
            let inputs = prepared.some_values in
            let baseline = generate (context prepared) (List.nth inputs 2) in
            let context = context prepared in
            (match Generator.generate context (List.hd inputs) with
             | Error _ -> () | Ok _ -> Alcotest.fail "expected a generation error");
            check_values [ "[]" ] [ generate context (List.nth inputs 1) ];
            check_values [ value_text baseline ] [ generate context (List.nth inputs 2) ]);
        ] );
      ( "case execution",
        [
          test "a file with no specs still retains its replay seed" (fun () ->
            let result = execute ~seed:(-42L) "hidden = 1" in
            Alcotest.(check int64) "master seed" (-42L) result.admission.seed;
            Alcotest.(check int) "no specs" 0 (List.length (batches result)));
          test "constant specs run once and generated specs run 100 cases" (fun () ->
            let result = execute
                "spec constant { n = 1, ensure n == 1, ensure 'true }, \
                 spec generated { n = some(Num), twice = n + n, ensure twice == 2 * n, \
                 m = some(Num), total = twice + m, ensure total == n + n + m }"
            in
            Alcotest.(check int64) "default seed" Run.default_seed result.admission.seed;
            List.iter2 check_pass [ 1; 100 ] (batches result));
          test "empty specs and specs without ensures keep their case quotas" (fun () ->
            let result = execute
                "spec empty {}, spec constant { n = 1 }, spec generated { n = some(Num) }"
            in
            List.iter2 check_pass [ 1; 1; 100 ] (batches result));
          test "source order and positions distinguish duplicate titles" (fun () ->
            let core = checked_core
                "spec repeated { ensure 'false },\nspec repeated { ensure 'true },\n\
                 spec last { ensure 'false }"
            in
            let result = run_file core in
            Alcotest.(check (list string)) "source order" [ "repeated"; "repeated"; "last" ]
              (List.map (fun (s : Run.batch_result) -> s.spec.title) (batches result));
            List.iter2 (fun (original : Core.spec) (actual : Run.batch_result) ->
              Alcotest.(check bool) "retained spec" true (original == actual.spec)) core.specs (batches result);
            ignore (check_ensure_failure (check_failure 1 1 (List.nth (batches result) 0)));
            check_pass 1 (List.nth (batches result) 1);
            ignore (check_ensure_failure (check_failure 1 1 (List.nth (batches result) 2))));
          test "the first failing case counts as attempted but not completed" (fun () ->
            let result = execute "spec property { n = some(Num), ensure n == 0 }" in
            let failure = check_failure 100 3 (only_spec result) in
            ignore (check_ensure_failure failure);
            check_inputs [ "n" ] [ "1" ] failure);
          test "failure before generation skips even an uninhabited some" (fun () ->
            let result = execute "spec early { ensure 'false, later = some(Never) }" in
            let failure = check_failure 100 1 (only_spec result) in
            ignore (check_ensure_failure failure);
            check_inputs [] [] failure);
          test "failure retains ordered inputs and the ensure keyword position" (fun () ->
            let core = checked_core
                "spec stop {\n  a = some(Num),\n  local = a + 1,\n  ensure local == a + 1,\n\
                   b = some(String),\n  ensure 'false,\n  later = some(Never),\n  ensure 'false\n}"
            in
            let result = only_spec (run_file core) in
            let failure = check_failure 100 1 result in
            let loc = check_ensure_failure failure in
            Alcotest.(check string) "failing ensure position" "generator.duetto:6:3"
              (Duetto.Position.to_string loc.start_pos);
            check_inputs [ "a"; "b" ] [ "0"; "\"babc\"" ] failure;
            let originals = List.filter_map (function
              | Core.Some_value (var, ty, loc) -> Some (var, ty, loc)
              | _ -> None) result.spec.entries
            in
            List.iteri (fun i (input : Run.input) ->
              let var, ty, loc = List.nth originals i in
              Alcotest.(check bool) "resolved binding" true (var = input.var);
              Alcotest.(check bool) "some position" true (loc = input.loc);
              Alcotest.(check bool) "expanded input type" true (ty = input.ty)) failure.inputs);
          test "failure stops later computed entries and continues to the next spec" (fun () ->
            let result = execute
                "spec stop { loop = () -> 1 + loop(), ensure 'false, later = loop() }, \
                 spec next { n = some(Num), ensure n == n }"
            in
            ignore (check_ensure_failure (check_failure 1 1 (List.hd (batches result))));
            check_pass 100 (List.nth (batches result) 1));
          test "changing an earlier spec's stopping point preserves later inputs" (fun () ->
            let source outcome =
              "spec earlier { xs = some([Num]), ensure '" ^ outcome ^ " }, \
               spec later { n = some(Num), text = some(String), ensure 'false }"
            in
            let passing = execute (source "true") and failing = execute (source "false") in
            check_pass 100 (List.hd (batches passing));
            ignore (check_failure 100 1 (List.hd (batches failing)));
            let expected = check_failure 100 1 (List.nth (batches passing) 1) in
            let actual = check_failure 100 1 (List.nth (batches failing) 1) in
            check_inputs [ "n"; "text" ] (List.map value_text (input_values expected)) actual);
          test "failure and opaque inputs replay at explicit signed seeds" (fun () ->
            let core = checked_core
                "spec replay { a = some(?A), b = some(A), p = some({ value: A, ..?R }), \
                 qs = some([{ value: A, ..R }]), ensure 'false }"
            in
            List.iter (fun seed ->
              let first = run_file ~seed core and second = run_file ~seed core in
              Alcotest.(check int64) "seed" seed second.admission.seed;
              let expected = check_failure 100 1 (only_spec first) in
              let actual = check_failure 100 1 (only_spec second) in
              Alcotest.(check bool) "same failure position" true
                (check_ensure_failure expected = check_ensure_failure actual);
              check_inputs [ "a"; "b"; "p"; "qs" ] (List.map value_text (input_values expected)) actual)
              [ Run.default_seed; 42L; -1L; Int64.min_int; Int64.max_int ]);
        ] );
      ( "case scopes",
        [
          test "helpers are hoisted before both ensures and computed locals" (fun () ->
            execute "spec hoisted { ensure id(1) == 1, answer = id(2), id = x -> x, ensure answer == 2 }"
            |> only_spec |> check_pass 1);
          test "helpers capture later generated bindings through sibling helpers" (fun () ->
            execute "spec captures { get = () -> sibling(), x = some(Num), \
                     sibling = () -> x, ensure get() == x, ensure sibling() == x }"
            |> only_spec |> check_pass 100);
          test "mutually recursive helpers retain the current case's opaque value" (fun () ->
            execute "spec recursive { \
                     f = n -> case n == 0 { 'true -> x, 'false -> g(n - 1) }, \
                     g = n -> case n == 0 { 'true -> x, 'false -> f(n - 1) }, \
                     x = some(?A), ensure f(3) == x, ensure g(4) == x }"
            |> only_spec |> check_pass 100);
          test "specs retain private file bindings and initialized public fields" (fun () ->
            let result = execute
                "hidden = 7, offset = () -> later, later = 2, base: hidden, \
                 add: x -> x + hidden + offset(), \
                 spec environment { x = some(Num), ensure base == 7, \
                   ensure add(x) == x + 9 }, \
                 spec another { ensure add(1) == 10, ensure base == 7 }"
            in
            List.iter2 check_pass [ 100; 1 ] (batches result));
          test "shadowing uses resolved IDs for file, case, block and parameter locals" (fun () ->
            execute "x = 99, file_read: () -> x, spec shadowing { x = some(Num), \
                     get = () -> x, ensure file_read() == 99, ensure get() == x, \
                     block = { x = 7, <<x }, ensure block == 7, ensure (x -> x)(2) == 2 }"
            |> only_spec |> check_pass 100);
          test "nested helpers and captured function identity work with opaque inputs" (fun () ->
            execute "make: x -> () -> x, spec identity { x = some(?A), \
                     helper = { get = () -> make(x), <<get }, \
                     ensure helper() == make(x), ensure helper()() == x }"
            |> only_spec |> check_pass 100);
        ] );
      ( "execution errors",
        [
          test "uninhabited generation is unsuccessful even without ensures" (fun () ->
            List.iter (fun (source, path) ->
              let result = execute (source ^ ", spec next { ensure 'true }") in
              let failure = check_failure 100 1 (List.hd (batches result)) in
              check_inputs [] [] failure;
              (match failure.problem with
               | Run.Generation_error error ->
                   Alcotest.(check string) "binding" "bad" error.binding.name;
                   Alcotest.(check (list string)) "type path" path error.path
               | _ -> Alcotest.fail "expected a generation error");
              check_pass 1 (List.nth (batches result) 1))
              [ "spec bad { bad = some(Never) }", [];
                "Empty: Never, spec bad { bad = some(Empty) }", [];
                "spec bad { bad = some({ nested: { missing: Never } }) }", [ "nested"; "missing" ] ]);
          test "generation errors retain only successfully generated inputs" (fun () ->
            let result = execute
                "spec generation { a = some(Num), b = some(String), \
                 bad = some(Never), later = some(Num), ensure 'false }"
            in
            let failure = check_failure 100 1 (only_spec result) in
            check_inputs [ "a"; "b" ] [ "0"; "\"babc\"" ] failure;
            match failure.problem with
            | Run.Generation_error error -> Alcotest.(check string) "failed binding" "bad" error.binding.name
            | _ -> Alcotest.fail "expected a generation error");
          test "uninhabited element lists and nested inhabited lists execute" (fun () ->
            execute "Empty: { missing: Never }, spec lists { xs = some([Never]), \
                     ys = some([Empty]), nested = some([[Never]]), ensure length(xs) == 0, \
                     ensure length(ys) == 0, ensure map(nested, x -> length(x)) == map(nested, x -> 0) }"
            |> only_spec |> check_pass 100);
          test "runtime errors before generation retain no inputs and allow later specs" (fun () ->
            let core = checked_core
                "spec runtime { loop = () -> 1 + loop(), ensure loop() == 0, x = some(Num) }, \
                 spec next { ensure 'true }"
            in
            let expected = match (List.hd core.specs).entries with
              | Core.Let _ :: Core.Ensure (expr, _) :: _ -> expr.loc.start_pos
              | _ -> Alcotest.fail "missing ensure"
            in
            let result = with_small_stack (fun () -> run_file core) in
            let failure = check_failure 100 1 (List.hd (batches result)) in
            check_inputs [] [] failure;
            (match failure.problem with
             | Run.Runtime_error error -> check_stack_diagnostic expected error
             | _ -> Alcotest.fail "expected a runtime diagnostic");
            check_pass 1 (List.nth (batches result) 1));
          test "runtime errors in initializers retain the input prefix and expression position" (fun () ->
            let core = checked_core
                "spec runtime { loop = () -> 1 + loop(), a = some(Num), b = some(String), \
                 broken = loop(), later = some(Never), ensure broken == 0 }, \
                 spec next { x = some(Num), ensure x == x }"
            in
            let expected = List.find_map (function
              | Core.Let (var, expr) when var.name = "broken" -> Some expr.Core.loc.start_pos
              | _ -> None) (List.hd core.specs).entries |> Option.get
            in
            let result = with_small_stack (fun () -> run_file ~seed:0L core) in
            let failure = check_failure 100 1 (List.hd (batches result)) in
            check_inputs [ "a"; "b" ] [ "0"; "\"babc\"" ] failure;
            (match failure.problem with
             | Run.Runtime_error error -> check_stack_diagnostic expected error
             | _ -> Alcotest.fail "expected a runtime diagnostic");
            check_pass 100 (List.nth (batches result) 1));
          test "runtime errors in ensures retain generated inputs" (fun () ->
            let core = checked_core
                "spec runtime { loop = () -> 1 + loop(), a = some(Num), ensure loop() == a }"
            in
            let expected = match List.rev (List.hd core.specs).entries with
              | Core.Ensure (expr, _) :: _ -> expr.loc.start_pos
              | _ -> Alcotest.fail "missing ensure"
            in
            let result = with_small_stack (fun () -> run_file core) in
            let failure = check_failure 100 1 (only_spec result) in
            check_inputs [ "a" ] [ "0" ] failure;
            match failure.problem with
            | Run.Runtime_error error -> check_stack_diagnostic expected error
            | _ -> Alcotest.fail "expected a runtime diagnostic");
          test "file initialization errors propagate before specs run" (fun () ->
            let core = checked_core
                "loop = () -> 1 + loop(), broken = loop(), spec skipped { ensure 'false }"
            in
            let expected = (List.nth core.bindings 1).value.loc.start_pos in
            with_small_stack (fun () ->
              match run_file core with
              | _ -> Alcotest.fail "expected a file initialization diagnostic"
              | exception Duetto.Diagnostic.Error error -> check_stack_diagnostic expected error));
          test "unexpected ensure values remain internal invariant failures" (fun () ->
            (* Checked programs cannot reach this branch. Deliberately
               corrupt a checked ensure to verify the exception boundary. *)
            let core = checked_core "spec invalid { ensure 'true }" in
            let checked = Duetto.Check.file core in
            let original = List.hd core.specs in
            let entries = List.map (function
              | Core.Ensure (expr, loc) -> Core.Ensure ({ expr with node = Core.Num "1" }, loc)
              | entry -> entry) original.entries
            in
            let core = { core with specs = [ { original with entries } ] } in
            invalid_argument "Run: ensure at generator.duetto:1:16 did not return 'true or 'false"
              (fun () -> Run.file core [ { (List.hd checked.specs) with core = List.hd core.specs } ]));
        ] );
      ( "value rendering",
        [
          test "numbers use exact parseable expressions" (fun () ->
            let values = List.map (fun (n, d) -> Eval.Num (Duetto.Num.of_ints n d))
                [ 0, 1; -42, 1; 1, 2; 1, 3; -7, 12; 1, 0; 0, 0 ]
            in
            Alcotest.(check (list string)) "exact numbers"
              [ "0"; "-42"; "(1 / 2)"; "(1 / 3)"; "(-7 / 12)"; "(1 / 0)"; "(0 / 0)" ]
              (Report.values values);
            List.iter check_roundtrip values;
            check_roundtrip (Eval.Num (Duetto.Num.of_string "123456789012345678901234567890.0001")));
          test "strings use Duetto escapes and preserve Unicode" (fun () ->
            let value = Eval.String "a\"\\\n\té" in
            Alcotest.(check string) "escaped string" {|"a\"\\\n\té"|} (Report.value value);
            Alcotest.(check string) "empty string" {|""|} (Report.value (Eval.String ""));
            check_roundtrip value;
            check_roundtrip (Eval.String ""));
          test "other permitted string characters stay literal" (fun () ->
            (* Duetto has no OCaml-style \r, \b or decimal escapes. Its
               string grammar permits these characters literally. *)
            let value = Eval.String "raw\r\000\b" in
            Alcotest.(check string) "literal characters" "\"raw\r\000\b\"" (Report.value value);
            check_roundtrip value);
          test "nested lists, labels and records preserve every field in lexical order" (fun () ->
            let record fields = Eval.Record
                (List.fold_left (fun map (name, value) -> Eval.Fields.add name value map) Eval.Fields.empty fields)
            in
            let value = record
                [ "z", Eval.List [ Eval.Num (Duetto.Num.of_ints 1 3) ];
                  "empty", Eval.unit;
                  "a", record [ "text", Eval.String "hi"; "tag", Eval.Label "only" ] ]
            in
            Alcotest.(check string) "nested value"
              {|{ a: { tag: 'only, text: "hi" }, empty: {}, z: [(1 / 3)] }|} (Report.value value);
            check_roundtrip value;
            List.iter check_roundtrip [ Eval.List []; Eval.Label "case"; Eval.unit ]);
          test "generic opaque names distinguish namespaces and preserve equal tokens" (fun () ->
            let token namespace member = Eval.Opaque { namespace; member } in
            let values =
              [ token 900 0;
                Eval.List [ token 2 0; token 900 2; token 2 0 ];
                Eval.Record (Eval.Fields.empty |> Eval.Fields.add "z" (token 900 0)
                    |> Eval.Fields.add "a" (token 7 0)) ]
            in
            Alcotest.(check (list string)) "shared names"
              [ "<?opaque1:1>"; "[<?opaque2:1>, <?opaque1:3>, <?opaque2:1>]";
                "{ a: <?opaque3:1>, z: <?opaque1:1> }" ] (Report.values values);
            Alcotest.(check string) "fresh standalone names" "<?opaque1:1>" (Report.value (token 7 0));
            Alcotest.(check (list string)) "empty value list" [] (Report.values []));
          test "function values use diagnostic notation" (fun () ->
            let core = checked_core "f = x -> x" in
            let instance = Eval.file (Eval.prepare core) in
            let closure = Eval.Env.find instance.env (List.hd core.bindings).var in
            List.iter (fun value ->
              Alcotest.(check string) "function" "<function>" (Report.value value))
              [ Eval.Builtin Duetto.Builtins.Length; closure ]);
        ] );
      ( "reports",
        [
          test "passing specs have exact summaries and case plurals" (fun () ->
            let actual = report_source
                "spec constant { ensure 'true },\nspec generated { x = some(Num), ensure x == x }"
            in
            Alcotest.(check string) "passing report"
              "Seed: 0\n\
               PASS spec \"constant\" at reports.duetto:1:1 (1 case)\n\
               PASS spec \"generated\" at reports.duetto:2:1 (100 cases)\n" actual);
          test "failing reports show the first ensure, case, seed and input prefix" (fun () ->
            let actual = report_source
                {|spec falsified {
  n = some(Num),
  ensure n == 0,
  later = some(String)
}|}
            in
            Alcotest.(check string) "ensure failure report"
              {|Seed: 0
FAIL spec "falsified" at reports.duetto:1:1 (case 3/100; 2 completed)
  ensure at reports.duetto:3:3 returned 'false
  inputs:
    n = 1 (some at reports.duetto:2:7)
|} actual);
          test "failure before generation explicitly reports no inputs" (fun () ->
            let actual = report_source "spec early { ensure 'false, later = some(Never) }" in
            check_contains "(case 1/100; 0 completed)\n" actual;
            check_contains "  inputs: none\n" actual;
            check_absent "later =" actual;
            check_absent "generation error" actual);
          test "generation errors include expanded types, paths and prior inputs" (fun () ->
            let actual = report_source
                {|Empty: { missing: Never },
spec impossible {
  n = some(Num),
  bad = some({ safe: [?A], nested: Empty, ..?R }),
  later = some(Never)
}|}
            in
            Alcotest.(check string) "generation error report"
              {|Seed: 0
ERROR spec "impossible" at reports.duetto:2:1 (case 1/100; 0 completed)
  generation error at reports.duetto:4:9: uninhabited type at bad.nested.missing
  type: { safe: [A], nested: { missing: Never }, ..R }
  inputs:
    n = 0 (some at reports.duetto:3:7)
|} actual);
          test "runtime errors retain their diagnostic and later spec summaries" (fun () ->
            let core = checked_core ~filename:"reports.duetto"
                {|spec runtime {
  loop = () -> 1 + loop(),
  n = some(Num),
  ensure loop() == n
},
spec recovery { ensure 'true }|}
            in
            let actual = with_small_stack (fun () -> run_file core) |> Report.to_string in
            Alcotest.(check string) "runtime error report"
              {|Seed: 0
ERROR spec "runtime" at reports.duetto:1:1 (case 1/100; 0 completed)
  runtime error: Evaluation at reports.duetto:4:10 ran out of stack
  inputs:
    n = 0 (some at reports.duetto:3:7)
PASS spec "recovery" at reports.duetto:6:1 (1 case)
|} actual);
          test "named variables and rows distinguish colliding members and retain hidden fields" (fun () ->
            let actual = report_source ~seed:4L
                {|spec pools {
  a = some(?A),
  b = some(A),
  other = some(?B),
  p = some({ value: A, ..?R }),
  q = some({ value: A, ..R }),
  anonymous = some({ .. }),
  ensure 'false
}|}
            in
            Alcotest.(check string) "opaque report"
              {|Seed: 4
FAIL spec "pools" at reports.duetto:1:1 (case 1/100; 0 completed)
  ensure at reports.duetto:8:3 returned 'false
  inputs:
    a = <?A:3> (some at reports.duetto:2:7)
    b = <?A:1> (some at reports.duetto:3:7)
    other = <?B:3> (some at reports.duetto:4:11)
    p = { extra_0: <?R.extra_0:2>, extra_1: <?R.extra_1:1>, value: <?A:1> } (some at reports.duetto:5:7)
    q = { extra_0: <?R.extra_0:1>, extra_1: <?R.extra_1:3>, value: <?A:2> } (some at reports.duetto:6:7)
    anonymous = { extra_0: <?row1.extra_0:2>, extra_1: <?row1.extra_1:2> } (some at reports.duetto:7:15)
|} actual);
          test "nested list and record pools use source names across bindings" (fun () ->
            let actual = report_source
                "spec nested { xs = some([{ item: ?A, ..?R }]), y = some(A), ensure 'false }"
            in
            check_contains "<?A:" actual;
            check_contains "<?R.extra_0:" actual;
            check_absent "<?opaque" actual;
            check_contains "    xs = [{ extra_0:" actual;
            check_contains "    y = <?A:" actual);
          test "reported names are independent of raw namespace numbers" (fun () ->
            let result = execute
                "spec pools { a = some(?A), xs = some([{ value: A, ..?R }]), ensure 'false }"
            in
            let rec shift = function
              | Eval.Opaque token -> Eval.Opaque { token with namespace = token.namespace + 1000 }
              | Eval.List items -> Eval.List (List.map shift items)
              | Eval.Record fields -> Eval.Record (Eval.Fields.map shift fields)
              | value -> value
            in
            let specs = List.map (fun (spec : Run.spec_result) ->
              let executions = List.map (fun (e : Run.Rounds.execution) ->
                let batch = e.result in
                match batch.outcome with
                | Run.Passed -> e
                | Run.Failed failure ->
                    let inputs = List.map (fun (input : Run.input) -> { input with value = shift input.value }) failure.inputs in
                    { e with result = { batch with outcome = Run.Failed { failure with inputs } } }) spec.executions in
              { spec with executions }) result.specs
            in
            Alcotest.(check string) "renamed namespaces" (Report.to_string result)
              (Report.to_string { result with specs }));
          test "opaque naming restarts for each failing spec" (fun () ->
            let actual = report_source
                "spec one { x = some(?A), ensure 'false },\nspec two { x = some(?A), ensure 'false }"
            in
            let input_lines = String.split_on_char '\n' actual
                |> List.filter (String.starts_with ~prefix:"    x = <?A:")
            in
            Alcotest.(check int) "two independent A pools" 2 (List.length input_lines);
            check_absent "<?A_2:" actual;
            check_contains "FAIL spec \"two\" at reports.duetto:2:1" actual);
          test "empty files and signed seed boundaries retain the seed" (fun () ->
            List.iter (fun seed ->
              Alcotest.(check string) "empty file report" (Printf.sprintf "Seed: %Ld\n0 specs\n" seed)
                (report_source ~seed ""))
              [ Run.default_seed; -1L; Int64.min_int; Int64.max_int ]);
          test "titles are quoted without losing punctuation or Unicode" (fun () ->
            let actual = report_source "spec it's \"quoted\" \\ café { ensure 'true }" in
            Alcotest.(check string) "quoted title"
              "Seed: 0\nPASS spec \"it's \\\"quoted\\\" \\\\ café\" at reports.duetto:1:1 (1 case)\n" actual);
          test "a whole generated input log renders every concrete domain" (fun () ->
            let actual = report_source
                {|spec domains {
  n = some(Num),
  s = some(String),
  tag = some('red | 'green | 'blue),
  xs = some([Num]),
  r = some({ z: String, a: Num }),
  ensure 'false
}|}
            in
            List.iter (fun line -> check_contains line actual)
              [ "    n = 0 (some at reports.duetto:2:7)\n";
                "    s = \"babc\" (some at reports.duetto:3:7)\n";
                "    tag = 'green (some at reports.duetto:4:9)\n";
                "    xs = [(1 / 2), 0] (some at reports.duetto:5:8)\n";
                "    r = { a: 0, z: \"baaba\" } (some at reports.duetto:6:7)\n" ]);
          test "whole reports replay independently of other formatting calls" (fun () ->
            let core = checked_core
                "spec replay { a = some(?A), b = some(A), p = some({ value: A, ..?R }), \
                 qs = some([{ value: A, ..R }]), ensure 'false }"
            in
            List.iter (fun seed ->
              let result = run_file ~seed core in
              let expected = Report.to_string result in
              ignore (Report.values [ Eval.Opaque { namespace = 9999; member = 2 } ]);
              Alcotest.(check string) "same result" expected (Report.to_string result);
              Alcotest.(check string) "same seed and source" expected (Report.to_string (run_file ~seed core)))
              [ Run.default_seed; 42L; -1L ]);
        ] );
      ( "source pipeline",
        [
          test "source and checked-core results agree, retaining seed and positions" (fun () ->
            let source =
              "Number = Num,\nidentity: x -> x,\nspec identity { x = some(Number), ensure identity(x) == x }"
            in
            List.iter (fun seed ->
              let actual = run_source ~seed source in
              let expected = run_file ~seed (checked_core ~filename:"source.duetto" source) in
              Alcotest.(check string) "same report" (Report.to_string expected)
                (Report.to_string actual.run);
              check_pass 100 (only_spec actual.run);
              Alcotest.(check int) "no warnings" 0 (List.length actual.warnings))
              [ Run.default_seed; -1L; Int64.min_int; Int64.max_int ]);
          test "lowering, spec and production warnings appear once in order" (fun () ->
            let observed = ref [] in
            let result = run_source ~on_warnings:(fun warnings -> observed := warnings :: !observed)
                {|Bool = 'a | 'a,
spec s {
  x = 'a,
  unused = case x { 'a -> 1, 'b -> 2 },
  ensure answer() == 1
},
answer: () -> case 'a { 'a -> 1, 'c -> 2 }|}
            in
            Alcotest.(check (list string)) "ordered warnings"
              [ "The union at source.duetto:1:8 contains 'a more than once";
                "The case at source.duetto:4:12 has a branch for 'b, which never reaches it";
                "The case at source.duetto:7:15 has a branch for 'c, which never reaches it" ]
              (List.map Duetto.Diagnostic.string_of_warning result.warnings);
            Alcotest.(check bool) "callback once with the same warnings" true
              (!observed = [ result.warnings ]);
            check_pass 1 (only_spec result.run));
          test "source diagnostics precede execution and warning delivery" (fun () ->
            List.iter (fun source ->
              let expected =
                let lexbuf = Lexing.from_string source in
                Lexing.set_filename lexbuf "source.duetto";
                match Duetto.Check.source lexbuf with
                | _ -> Alcotest.fail "expected a source diagnostic"
                | exception Duetto.Diagnostic.Error error -> error
              in
              let delivered = ref false in
              (match run_source ~on_warnings:(fun _ -> delivered := true) source with
               | _ -> Alcotest.fail "expected the same source diagnostic"
               | exception Duetto.Diagnostic.Error error ->
                   Alcotest.(check string) "same diagnostic"
                     (Duetto.Diagnostic.string_of_error expected)
                     (Duetto.Diagnostic.string_of_error error));
              Alcotest.(check bool) "no warnings before checking succeeds" false !delivered)
              [ "spec broken { ensure }";
                "spec broken { ensure missing }";
                "read = () -> late, early = read(), late = 1, spec invalid { ensure 1 }";
                "spec invalid { ensure 1 }";
                "unused: 1";
                "answer: 1, spec bad { ensure answer == 'true }" ]);
          test "warnings are available before file initialization fails" (fun () ->
            let observed = ref [] in
            with_small_stack (fun () ->
              match run_source ~on_warnings:(fun warnings -> observed := warnings :: !observed)
                  "Bool = 'a | 'a,\nloop = () -> 1 + loop(),\nbroken = loop(),\nspec skipped { ensure 'false }" with
              | _ -> Alcotest.fail "expected file initialization error"
              | exception Duetto.Diagnostic.Error (Duetto.Diagnostic.Runtime_stack_overflow _) ->
                  Alcotest.(check (list (list string))) "warnings before error"
                    [ [ "The union at source.duetto:1:8 contains 'a more than once" ] ]
                    (List.map (List.map Duetto.Diagnostic.string_of_warning) !observed)));
        ] );
      ( "invoice", List.map invoice examples );
    ]
