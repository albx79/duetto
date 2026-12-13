module Core = Duetto.Core
module Eval = Duetto.Eval
module Run = Duetto.Run
module Random = Run.Random
module Generator = Run.Generator
module Names = Duetto.Ty.Names

let test name f = Alcotest.test_case name `Quick f

let checked_core source =
  let lexbuf = Lexing.from_string source in
  Lexing.set_filename lexbuf "generator.duetto";
  let core, _ = Duetto.Lower.file (Duetto.Parse.parse lexbuf) in
  ignore (Duetto.Check.file core);
  core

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

let () =
  Alcotest.run "run"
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
          test "function types are an internal invariant failure" (fun () ->
            (* Lowering rejects these, even inside empty lists. Deliberately
               bypass it to exercise the generator's internal contract. *)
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
                invalid_argument "Run: function type reached the generator"
                  (fun () -> Run.prepare_spec ~index:0 core))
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
    ]
