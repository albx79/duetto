let test name f = Alcotest.test_case name `Quick f

let with_file contents f =
  let path = Filename.temp_file "duetto cli " ".duetto" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    let channel = open_out_bin path in
    Fun.protect ~finally:(fun () -> close_out_noerr channel)
      (fun () -> output_string channel contents);
    f path)

let read path =
  let channel = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_fd path flags f =
  let fd = Unix.openfile path flags 0o600 in
  Fun.protect ~finally:(fun () -> Unix.close fd) (fun () -> f fd)

type output = { code : int; stdout : string; stderr : string }

(* Real subprocesses, with separate streams and no shell quoting. A small
   runtime stack bounds the deliberate non-tail recursion in error tests. *)
let invoke command ?(input = "") args =
  with_file input (fun stdin_path ->
    with_file "" (fun stdout_path ->
      with_file "" (fun stderr_path ->
        let status =
          with_fd stdin_path [ Unix.O_RDONLY ] (fun stdin ->
            with_fd stdout_path [ Unix.O_WRONLY; Unix.O_TRUNC ] (fun stdout ->
              with_fd stderr_path [ Unix.O_WRONLY; Unix.O_TRUNC ] (fun stderr ->
                let env = Unix.environment () |> Array.to_list
                  |> List.filter (fun entry -> not (String.starts_with ~prefix:"OCAMLRUNPARAM=" entry))
                  |> fun entries -> Array.of_list ("OCAMLRUNPARAM=b,l=32768" :: entries)
                in
                let pid = Unix.create_process_env command (Array.of_list (command :: args)) env
                    stdin stdout stderr
                in
                snd (Unix.waitpid [] pid))))
        in
        let code = match status with
          | Unix.WEXITED code -> code
          | Unix.WSIGNALED signal | Unix.WSTOPPED signal ->
              Alcotest.failf "command received signal %d; stderr: %s" signal (read stderr_path)
        in
        { code; stdout = read stdout_path; stderr = read stderr_path })))

let contains text fragment =
  let rec search i =
    i + String.length fragment <= String.length text
    && (String.sub text i (String.length fragment) = fragment || search (i + 1))
  in
  search 0

let check_contains fragment text = Alcotest.(check bool) fragment true (contains text fragment)
let check_absent fragment text = Alcotest.(check bool) fragment false (contains text fragment)

let check_code code output =
  Alcotest.(check int) ("exit status; stderr: " ^ output.stderr) code output.code

let check_silent_stderr output = Alcotest.(check string) "stderr" "" output.stderr

let tests command invoice ordering =
  let run = invoke command in
  [
    ("reports",
     [
       test "passing stdin reports default seed, positions and quotas" (fun () ->
         let output = run ~input:{|spec example { ensure 'true },
spec generated { x = some(Num), ensure x == x }
|} [] in
         check_code 0 output;
         check_silent_stderr output;
         Alcotest.(check string) "stdout"
           {|Seed: 0
PASS spec "example" at <stdin>:1:1 (1 case)
PASS spec "generated" at <stdin>:2:1 (100 cases)
|} output.stdout);
       test "failing stdin reports inputs and still runs later specs" (fun () ->
         let output = run ~input:{|spec fails {
  n = some(Num),
  ensure n == 0
},
spec later { ensure 'true }
|} [] in
         check_code 1 output;
         check_silent_stderr output;
         Alcotest.(check string) "stdout"
           {|Seed: 0
FAIL spec "fails" at <stdin>:1:1 (case 3/100; 2 completed)
  ensure at <stdin>:3:3 returned 'false
  inputs:
    n = 1 (some at <stdin>:2:7)
PASS spec "later" at <stdin>:5:1 (1 case)
|} output.stdout);
       test "file paths, including spaces, are retained in reports" (fun () ->
         with_file "spec file { ensure 'true }" (fun path ->
           let output = run [ "--seed"; "-42"; path ] in
           check_code 0 output;
           check_silent_stderr output;
           Alcotest.(check string) "stdout"
             (Printf.sprintf "Seed: -42\nPASS spec \"file\" at %s:1:1 (1 case)\n" path) output.stdout;
           Alcotest.(check string) "flag after path" output.stdout
             (run [ path; "--seed"; "-42" ]).stdout;
           check_code 0 (run [ "--"; path ])));
       test "no specs succeeds for empty input and initialized files" (fun () ->
         List.iter (fun input ->
           let output = run ~input [] in
           check_code 0 output;
           check_silent_stderr output;
           Alcotest.(check string) "stdout" "Seed: 0\n0 specs\n" output.stdout)
           [ ""; "local = 1" ]);
       test "explicit zero and repeated signed seeds replay" (fun () ->
         let input = "spec replay { x = some(?A), xs = some([{ value: A, ..?R }]), ensure 'false }" in
         let default = run ~input [] in
         check_code 1 default;
         Alcotest.(check string) "explicit default" default.stdout
           (run ~input [ "--seed"; "0" ]).stdout;
         let first = run ~input [ "--seed"; "-123" ] in
         let second = run ~input [ "--seed"; "-123" ] in
         check_code 1 first;
         check_code 1 second;
         check_silent_stderr first;
         Alcotest.(check string) "replay" first.stdout second.stdout;
         check_contains "Seed: -123\n" first.stdout);
     ]);
    ("arguments",
     [
       test "signed decimal seeds include both int64 boundaries" (fun () ->
         List.iter (fun (seed, canonical) ->
           let output = run [ "--seed"; seed ] in
           check_code 0 output;
           check_silent_stderr output;
           Alcotest.(check string) seed ("Seed: " ^ canonical ^ "\n0 specs\n") output.stdout)
           [ "0", "0"; "-0", "0"; "+42", "42"; "00042", "42"; "-1", "-1";
             "-9223372036854775808", "-9223372036854775808";
             "9223372036854775807", "9223372036854775807" ]);
       test "invalid seeds and usage exit 2 before opening or reading input" (fun () ->
         let invalid_seeds =
           [ ""; "+"; "-"; " 1"; "1 "; "1\n"; "0x10"; "0o10"; "0b10"; "1_000";
             "1.0"; "1e2"; "--other"; "9223372036854775808"; "-9223372036854775809";
             "18446744073709551615" ]
         in
         List.iter (fun args ->
           let output = run ~input:"invalid source!" args in
           check_code 2 output;
           Alcotest.(check string) "no report" "" output.stdout;
           check_contains "Error: " output.stderr;
           check_contains "usage: duetto-test [--seed <signed-64-bit-decimal>] [--max-depth <nonnegative-integer>] [file.duetto]" output.stderr;
           check_absent "Fatal error" output.stderr)
           ([ [ "--seed" ]; [ "--unknown" ]; [ "one.duetto"; "two.duetto" ];
              [ "--seed"; "1"; "--seed"; "2" ]; [ "--"; "one.duetto"; "two.duetto" ] ]
            @ List.map (fun seed -> [ "--seed"; seed; "missing.duetto" ]) invalid_seeds));
     ]);
    ("diagnostics",
     [
       test "warnings are ordered once on stderr" (fun () ->
         let output = run ~input:{|Bool = 'a | 'a,
spec s {
  x = 'a,
  unused = case x { 'a -> 1, 'b -> 2 },
  ensure answer() == 1
},
answer: () -> case 'a { 'a -> 1, 'c -> 2 }|} [] in
         check_code 0 output;
         check_contains "PASS spec \"s\"" output.stdout;
         check_absent "Warning:" output.stdout;
         Alcotest.(check string) "stderr"
           {|Warning: The union at <stdin>:1:8 contains 'a more than once
Warning: The case at <stdin>:4:12 has a branch for 'b, which never reaches it
Warning: The case at <stdin>:7:15 has a branch for 'c, which never reaches it
|} output.stderr);
       test "lexer, parser, lowering and checking errors exit 1 on stderr" (fun () ->
         List.iter (fun (input, message) ->
           let output = run ~input [] in
           check_code 1 output;
           Alcotest.(check string) "no report" "" output.stdout;
           check_contains "Error: " output.stderr;
           check_contains "<stdin>:" output.stderr;
           check_contains message output.stderr;
           check_absent "Fatal error" output.stderr)
           [ "`", "Error:";
             "spec broken { ensure }", "Error:";
             "spec broken { ensure missing }", "Unknown name 'missing'";
             "spec broken { ensure 1 }", "has type Num";
             "read = () -> late, early = read(), late = 1", "used before it is initialized" ]);
       test "missing recipes and cycles are grounding errors; empty laws are vacuous" (fun () ->
         List.iter (fun (body, reason) ->
           let output = run ~input:body [] in
           check_code 1 output;
           Alcotest.(check string) "no report" "" output.stdout;
           check_contains reason output.stderr;
           check_absent "Fatal error" output.stderr)
           [ "spec missing { f = some((Num) -> Num) }", "no potential producer";
             "spec cycle { f = some((Num) -> Num), copied = f }", "ungrounded producers" ];
         let output = run ~input:"F: (Num) -> Num, spec `F` law { f = every(F) }" [] in
         check_code 0 output;
         check_contains "VACUOUS" output.stdout;
         check_contains "Outcome: PASS" output.stdout;
         check_contains "Warning:" output.stderr;
         check_contains "checked nothing" output.stderr);
       test "file diagnostics retain the path" (fun () ->
         with_file "spec broken { ensure missing }" (fun path ->
           let output = run [ path ] in
           check_code 1 output;
           Alcotest.(check string) "no report" "" output.stdout;
           check_contains (path ^ ":1:") output.stderr));
       test "missing files produce a diagnostic without a backtrace" (fun () ->
         with_file "" (fun path ->
           let missing = path ^ ".missing" in
           let output = run [ missing ] in
           check_code 1 output;
           Alcotest.(check string) "no report" "" output.stdout;
           check_contains ("Error: " ^ missing) output.stderr;
           check_absent "Fatal error" output.stderr;
           check_absent "Raised at" output.stderr));
       test "generation errors use stdout and allow later specs" (fun () ->
         let output = run ~input:
             "spec empty { x = some(Never) },\nspec later { ensure 'true }" [] in
         check_code 1 output;
         check_silent_stderr output;
         check_contains "ERROR spec \"empty\"" output.stdout;
         check_contains "generation error at <stdin>:1:" output.stdout;
         check_contains "uninhabited type at x" output.stdout;
         check_contains "PASS spec \"later\"" output.stdout);
       test "runtime spec errors use stdout and allow later specs" (fun () ->
         let output = run ~input:
             "spec runtime { loop = () -> 1 + loop(), n = some(Num), ensure loop() == n },\nspec later { ensure 'true }" [] in
         check_code 1 output;
         check_silent_stderr output;
         check_contains "ERROR spec \"runtime\"" output.stdout;
         check_contains "runtime error: Evaluation at <stdin>:1:" output.stdout;
         check_contains "ran out of stack" output.stdout;
         check_contains "    n = 0 (some at <stdin>:1:" output.stdout;
         check_contains "PASS spec \"later\"" output.stdout);
       test "file initialization errors follow warnings and prevent reports" (fun () ->
         let output = run ~input:
             "Bool = 'a | 'a,\nloop = () -> 1 + loop(),\nbroken = loop(),\nspec skipped { ensure 'false }" [] in
         check_code 1 output;
         Alcotest.(check string) "no report" "" output.stdout;
         check_contains "Warning: The union at <stdin>:1:8 contains 'a more than once\nError: Evaluation" output.stderr;
         check_contains "ran out of stack" output.stderr;
         check_absent "Fatal error" output.stderr);
     ]);
    ("catalogue CLI",
     [
       test "Ordering acceptance fails with provenance, then passes when corrected" (fun () ->
         let output = run ["--seed"; "0"; "--max-depth"; "3"; ordering] in
         check_code 1 output;
         check_silent_stderr output;
         List.iter (fun fragment -> check_contains fragment output.stdout)
           [ "FAIL spec \"`Ordering` is reflexive\""; "PASS spec \"nearby construction\"";
             "from spec \"nearby construction\""; "binding ordering"; "case 1";
             "used by spec \"equal tiers compare equal\""; "shares this value with the failed law" ];
         let replay = run [ordering] in
         Alcotest.(check string) "default settings replay" output.stdout replay.stdout;
         let fixed = read ordering |> String.split_on_char '\n' |> List.map (fun line ->
           if contains line "# BUG" then "    'high -> case b { 'low -> 'gt, 'high -> 'eq },"
           else line) |> String.concat "\n" in
         with_file fixed (fun path ->
           let output = run [path] in
           check_code 0 output;
           check_silent_stderr output;
           check_contains "Outcome: PASS" output.stdout;
           check_absent "FAIL" output.stdout));
       test "invalid depths exit 2 before opening the input" (fun () ->
         List.iter (fun args ->
           let output = run ~input:"invalid!" (args @ ["missing.duetto"]) in
           check_code 2 output;
           Alcotest.(check string) "no report" "" output.stdout;
           check_contains "Error:" output.stderr;
           check_contains "usage:" output.stderr)
           ([ ["--max-depth"]; ["--max-depth"; "1"; "--max-depth"; "2"] ] @
            List.map (fun value -> ["--max-depth"; value])
              [""; "-1"; "+1"; " 1"; "1 "; "0x10"; "1_0"; "1.5"; "999999999999999999999999999"]));
       test "depth controls admission; replay retains the explicit limit" (fun () ->
         let source = {|F(A): (A) -> A, G(A): { run: (A) -> A }, id: x -> x + 0,
spec seed { f = id, ensure f(0) == 0 },
spec wrap { f = some(F(Num)), box = { run: f } },
spec use { box = some(G(Num)), ensure box.run(2) == 2 }|} in
         with_file source (fun path ->
           let limited = run [path; "--seed"; "-42"; "--max-depth"; "0"] in
           check_code 3 limited;
           check_silent_stderr limited;
           check_contains "needs depth 1 (limit 0)" limited.stdout;
           check_contains "--seed -42 --max-depth 0" limited.stdout;
           let replay = run ["--max-depth"; "0"; "--seed"; "-42"; "--"; path] in
           Alcotest.(check string) "replay" limited.stdout replay.stdout;
           let passing = run ["--max-depth"; "1"; path] in
           check_code 0 passing;
           check_contains "Outcome: PASS" passing.stdout;
           let default = run [path] in
           check_code 0 default;
           check_contains "Max recipe depth: 3" default.stdout));
       test "fixture-only production is inconclusive, distinct from failure and invalid arguments" (fun () ->
         let output = run ~input:"spec fixture { f = x -> x + 1 }, spec use { f = some((Num) -> Num) }" [] in
         check_code 3 output;
         check_silent_stderr output;
         check_contains "fixture reaches a spec function" output.stdout;
         check_contains "Outcome: INCONCLUSIVE" output.stdout);
       test "unchecked laws name their subjects and successful consumer assumptions" (fun () ->
         let source = {|F(A): (A) -> A, G(A): { run: (A) -> A }, id: x -> x + 0,
spec seed { f = id, ensure f(0) == 0 },
spec use { f = some(F(Num)), ensure f(0) == 0 },
spec `F` law { f = every(F(?A)), g = some(G(A)) }|} in
         let output = run ~input:source [] in
         check_code 3 output;
         check_silent_stderr output;
         check_contains "unchecked obligation: f = recipe #0" output.stdout;
         check_contains "passed, assuming unchecked recipe #0" output.stdout;
         let failed = run ~input:(source ^ ", spec failure { ensure 'false }") [] in
         check_code 1 failed;
         check_contains "INCONCLUSIVE spec" failed.stdout;
         check_contains "Outcome: FAIL" failed.stdout);
       test "runtime warnings follow checking warnings once" (fun () ->
         let output = run ~input:"Duplicate = 'a | 'a, F: (Num) -> Num, spec `F` law { f = every(F) }" [] in
         check_code 0 output;
         let lines = String.split_on_char '\n' output.stderr |> List.filter ((<>) "") in
         Alcotest.(check int) "two warnings" 2 (List.length lines);
         check_contains "contains 'a more than once" (List.nth lines 0);
         check_contains "checked nothing" (List.nth lines 1));
     ]);
    ("invoice",
     [ test "every invoice spec passes with its expected quota" (fun () ->
         let output = run [ invoice ] in
         check_code 0 output;
         check_silent_stderr output;
         let lines = String.split_on_char '\n' output.stdout in
         Alcotest.(check string) "default seed" "Seed: 0" (List.hd lines);
         let summaries = List.filter (String.starts_with ~prefix:"PASS spec ") lines in
         Alcotest.(check int) "all specs pass" 13 (List.length summaries);
         Alcotest.(check (list bool)) "100-case quotas"
           [ false; true; false; false; false; false; true; false; true; true; true; false; false ]
           (List.map (String.ends_with ~suffix:"(100 cases)") summaries);
         List.iter (fun line -> check_contains (" at " ^ invoice ^ ":") line) summaries;
         check_absent "FAIL" output.stdout;
         check_absent "ERROR" output.stdout) ]);
  ]

let () =
  match Array.to_list Sys.argv with
  | program :: "--command" :: command :: "--invoice" :: invoice :: "--ordering" :: ordering :: args ->
      Alcotest.run ~argv:(Array.of_list (program :: args)) "run CLI" (tests command invoice ordering)
  | _ ->
      prerr_endline "usage: test_run_cli --command <duetto-test> --invoice <invoice.duetto> --ordering <ordering.duetto> [Alcotest arguments]";
      exit 2
