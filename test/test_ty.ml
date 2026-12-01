open Duetto.Ty

let failures = ref 0

let fail name fmt =
  incr failures;
  Printf.printf ("FAIL %s\n" ^^ fmt ^^ "\n") name

let check name t expected =
  let actual = to_string t in
  if actual <> expected then fail name "  expected: %s\n  actual:   %s" expected actual

let var () = fresh_var ~level:0

let tvar_of = function
  | Var v -> v
  | _ -> invalid_arg "tvar_of"

let rvar_of = function
  | Row_var r -> r
  | Closed -> invalid_arg "rvar_of"

let () =
  check "Num" Num "Num";
  check "a variable" (var ()) "?X";
  check "a variable occurring twice"
    (let x = var () in Function ([x; x], x))
    "(?X, X) -> X";
  check "two variables"
    (let x = var () and y = var () in Function ([x; y], x))
    "(?X, ?Y) -> X";
  check "zero arguments" (Function ([Record ([], Closed)], Num)) "() -> Num";

  (* A bound variable stands for its binding. *)
  let x = var () in
  (tvar_of x).link <- Some Num;
  check "a bound variable" (List x) "[Num]";

  (* A chain of links is followed to the end, and shortened. *)
  let a = var () and b = var () in
  (tvar_of a).link <- Some b;
  (tvar_of b).link <- Some String;
  check "a chain of links" a "String";
  if (tvar_of a).link <> Some String then fail "a chain is shortened" "  a still links to b";

  (* A bound row stands for its fields and its own row. *)
  let r = fresh_row ~level:0 ~lacks:(Names.of_list ["a"]) in
  (rvar_of r).row_link <- Some ([ ("b", String) ], Closed);
  check "a bound row" (Record ([ ("a", Num) ], r)) "{ a: Num, b: String }";

  let r1 = fresh_row ~level:0 ~lacks:(Names.of_list ["a"]) in
  let r2 = fresh_row ~level:0 ~lacks:(Names.of_list ["a"; "b"]) in
  (rvar_of r1).row_link <- Some ([ ("b", String) ], r2);
  let open_record = Record ([ ("a", Num) ], r1) in
  check "a row bound to an open row" open_record "{ a: Num, b: String, .. }";
  (* The lacks set printed is that of the row the record ends with. *)
  let scheme = to_scheme open_record in
  let expected = [ ((rvar_of r2).row_id, [ "a"; "b" ]) ] in
  if scheme.lacks <> expected then fail "lacks of the final row" "  wrong lacks set";

  check "a shared row"
    (let r = fresh_row ~level:0 ~lacks:(Names.of_list ["a"]) in
     Function ([Record ([ ("a", Num) ], r)], Record ([], r)))
    "({ a: Num, ..?R }) -> { ..R }";

  if !failures > 0 then exit 1 else print_endline "ty tests passed"
