open Duetto.Ty
module U = Duetto.Unify

let failures = ref 0

let fail name fmt =
  incr failures;
  Printf.printf ("FAIL %s\n" ^^ fmt ^^ "\n") name

let var ?(level = 0) () = fresh_var ~level

let tvar_of t =
  match t with
  | Var v -> v
  | _ -> invalid_arg "tvar_of"

let describe = function
  | U.Clash (e, a) -> Printf.sprintf "clash: %s vs %s" (to_string e) (to_string a)
  | U.Infinite (_, t) -> Printf.sprintf "infinite: %s" (to_string t)
  | U.Arity (e, a) -> Printf.sprintf "arity: %d vs %d" e a

(* [unify e a] must succeed, after which each type in [after] must print
   as given. *)
let check name e a after =
  match U.unify e a with
  | () ->
      List.iter
        (fun (t, expected) ->
          let actual = to_string t in
          if actual <> expected then fail name "  expected: %s\n  actual:   %s" expected actual)
        after
  | exception U.Error f -> fail name "  expected success\n  actual: %s" (describe f)

let check_failure name e a expected =
  match U.unify e a with
  | () -> fail name "  expected: %s\n  actual: success" expected
  | exception U.Error f ->
      let actual = describe f in
      if actual <> expected then fail name "  expected: %s\n  actual:   %s" expected actual

let fn params result = Function (params, result)

let () =
  check "equal types" Num Num [];
  check_failure "different types" Num String "clash: Num vs String";
  check_failure "the clash is reported where the types differ"
    (List (List Num)) (List (List String)) "clash: Num vs String";
  check_failure "the order is expected, then actual" (List String) Num "clash: [String] vs Num";

  let x = var () in
  check "a variable is bound" x Num [ (x, "Num") ];
  let x = var () in
  check "on either side" Num x [ (x, "Num") ];
  let x = var () in
  check "a variable with itself" x x [ (x, "?X") ];

  let x = var () and y = var () in
  check "two variables become one" x y [ (fn [x] y, "(?X) -> X") ];
  U.unify y String;
  check "and are bound together" Num Num [ (x, "String") ];

  let x = var () and y = var () in
  check "functions" (fn [x] x) (fn [Num] y) [ (y, "Num") ];
  check_failure "arity" (fn [Num] Num) (fn [Num; Num] Num) "arity: 1 vs 2";
  check_failure "a parameter that differs" (fn [Num] Num) (fn [String] Num) "clash: Num vs String";
  check_failure "a result that differs" (fn [Num] Num) (fn [Num] String) "clash: Num vs String";

  let x = var () in
  check_failure "infinite list" x (List x) "infinite: [?X]";
  let x = var () in
  check_failure "infinite function, as in x -> x(x)" x (fn [x] Num) "infinite: (?X) -> Num";
  let x = var () in
  check_failure "infinite, through a record" x (Record ([ ("a", x) ], Closed)) "infinite: { a: ?X }";

  (* Levels: a variable reachable from a shallower one moves up to its
     level, so that it is not generalized where that one cannot be. *)
  let shallow = var ~level:1 () and deep = var ~level:5 () in
  U.unify shallow (List deep);
  if (tvar_of deep).level <> 1 then fail "binding lowers the levels inside" "  level %d" (tvar_of deep).level;

  let shallow = var ~level:1 () and deep = var ~level:5 () in
  U.unify deep shallow;
  let merged = match repr deep with Var v -> v | _ -> invalid_arg "merged" in
  if merged.level <> 1 then fail "merging keeps the shallower level" "  level %d" merged.level;

  let shallow = var ~level:1 () and deep = var ~level:5 () in
  U.unify shallow deep;
  let merged = match repr shallow with Var v -> v | _ -> invalid_arg "merged" in
  if merged.level <> 1 then fail "merging keeps the shallower level, either way" "  level %d" merged.level;

  let r = fresh_row ~level:5 ~lacks:(Names.of_list ["a"]) in
  let shallow = var ~level:1 () in
  U.unify shallow (Record ([ ("a", Num) ], r));
  (match r with
   | Row_var rv when rv.row_level = 1 -> ()
   | _ -> fail "binding lowers the levels of rows inside" "  level not lowered");

  (* A generalized variable must be copied before it is unified. *)
  let generic = var ~level:generic_level () in
  (match U.unify generic Num with
   | () -> fail "a generalized variable is not bound" "  it was bound"
   | exception Invalid_argument _ -> ()
   | exception U.Error _ -> fail "a generalized variable is not bound" "  unification failed instead");

  if !failures > 0 then exit 1 else print_endline "unify tests passed"
