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
  | Closed | Rigid_row _ -> invalid_arg "rvar_of"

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

  (* ---- Label sets and Never (formal core, section 3.2) ---- *)
  let at line column = { Duetto.Position.filename = ""; line; column } in
  let case line column = { at = at line column; signature = None } in
  let lvar_of = function
    | Labels l -> l
    | _ -> invalid_arg "lvar_of"
  in
  check "Never" Never "Never";
  check "a label set prints its lower bound, in arrival order"
    (fresh_labels ~lower:[ ("lt", at 1 1); ("eq", at 1 5); ("gt", at 1 9) ] ())
    "'lt | 'eq | 'gt";
  check "the lower bound, even with an upper bound"
    (fresh_labels ~lower:[ ("a", at 1 1) ] ~upper:[ ([ "a"; "b" ], case 2 1) ] ())
    "'a";
  check "the upper bound, when nothing flows in"
    (fresh_labels ~upper:[ ([ "a"; "b" ], case 2 1) ] ())
    "'a | 'b";
  check "the upper bound is the intersection, in the first set's order"
    (fresh_labels ~upper:[ ([ "a"; "b"; "c" ], case 2 1); ([ "c"; "a" ], case 3 1) ] ())
    "'a | 'c";
  check "a variable, when unbounded" (Function ([fresh_labels ()], Num)) "(?X) -> Num";
  check "a label set as a parameter"
    (Function ([fresh_labels ~upper:[ ([ "true"; "false" ], case 1 1) ] ()], Num))
    "('true | 'false) -> Num";

  (* A merged variable stands for the one it was merged with. *)
  let a = fresh_labels ~lower:[ ("a", at 1 1) ] () in
  let b = fresh_labels ~lower:[ ("a", at 1 1); ("b", at 1 5) ] () in
  (lvar_of a).label_link <- Some (lvar_of b);
  check "a merged label set" (List a) "['a | 'b]";
  if lower_bound (lvar_of a) <> [ "a"; "b" ] then fail "lower_bound follows merges" "  wrong bound";
  let unbounded = fresh_labels () in
  if upper_bound (lvar_of unbounded) <> None then fail "no upper bound means any label" "  bounded";

  (* ---- Rigid variables (formal core, section 5.2) ---- *)
  let a = fresh_rigid ~name:"A" ~scope:"this spec" in
  check "a rigid variable prints as written" (Function ([a], a)) "(A) -> A";
  check "next to a flexible one" (let x = var () in Function ([a; x], x)) "(A, ?X) -> X";
  check "a named rigid row"
    (let r = fresh_rigid_row ~name:"R" ~lacks:(Names.of_list ["a"]) ~scope:"this spec" () in
     Function ([Record ([ ("a", Num) ], r)], Record ([], r)))
    "({ a: Num, ..R }) -> { ..R }";
  check "an anonymous rigid row"
    (Record ([ ("name", String) ], fresh_rigid_row ~lacks:(Names.of_list ["name"]) ~scope:"this spec" ()))
    "{ name: String, .. }";

  if !failures > 0 then exit 1 else print_endline "ty tests passed"
