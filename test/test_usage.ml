open Duetto.Ty
module U = Duetto.Usage

let failures = ref 0

let fail name fmt =
  incr failures;
  Printf.printf ("FAIL %s\n" ^^ fmt ^^ "\n") name

(* Usages printed together, with one naming, as in a usage column of the
   formal core's tables. *)
let check name ts expected =
  let actual = U.to_strings ts in
  if actual <> expected then
    fail name "  expected: %s\n  actual:   %s" (String.concat "  /  " expected)
      (String.concat "  /  " actual)

let () =
let at line column = { Duetto.Position.filename = ""; line; column } in
let case = { at = at 9 9; signature = None } in
let var () = fresh_var ~level:1 in
let empty () = fresh_empty_origin_var ~level:1 in
let unit = Record ([], Closed) in
let fn params result = Function (params, result) in
let rigid name = fresh_rigid ~name ~scope:"this spec" in
let lower labels = fresh_labels ~lower:(List.map (fun l -> (l, at 1 1)) labels) () in
let names = Names.of_list in

(* ---- The notation of the formal core's section 8 ---- *)
check "A1" [ fn [ unit ] Num ] [ "() -> Num" ];
check "A2" [ fn [ Record ([ ("name", String) ], Closed) ] String ] [ "({ name: String | \u{2205} }) -> String" ];
check "A3"
  [ fn [ Record ([ ("name", String) ], fresh_rigid_row ~lacks:(names [ "name" ]) ~scope:"this spec" ()) ] String ]
  [ "({ name: String | \u{3c1}\u{302} }) -> String" ];
let a = rigid "A" in
check "A4" [ fn [ a ] a ] [ "(\u{e2}) -> \u{e2}" ];
check "A6" [ fn [ lower [ "true" ] ] Num; fn [ lower [ "false" ] ] Num ]
  [ "(({'true}, \u{22a4})) -> Num"; "(({'false}, \u{22a4})) -> Num" ];
(* Rigid variables from different specs are distinct, and the naming is
   shared, as in the table. *)
let a = rigid "A" and b = rigid "A" and c = rigid "B" in
check "A7" [ fn [ a; a ] a; fn [ b; c ] b ] [ "(\u{e2}, \u{e2}) -> \u{e2}"; "(b\u{302}, \u{109}) -> b\u{302}" ];
check "A8" [ fn [ List Num ] (List (var ())); fn [ List Num ] (List Num) ] [ "([Num]) -> [\u{3b1}]"; "([Num]) -> [Num]" ];
check "A11"
  [ fn [ fresh_labels ~lower:[ ("a", at 1 1) ] ~upper:[ ([ "a"; "b" ], case) ] () ] Num ]
  [ "(({'a}, {'a, 'b})) -> Num" ];
check "A13"
  [ fn [ unit ] (Record ([ ("compare", fn [ Num; Num ] (lower [ "eq"; "lt" ])) ], fresh_row ~level:1 ~lacks:(names [ "compare" ]))) ]
  [ "() -> { compare: (Num, Num) -> ({'eq, 'lt}, \u{22a4}) | \u{3c1} }" ];
check "A15"
  [
    fn [ Num; Num ] (Record ([ ("div", Num) ], fresh_row ~level:1 ~lacks:(names [ "div" ])));
    fn [ Num; Num ] (Record ([ ("mod", Num) ], fresh_row ~level:1 ~lacks:(names [ "mod" ])));
  ]
  [ "(Num, Num) -> { div: Num | \u{3c1}1 }"; "(Num, Num) -> { mod: Num | \u{3c1}2 }" ];
check "a label set nothing flows into" [ fresh_labels ~upper:[ ([ "a" ], case) ] () ] [ "(\u{2205}, {'a})" ];
check "an empty record that is not a parameter" [ fn [ Num ] unit ] [ "(Num) -> { | \u{2205} }" ];

(* ---- Defaulting empty lists to Never (formal core, section 5.3) ---- *)
check "A9: an empty list observed in a result" [ U.freeze (fn [ unit ] (List (empty ()))) ] [ "() -> [Never]" ];
check "not in a parameter" [ U.freeze (fn [ List (empty ()) ] Num) ] [ "([\u{3b1}]) -> Num" ];
let e = empty () in
check "not if it also occurs in a parameter" [ U.freeze (fn [ List e ] (List e)) ] [ "([\u{3b1}]) -> [\u{3b1}]" ];
check "not if it does not come from an empty list, as in R16" [ U.freeze (fn [ unit ] (List (var ()))) ]
  [ "() -> [\u{3b1}]" ];
(* Each usage is judged on its own, even when two usages share the
   variable: this is why usages are copied. *)
let e = empty () in
check "each usage on its own" [ U.freeze (fn [ unit ] (List e)); U.freeze (fn [ List e ] Num) ]
  [ "() -> [Never]"; "([\u{3b1}]) -> Num" ];

(* The mark survives merging, in either direction. *)
let e = empty () and x = var () in
Duetto.Unify.unify e x;
check "merged into a plain variable" [ U.freeze (fn [ unit ] (List x)) ] [ "() -> [Never]" ];
let e = empty () and x = var () in
Duetto.Unify.unify x e;
check "merged with a plain variable" [ U.freeze (fn [ unit ] (List x)) ] [ "() -> [Never]" ];
(* An empty list literal sets the mark. *)
let core, _ = Duetto.Lower.file (Duetto.Parse.parse (Lexing.from_string "e = () -> []")) in
let t = Duetto.Infer.infer (Duetto.Infer.empty_env ()) (List.hd core.bindings).value in
check "from an empty list literal" [ U.freeze t ] [ "() -> [Never]" ];

(* ---- Frozen usages are independent and read-only ---- *)
let x = var () in
let frozen = U.freeze (fn [ x ] x) in
Duetto.Unify.unify x Num;
check "a frozen usage does not see later bindings" [ frozen ] [ "(\u{3b1}) -> \u{3b1}" ];
let l = lower [ "a" ] in
let frozen = U.freeze (fn [ l ] Num) in
(match l with Labels lv -> Duetto.Unify.add_lower lv "b" (at 2 2) | _ -> ());
check "nor later labels" [ frozen ] [ "(({'a}, \u{22a4})) -> Num" ];
(match U.freeze (var ()) with
 | t ->
     (match Duetto.Unify.unify t Num with
      | () -> fail "a frozen usage cannot be unified" "  it was"
      | exception Invalid_argument _ -> ()));

if !failures > 0 then exit 1 else print_endline "usage tests passed"
