open Duetto.Ty
module E = Duetto.Extract
open E.Path

let test name f = Alcotest.test_case name `Quick f

let elaborate src =
  fst (Duetto.Spec.file (fst (Duetto.Lower.file (Duetto.Parse.parse (Lexing.from_string src)))))

let step_to_string = function
  | Parameter i -> "parameter " ^ string_of_int i
  | Result -> "result"
  | Element -> "element"
  | Field f -> "field " ^ f

let reason_to_string = function
  | E.Unconstrained_type -> "unconstrained type"
  | E.Unconstrained_row -> "unconstrained row"
  | E.Empty_labels -> "empty labels"
  | E.Defaulted_result -> "defaulted result"
  | E.Label_bounds labels -> "unhandled: " ^ String.concat ", " labels
  | E.Record_fields -> "record fields disagree"
  | E.Field_types -> "field types disagree"

let outcome = Alcotest.testable
    (fun fmt -> function
       | Ok signature -> Format.fprintf fmt "signature %s" signature
       | Error (path, reason) -> Format.fprintf fmt "%s at %s"
           (reason_to_string reason) (String.concat "/" (List.map step_to_string path)))
    (=)

let summarize = function
  | Ok (c : E.candidate) -> Ok (Duetto.Scheme.to_string c.scheme)
  | Error (e : E.rejection) -> Error (e.path, e.reason)

let check_usages usages expected =
  (* Compare the actual graphs, not just their printed types: changing a
     link, bound, lacks set or provenance flag would violate freezing. *)
  let before = Marshal.to_string usages [] in
  let first = List.map summarize (E.candidates usages) in
  Alcotest.(check (list outcome)) "candidates" expected first;
  let second = List.map summarize (E.candidates usages) in
  Alcotest.(check (list outcome)) "repeatable" first second;
  Alcotest.(check string) "frozen usages unchanged" before (Marshal.to_string usages [])

let check name src field expected = test name (fun () ->
    let usages = elaborate src |> List.filter (fun (u : Duetto.Spec.usage) -> u.field.name = field) in
    check_usages usages expected)

let ok s = Ok s
let error path reason = Error (path, reason)

let at column = { Duetto.Position.filename = ""; line = 1; column }
let handler = { at = at 1; kind = Duetto.Diagnostic.Case }
let var () = fresh_var ~level:1
let labels ?(upper = []) lower =
  fresh_labels ~lower:(List.map (fun l -> (l, at 1)) lower)
    ~upper:(List.map (fun ls -> (ls, handler)) upper) ()
let record fields = Record (fields, fresh_row ~level:1 ~lacks:(Names.of_list (List.map fst fields)))
let exact fields = Record (fields, Closed)
let fn result = Function ([ exact [] ], result)
let rigid name = fresh_rigid ~name ~scope:"this spec"

let usage ?(spec = 0) ?(field = 0) ?(column = 1) ty : Duetto.Spec.usage =
  let loc = { Duetto.Ast.start_pos = at column; end_pos = at column } in
  { field = { id = field; name = "f"; loc }; spec; spec_title = "s";
    at = at column; ty = Duetto.Usage.freeze ty }

let built usages i =
  match E.candidate ~usages (List.nth usages i) with
  | Ok c -> c
  | Error e -> Alcotest.failf "%s" (reason_to_string e.reason)

let prepare src =
  let core = fst (Duetto.Lower.file (Duetto.Parse.parse (Lexing.from_string src))) in
  core, fst (Duetto.Spec.file core)

let selected_signatures src =
  let core, usages = prepare src in
  let before = Marshal.to_string usages [] in
  let selected = E.file core usages in
  Alcotest.(check string) "selection preserves usages" before (Marshal.to_string usages []);
  List.map (fun (c : E.candidate) -> c.usage.field.name, Duetto.Scheme.to_string c.scheme) selected

let accepts name src expected = test name (fun () ->
    Alcotest.(check (list (pair string string))) "signatures" expected (selected_signatures src))

(* Extraction must fail with exactly [expected], and explaining the
   conflict must leave the frozen usages untouched. *)
let rejects name src expected = test name (fun () ->
    let core, usages = prepare src in
    let before = Marshal.to_string usages [] in
    (match E.file core usages with
     | _ -> Alcotest.fail "expected extraction conflict"
     | exception Duetto.Diagnostic.Error e ->
         Alcotest.(check string) "message" expected (Duetto.Diagnostic.string_of_error e));
    Alcotest.(check string) "failed selection preserves usages" before (Marshal.to_string usages []))

let exact_error name src expected = test name (fun () ->
    match selected_signatures src with
    | _ -> Alcotest.fail "expected error"
    | exception Duetto.Diagnostic.Error e ->
        Alcotest.(check string) "message" expected (Duetto.Diagnostic.string_of_error e))

let () =
  Alcotest.run "extract" [ ("formal core", [
    check "A1" "answer: () -> 0, spec A1 { x = answer(), ensure x == 42 }" "answer"
      [ ok "() -> Num" ];
    check "A2" "greet: p -> p.name, spec A2 { x = greet({ name: \"Ada\" }), ensure x == \"Hello, Ada\" }"
      "greet" [ ok "({ name: String }) -> String" ];
    (* Construction alone cannot choose between these candidates. 6b's
       matching must reject the first and select the generic second. *)
    check "A3: both candidates"
      "greet: p -> p.name, spec A3 { x = greet({ name: \"Ada\" }), ensure x == \"Hello, Ada\", p = some({ name: String, .. }), ensure greet(p) == \"Hello, \" ++ p.name }"
      "greet" [ ok "({ name: String }) -> String"; ok "({ name: String, .. }) -> String" ];
    check "A4" "identity: x -> x, spec A4 { x = some(?A), ensure identity(x) == x }" "identity"
      [ ok "(?X) -> X" ];
    check "A5: structure remains candidate-specific"
      "identity: x -> x, spec s { x = some(?A), ensure identity(x) == x, ensure identity(5) == 5 }"
      "identity" [ ok "(?X) -> X"; ok "(Num) -> Num" ];
    check "A6" "f: x -> 0, spec A6 { ensure f('true) == 1, ensure f('false) == 0 }" "f"
      [ ok "('true | 'false) -> Num"; ok "('true | 'false) -> Num" ];
    check "A8: a peer cannot fill the candidate's hole"
      "reverse: xs -> xs, spec s { xs = some([Num]), ensure length(reverse(xs)) == length(xs), ensure reverse([1, 2]) == [2, 1] }"
      "reverse" [ error [ Result; Element ] E.Unconstrained_type; ok "([Num]) -> [Num]" ];
    check "A9" "empty: () -> [], spec A9 { ensure empty() == [] }" "empty"
      [ ok "() -> [Never]" ];
    check "A11" "f: x -> 1, spec A11 { x = 'a, y = case x { 'a -> 1, 'b -> 2 }, ensure f(x) == 1 }" "f"
      [ ok "('a) -> Num" ];
    check "A12" "same: (a, b) -> a == b, spec A12 { ensure same(1, 1) == 'true, ensure same(1, 2) == 'false }"
      "same" [ ok "(Num, Num) -> 'true | 'false"; ok "(Num, Num) -> 'true | 'false" ];
    check "A13" "mk: () -> 0, spec A13 { c = mk(), ensure c.compare(1, 1) == 'eq, ensure c.compare(1, 2) == 'lt }"
      "mk" [ ok "() -> { compare: (Num, Num) -> 'eq | 'lt }" ];
    check "A15" "intdivmod: (a, b) -> 0, spec A15 { ensure intdivmod(7, 2).div == 3, ensure intdivmod(7, 2).mod == 1 }"
      "intdivmod" [ ok "(Num, Num) -> { div: Num, mod: Num }"; ok "(Num, Num) -> { div: Num, mod: Num }" ];
    check "R13" "f: x -> x, spec R13 { x = some(?A), y = f(x) }" "f"
      [ error [ Result ] E.Unconstrained_type ];
    check "R16" "reverse: xs -> xs, spec R16 { xs = some([Num]), ensure length(reverse(xs)) == length(xs) }"
      "reverse" [ error [ Result; Element ] E.Unconstrained_type ];
    check "R25" "load_settings: p -> 0, spec R25 { ensure load_settings(\"p\").size == 1, ensure load_settings(\"q\").size == \"big\" }"
      "load_settings" [ error [ Result; Field "size" ] E.Field_types; error [ Result; Field "size" ] E.Field_types ];
  ]); ("joins and completeness", [
    check "exact and open observations in one spec"
      "f: () -> 0, spec s { ensure f().theme == \"dark\", ensure f() == { theme: \"light\", size: 12 } }"
      "f" [ ok "() -> { theme: String, size: Num }"; ok "() -> { theme: String, size: Num }" ];
    check "an exact observation fixes the fields"
      "f: () -> 0, spec s { ensure f().color == \"red\", ensure f() == { size: 12 } }"
      "f" [ error [ Result ] E.Record_fields; error [ Result ] E.Record_fields ];
    check "different exact shapes cannot be joined"
      "f: () -> 0, spec s { ensure f() == { ok: 1 }, ensure f() == { err: \"e\" } }"
      "f" [ error [ Result ] E.Record_fields; error [ Result ] E.Record_fields ];
    check "field order is irrelevant"
      "f: () -> 0, spec s { ensure f() == { a: 1, b: \"s\" }, ensure f() == { b: \"t\", a: 2 } }"
      "f" [ ok "() -> { a: Num, b: String }"; ok "() -> { a: Num, b: String }" ];
    check "nested records join recursively"
      "f: () -> 0, spec s { ensure f().inner.a == 1, ensure f().inner.b == \"s\" }"
      "f" [ ok "() -> { inner: { a: Num, b: String } }"; ok "() -> { inner: { a: Num, b: String } }" ];
    check "labels within joined fields are joined"
      "f: () -> 0, spec s { ensure f().tag == 'a, ensure f().tag == 'b }"
      "f" [ ok "() -> { tag: 'a | 'b }"; ok "() -> { tag: 'a | 'b }" ];
    check "negative records keep their own shapes"
      "f: x -> 0, spec s { ensure f({ a: 1 }) == 0, ensure f({ a: 1, b: 2 }) == 0 }"
      "f" [ ok "({ a: Num }) -> Num"; ok "({ a: Num, b: Num }) -> Num" ];
    check "positive label upper bounds must all cover the join"
      "f: () -> 0, spec s { ensure f() == 'foo, ensure case f() { 'a -> 1, 'b -> 2 } == 1 }"
      "f" [ error [ Result ] (E.Label_bounds [ "foo" ]); error [ Result ] (E.Label_bounds [ "foo" ]) ];
    check "handled labels contribute to a positive position"
      "f: () -> 0, spec s { ensure case f() { 'a -> 1, 'b -> 2 } == 1 }"
      "f" [ ok "() -> 'a | 'b" ];
    check "some labels are sources"
      "f: x -> 0, spec s { x = some('a | 'b), ensure f(x) == 1 }"
      "f" [ ok "('a | 'b) -> Num" ];
    check "an entire defaulted result is not a never-returning function"
      "f: () -> 0, spec s { ensure [f()] == [] }"
      "f" [ error [ Result ] E.Defaulted_result ];
    check "passing a field to a field leaves it unconstrained"
      "apply: (f, x) -> f(x), g: x -> x, spec s { ensure apply(g, 1) == 1 }"
      "g" [ error [] E.Unconstrained_type ];
    test "labels with no bounds" (fun () ->
      check_usages [ usage (fn (labels [])) ] [ error [ Result ] E.Empty_labels ]);
    test "negative upper bounds alone do not constrain labels" (fun () ->
      check_usages [ usage (Function ([ labels ~upper:[ [ "a" ] ] [] ], Num)) ]
        [ error [ Parameter 0 ] E.Empty_labels ]);
    test "a peer can supply bounds to an empty label position" (fun () ->
      check_usages [ usage (fn (labels [])); usage (fn (labels [ "a" ])) ]
        [ ok "() -> 'a"; ok "() -> 'a" ]);
    test "effective upper bounds are intersections" (fun () ->
      check_usages [ usage (fn (labels ~upper:[ [ "a"; "b" ]; [ "a"; "c" ] ] [])) ]
        [ ok "() -> 'a" ]);
    test "flexible negative rows remain unconstrained" (fun () ->
      check_usages [ usage (Function ([ record [ "a", Num ] ], Num)) ]
        [ error [ Parameter 0 ] E.Unconstrained_row ]);
    test "callback parameters flip polarity twice" (fun () ->
      let callback tag name = Function ([ labels ~upper:[ [ "a"; "b" ] ] [ tag ]; record [ name, Num ] ], Num) in
      let make tag name = usage (Function ([ callback tag name ], Num)) in
      let expected = "(('a | 'b, { x: Num, y: Num }) -> Num) -> Num" in
      check_usages [ make "a" "x"; make "b" "y" ] [ ok expected; ok expected ]);
    test "returned function parameters are negative" (fun () ->
      let make tag = usage (fn (Function ([ labels ~upper:[ [ "a"; "b"; "extra" ] ] [ tag ] ], Num))) in
      check_usages [ make "a"; make "b" ]
        [ ok "() -> ('a | 'b) -> Num"; ok "() -> ('a | 'b) -> Num" ]);
    test "a flexible peer contributes no descendants" (fun () ->
      check_usages [ usage (var ()); usage (fn (record [ "a", Num ])) ]
        [ error [] E.Unconstrained_type; ok "() -> { a: Num }" ]);
    test "an existing joined field cannot have its hole filled" (fun () ->
      check_usages [ usage (fn (record [ "a", var () ])); usage (fn (record [ "a", Num ])) ]
        [ error [ Result; Field "a" ] E.Unconstrained_type; ok "() -> { a: Num }" ]);
    test "an added field is built from informative contributors" (fun () ->
      check_usages [ usage (fn (record [ "a", Num ])); usage (fn (record [ "b", var () ]));
                     usage (fn (record [ "b", String ])) ]
        [ ok "() -> { a: Num, b: String }"; error [ Result; Field "b" ] E.Unconstrained_type;
          ok "() -> { a: Num, b: String }" ]);
    test "an added field with only holes rejects the candidate" (fun () ->
      check_usages [ usage (fn (record [ "a", Num ])); usage (fn (record [ "b", var () ])) ]
        [ error [ Result; Field "b" ] E.Unconstrained_type; error [ Result; Field "b" ] E.Unconstrained_type ]);
    test "conflicts inside added fields retain their path" (fun () ->
      let make field = usage (fn (record [ field ])) in
      check_usages [ make ("a", Num); make ("b", List Num); make ("b", List String) ]
        (List.init 3 (fun _ -> error [ Result; Field "b"; Element ] E.Field_types)));
    test "a nested flexible row can absorb an exact parameter's fields" (fun () ->
      let make param = usage (fn (record [ "g", Function ([ param ], Num) ])) in
      let usages = [ make (exact [ "a", Num; "b", String ]); make (record [ "a", Num ]) ] in
      let c = built usages 0 in
      Alcotest.(check string) "signature" "() -> { g: ({ a: Num, b: String }) -> Num }"
        (Duetto.Scheme.to_string c.scheme));
    test "absorbing fields still respects flexible-row lacks" (fun () ->
      let make param = usage (fn (record [ "g", Function ([ param ], Num) ])) in
      let tail = fresh_row ~level:1 ~lacks:(Names.of_list [ "a"; "b" ]) in
      let usages = [ make (exact [ "a", Num; "b", String ]); make (Record ([ "a", Num ], tail)) ] in
      Alcotest.check outcome "lacks conflict" (error [ Result; Field "g"; Parameter 0 ] E.Field_types)
        (summarize (E.candidate ~usages (List.hd usages))));
  ]); ("scope and provenance", [
    test "joins do not cross spec or field boundaries" (fun () ->
      let usages = [ usage (fn (labels [ "a" ])); usage ~spec:1 (fn (labels [ "b" ]));
                     usage ~field:1 (fn (labels [ "c" ])) ] in
      check_usages usages [ ok "() -> 'a"; ok "() -> 'b"; ok "() -> 'c" ]);
    test "record joins do not cross spec boundaries" (fun () ->
      check_usages [ usage (fn (record [ "a", Num ])); usage ~spec:1 (fn (record [ "b", Num ])) ]
        [ ok "() -> { a: Num }"; ok "() -> { b: Num }" ]);
    test "the same rigid variable survives an added field" (fun () ->
      let a = rigid "A" in
      check_usages [ usage (Function ([ a ], record [ "one", a ]));
                     usage (Function ([ a ], record [ "two", a ])) ]
        [ ok "(?X) -> { one: X, two: X }"; ok "(?X) -> { one: X, two: X }" ]);
    test "distinct rigids with the same spelling stay distinct" (fun () ->
      let a = rigid "A" and b = rigid "A" in
      check_usages [ usage (Function ([ a; b ], a)) ] [ ok "(?X, ?Y) -> X" ]);
    test "rigid rows are preserved and prevent joining" (fun () ->
      let r = fresh_rigid_row ~name:"R" ~lacks:(Names.of_list [ "id"; "name" ]) ~scope:"this spec" () in
      let t = Record ([ "id", Num ], r) in
      let usages = [ usage (Function ([ t ], t)); usage (Function ([ t ], record [ "id", Num ])) ] in
      check_usages usages [ ok "({ id: Num, ..?R }) -> { id: Num, ..R }"; error [ Result ] E.Unconstrained_row ];
      let c = built usages 0 in
      Alcotest.(check (list (list string))) "all lacks retained" [ [ "id"; "name" ] ] (List.map snd c.scheme.lacks);
      Alcotest.(check int) "no joined rows" 0 (List.length c.joined_records));
    test "extra lacks from some survive extraction" (fun () ->
      let usages = elaborate
          "f: x -> 0, spec s { p = some({ name: String, ..?R }), q = some({ id: Num, ..R }), ensure f(q) == 0 }" in
      let c = built usages 0 in
      Alcotest.(check (list (list string))) "lacks" [ [ "id"; "name" ] ] (List.map snd c.scheme.lacks));
    test "joins and added fields retain their supplying usages" (fun () ->
      let usages = [ usage ~column:2 (fn (record [ "div", Num ]));
                     usage ~column:9 (fn (record [ "mod", Num ])) ] in
      let c = built usages 0 in
      Alcotest.(check bool) "joined result" true (List.mem [ Result ] c.joined_records);
      let origin = List.find (fun (o : E.origin) -> o.path = [ Result; Field "mod" ]) c.origins in
      Alcotest.(check (list int)) "mod's source" [ 9 ] (List.map (fun (u : Duetto.Spec.usage) -> u.at.column) origin.usages));
    test "empty-list provenance survives printing and construction" (fun () ->
      let usages = elaborate "keep: xs -> xs, spec s { xs = some([Num]), ensure keep(xs) == [] }" in
      ignore (Duetto.Usage.to_strings (List.map (fun (u : Duetto.Spec.usage) -> u.ty) usages));
      let c = built usages 0 in
      Alcotest.(check string) "signature" "([Num]) -> [Never]" (Duetto.Scheme.to_string c.scheme);
      match c.empty_lists with
      | [ origin ] ->
          Alcotest.(check bool) "element path" true (origin.path = [ Result; Element ]);
          Alcotest.(check bool) "source usage" true (List.hd origin.usages == List.hd usages)
      | _ -> Alcotest.fail "expected one empty-list origin");
    test "literal Never has no empty-list origin" (fun () ->
      let c = built [ usage (fn (List Never)) ] 0 in
      Alcotest.(check int) "no defaulting" 0 (List.length c.empty_lists));
    test "a rejection retains both conflicting usages" (fun () ->
      let usages = [ usage ~column:2 (fn (record [ "size", Num ]));
                     usage ~column:9 (fn (record [ "size", String ])) ] in
      match E.candidate ~usages (List.hd usages) with
      | Ok _ -> Alcotest.fail "expected a conflict"
      | Error e ->
          Alcotest.(check (list int)) "contributors" [ 2; 9 ]
            (List.map (fun (u : Duetto.Spec.usage) -> u.at.column) e.contributors));
  ]); ("selection", [
    accepts "A1" "answer: () -> 0, spec s { ensure answer() == 42 }" [ "answer", "() -> Num" ];
    accepts "A2" "greet: p -> 0, spec s { ensure greet({ name: \"Ada\" }) == \"Hello\" }"
      [ "greet", "({ name: String }) -> String" ];
    accepts "A3 selects the generic row"
      "greet: p -> 0, spec s { ensure greet({ name: \"Ada\" }) == \"Hello\", p = some({ name: String, .. }), ensure greet(p) == \"Hello\" }"
      [ "greet", "({ name: String, .. }) -> String" ];
    accepts "A4" "identity: x -> x, spec s { x = some(?A), ensure identity(x) == x }"
      [ "identity", "(?X) -> X" ];
    accepts "A5 across specs"
      "identity: x -> x, spec P { ensure identity(5) == 5 }, spec Q { x = some(?A), ensure identity(x) == x }"
      [ "identity", "(?X) -> X" ];
    accepts "A6" "f: x -> 0, spec s { ensure f('true) == 1, ensure f('false) == 0 }"
      [ "f", "('true | 'false) -> Num" ];
    accepts "A7 selects the more general relationship"
      "pick: (x, y) -> x, spec P { x = some(?A), ensure pick(x, x) == x }, spec Q { y = some(?A), z = some(?B), ensure pick(y, z) == y }"
      [ "pick", "(?X, ?Y) -> X" ];
    accepts "A7 with the specs reversed"
      "pick: (x, y) -> x, spec Q { y = some(?A), z = some(?B), ensure pick(y, z) == y }, spec P { x = some(?A), ensure pick(x, x) == x }"
      [ "pick", "(?X, ?Y) -> X" ];
    accepts "A8 skips the unconstrained candidate"
      "reverse: xs -> xs, spec P { xs = some([Num]), ensure length(reverse(xs)) == length(xs) }, spec Q { ensure reverse([1, 2]) == [2, 1] }"
      [ "reverse", "([Num]) -> [Num]" ];
    accepts "A9" "empty: () -> [], spec s { ensure empty() == [] }" [ "empty", "() -> [Never]" ];
    accepts "A11" "f: x -> 1, spec s { x = 'a, y = case x { 'a -> 1, 'b -> 2 }, ensure f(x) == 1 }"
      [ "f", "('a) -> Num" ];
    accepts "A12" "same: (a, b) -> a == b, spec s { ensure same(1, 1) == 'true, ensure same(1, 2) == 'false }"
      [ "same", "(Num, Num) -> 'true | 'false" ];
    accepts "A13" "mk: () -> 0, spec s { c = mk(), ensure c.compare(1, 1) == 'eq, ensure c.compare(1, 2) == 'lt }"
      [ "mk", "() -> { compare: (Num, Num) -> 'eq | 'lt }" ];
    accepts "A14 selects the complete result"
      "load_settings: n -> 0, spec P { ensure load_settings(\"p\").theme == \"dark\" }, spec Q { ensure load_settings(\"q\") == { theme: \"light\", size: 12 } }"
      [ "load_settings", "(String) -> { theme: String, size: Num }" ];
    accepts "A15" "intdivmod: (a, b) -> 0, spec s { ensure intdivmod(7, 2).div == 3, ensure intdivmod(7, 2).mod == 1 }"
      [ "intdivmod", "(Num, Num) -> { div: Num, mod: Num }" ];
    accepts "R14 must still pass extraction"
      "f: x -> 0, g: x -> 0, spec P { ensure f(1) == \"one\" }, spec Q { ensure g(2) == 4 }, spec R { ensure g(f(1)) == 4 }"
      [ "f", "(Num) -> String"; "g", "(Num) -> Num" ];
    accepts "generic agreement inside a joined field"
      "wrap: x -> { value: x }, spec s { x = some(?A), ensure wrap(x).value == x, ensure wrap(1).value == 1 }"
      [ "wrap", "(?X) -> { value: X }" ];
    accepts "generic agreement inside a joined field in reverse order"
      "wrap: x -> { value: x }, spec s { ensure wrap(1).value == 1, x = some(?A), ensure wrap(x).value == x }"
      [ "wrap", "(?X) -> { value: X }" ];
    accepts "generic agreement inside a nested joined field"
      "wrap: x -> 0, spec s { x = some(?A), ensure wrap(x).value == [x], ensure wrap(1).value == [1] }"
      [ "wrap", "(?X) -> { value: [X] }" ];
    accepts "generic row agreement inside a returned function"
      "mk: () -> 0, spec s { x = some({ a: Num, .. }), ensure mk().f(x) == 1, ensure mk().f({ a: 2, b: \"s\" }) == 2 }"
      [ "mk", "() -> { f: ({ a: Num, .. }) -> Num }" ];
    accepts "only public fields need signatures"
      "local = x -> x, f: x -> local(x), spec s { ensure f(1) == 1 }"
      [ "f", "(Num) -> Num" ];
    accepts "an empty file has no signatures" "" [];
    test "first compatible candidate wins" (fun () ->
      let core, usages = prepare "f: x -> x, spec P { ensure f(1) == 1 }, spec Q { ensure f(2) == 2 }" in
      let c = List.hd (E.file core usages) in
      Alcotest.(check bool) "first usage" true (c.usage == List.hd usages));
    test "selected metadata survives" (fun () ->
      let core, usages = prepare "empty: () -> [], spec s { ensure empty() == [] }" in
      let c = List.hd (E.file core usages) in
      Alcotest.(check bool) "empty-list origin" true
        (List.exists (fun (o : E.origin) -> o.path = [ Result; Element ]) c.empty_lists));
    test "file output follows declaration order" (fun () ->
      Alcotest.(check (list (pair string string))) "ordered fields"
        [ "f", "(Num) -> Num"; "g", "(String) -> String" ]
        (selected_signatures "f: x -> x, g: x -> x, spec s { ensure g(\"s\") == \"s\", ensure f(1) == 1 }"));
  ]); ("extraction conflicts", [
    (* Every extraction-stage case of the formal core's section 8.2, with
       the kind of message it asks for. *)
    rejects "R1: concrete uses that differ" "f: x -> x, spec s { ensure f(1) == 1, ensure f(\"a\") == \"a\" }"
      "The uses of parameter 1 of 'f' have different types: Num in spec 's' (:1:28) and String in spec 's' (:1:46), and none is generic; did you mean some(?A)?";
    rejects "R2: exact records for one parameter" "greet: p -> 0, spec s { ensure greet({ name: \"Ada\" }) == \"Hi\", ensure greet({ name: \"Ada\", age: 3 }) == \"Hi\" }"
      "Spec 's' (:1:32) passes { name: String } and spec 's' (:1:71) passes { name: String, age: Num } to parameter 1 of 'greet'; records are exact, so neither fits the other";
    rejects "R3: a use the generic one does not cover" "rev: xs -> xs, spec P { xs = some([?A]), ensure rev(xs) == xs }, spec Q { ensure rev(1) == 1 }"
      "Spec 'Q' (:1:82) uses 'rev' as (Num) -> Num, which does not fit ([?X]) -> [X] from spec 'P' (:1:49)";
    rejects "R7: a case that does not handle an observed label" "f: x -> 0, spec P { ensure f(1) == 'foo }, spec Q { ensure case f(2) { 'a -> 1, 'b -> 2 } == 1 }"
      "The case in spec 'Q' (:1:60) does not handle 'foo, which spec 'P' (:1:28) observes at the result of 'f'";
    rejects "R10: a broken relationship" "pick: (x, y) -> x, spec P { x = some(?A), ensure pick(x, x) == x }, spec Q { ensure pick(1, \"a\") == 1 }"
      "Spec 'P' (:1:50) states that parameter 1 and parameter 2 of 'pick' have the same type, but spec 'Q' (:1:85) uses Num and String there";
    rejects "R11: generic in different parameters" "const_: (x, y) -> x, spec P { x = some(?A), ensure const_(x, 1) == x }, spec Q { y = some(?B), ensure const_(1, y) == 1 }"
      "Spec 'P' is generic in parameter 1 of 'const_' and spec 'Q' is generic in parameter 2 of 'const_'; neither use is more general than the other, so one spec must be generic in both";
    rejects "R13: an unconstrained result" "f: x -> x, spec s { x = some(?A), y = f(x) }"
      "The most general use of 'f', in spec 's' (:1:39), does not constrain its result; add an ensure that does";
    rejects "R16: unconstrained elements" "reverse: xs -> xs, spec s { xs = some([Num]), ensure length(reverse(xs)) == length(xs) }"
      "The most general use of 'reverse', in spec 's' (:1:61), does not constrain the elements of its result; add an ensure that does";
    rejects "R23: a field the complete result lacks" "load_settings: p -> 0, spec P { ensure load_settings(\"p\").color == \"red\" }, spec Q { ensure load_settings(\"q\") == { theme: \"light\", size: 12 } }"
      "Spec 'P' (:1:40) observes the field 'color' of the result of 'load_settings', but spec 'Q' (:1:93) observes the whole record, which has no 'color'";
    rejects "R24: two different whole results" "f: x -> 0, spec P { ensure f(1) == { ok: 1 } }, spec Q { ensure f(0) == { err: \"zero\" } }"
      "Specs observe different whole records at the result of 'f': { ok: Num } in spec 'P' (:1:28) and { err: String } in spec 'Q' (:1:65); a record has one set of fields";
    rejects "R25: one spec, two types for a field" "load_settings: p -> 0, spec s { ensure load_settings(\"p\").size == 1, ensure load_settings(\"q\").size == \"big\" }"
      "Spec 's' observes field 'size' of the result of 'load_settings' with different types: Num at :1:40 and String at :1:77";
    rejects "R26: labels passed by different specs" "f: x -> 0, spec P { ensure f('true) == 1 }, spec Q { ensure f('false) == 0 }"
      "Spec 'P' passes 'true and spec 'Q' passes 'false to parameter 1 of 'f'; one spec must pass both, or use some('true | 'false)";
    rejects "R27: fields observed by different specs" "intdivmod: (a, b) -> 0, spec P { ensure intdivmod(7, 2).div == 3 }, spec Q { ensure intdivmod(7, 2).mod == 1 }"
      "Spec 'P' observes the field 'div' and spec 'Q' observes the field 'mod' of the result of 'intdivmod'; one spec must observe both";
    rejects "R28: labels observed by different specs" "same: (a, b) -> a == b, spec P { ensure same(1, 1) == 'true }, spec Q { ensure same(1, 2) == 'false }"
      "Spec 'P' observes 'true and spec 'Q' observes 'false at the result of 'same'; one spec must observe both";

    (* The same kinds of conflict inside one spec, and other shapes. *)
    rejects "a case in the same spec" "f: () -> 0, spec s { ensure f() == 'foo, ensure case f() { 'a -> 1, 'b -> 2 } == 1 }"
      "The case in spec 's' (:1:49) does not handle 'foo, which spec 's' (:1:29) observes at the result of 'f'";
    rejects "a complete result in the same spec" "f: () -> 0, spec s { ensure f().color == \"red\", ensure f() == { size: 12 } }"
      "Spec 's' (:1:29) observes the field 'color' of the result of 'f', but spec 's' (:1:56) observes the whole record, which has no 'color'";
    rejects "different whole results in the same spec" "f: () -> 0, spec s { ensure f() == { ok: 1 }, ensure f() == { err: \"e\" } }"
      "Specs observe different whole records at the result of 'f': { ok: Num } in spec 's' (:1:29) and { err: String } in spec 's' (:1:54); a record has one set of fields";
    rejects "a result that is only ever an empty list's element" "f: () -> 0, spec s { ensure [f()] == [] }"
      "The most general use of 'f', in spec 's' (:1:30), does not constrain its result; add an ensure that does";
    rejects "an unconstrained parameter" "apply: (f, x) -> f(x), g: x -> x, spec s { ensure apply(g, 1) == 1 }"
      "The most general use of 'apply', in spec 's' (:1:51), does not constrain its parameter 1; call it with an argument of a known type there";
    rejects "a relationship inside a joined field"
      "wrap: x -> 0, spec s { x = some(?A), ensure wrap(x).value == x, ensure wrap(1).value == \"wrong\" }"
      "Spec 's' (:1:45) states that parameter 1 and field 'value' of the result of 'wrap' have the same type, but spec 's' (:1:72) uses Num and String there";
    rejects "an ensure that does not accept an observed label" "f: x -> 0, spec P { ensure f(1) }, spec Q { ensure f(2) == 'maybe }"
      "The ensure in spec 'P' (:1:21) does not accept 'maybe, which spec 'Q' (:1:52) observes at the result of 'f'";
    rejects "a built-in that does not accept an observed label" "f: x -> 0, spec P { ensure filter([1], f) == [1] }, spec Q { ensure f(2) == 'maybe }"
      "'filter', used in spec 'P' (:1:28), does not accept 'maybe, which spec 'Q' (:1:69) observes at the result of 'f'";
    rejects "any other incompatibility" "f: x -> 0, spec P { ensure f(1) == 1 }, spec Q { ensure f(1, 2) == 1 }"
      "Spec 'Q' (:1:57) uses 'f' as (Num, Num) -> Num, which does not fit (Num) -> Num from spec 'P' (:1:28)";
    test "a candidate must match its own usage after joining" (fun () ->
      let r = fresh_row ~level:1 ~lacks:(Names.of_list [ "a"; "b" ]) in
      let first = usage (fn (record [
          "left", Record ([ "a", Num ], r); "right", Record ([ "b", Num ], r) ])) in
      let second = usage (fn (record [ "left", record [ "x", String ] ])) in
      (* Joining adds x only to left. The candidate's own shared tail r
         would have to be both {x: String} and empty. *)
      match E.select first.field [ first; second ] with
      | Error (E.No_candidate (_, E.Incompatible e :: _)) ->
          Alcotest.(check bool) "self mismatch" true (e.candidate.usage == first && e.usage == first)
      | _ -> Alcotest.fail "expected the first candidate to fail its own usage");
    test "all failed candidate attempts retain evidence" (fun () ->
      let _, usages = prepare "f: x -> x, spec P { ensure f(1) == 1 }, spec Q { ensure f(\"s\") == \"s\" }" in
      match E.select (List.hd usages).field usages with
      | Error (E.No_candidate (_, [ E.Incompatible first; E.Incompatible second ])) ->
          Alcotest.(check bool) "first candidate and conflicting usage" true
            (first.candidate.usage == List.nth usages 0 && first.usage == List.nth usages 1);
          Alcotest.(check bool) "second candidate and conflicting usage" true
            (second.candidate.usage == List.nth usages 1 && second.usage == List.nth usages 0)
      | _ -> Alcotest.fail "expected both matching failures");
  ]); ("messages", [
    exact_error "R8" "helper: x -> x" "No spec uses 'helper', declared at :1:1";
    exact_error "unused fields are checked before candidate conflicts"
      "f: x -> x, helper: x -> x, spec s { ensure f(1) == 1, ensure f(\"s\") == \"s\" }"
      "No spec uses 'helper', declared at :1:12";
    exact_error "a conflict names both specs and positions"
      "f: x -> x,\nspec P { ensure f(1) == 1 },\nspec Q { ensure f(\"s\") == \"s\" }"
      "The uses of parameter 1 of 'f' have different types: Num in spec 'P' (:2:17) and String in spec 'Q' (:3:17), and none is generic; did you mean some(?A)?";
  ]) ]
