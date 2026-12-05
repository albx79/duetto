open Duetto.Ty
module E = Duetto.Extract
module S = Duetto.Scheme
open E.Path

let at = { Duetto.Position.filename = "match"; line = 1; column = 1 }
let loc = { Duetto.Ast.start_pos = at; end_pos = at }
let field : Duetto.Core.var = { id = 0; name = "f"; loc }
let source ty : Duetto.Spec.usage =
  { field; spec = 0; spec_title = "s"; at; ty = Duetto.Usage.freeze ty }
let candidate scheme : E.candidate =
  { usage = source Num; scheme; joined_records = []; origins = []; empty_lists = [] }
let var () = fresh_var ~level:1
let rigid name = fresh_rigid ~name ~scope:"this spec"
let row ?(lacks = []) () = fresh_row ~level:1 ~lacks:(Names.of_list lacks)
let rigid_row ?(lacks = []) () = fresh_rigid_row ~lacks:(Names.of_list lacks) ~scope:"this spec" ()
let exact fs = Record (fs, Closed)
let fn ps r = Function (ps, r)
let labels ?upper lower = fresh_labels
    ~lower:(List.map (fun l -> l, at) lower)
    ~upper:(match upper with None -> [] | Some upper -> [ upper, { at; kind = Duetto.Diagnostic.Case } ]) ()
let scheme = S.of_ty

let check ?failure expected u s =
  let u = source u and c = candidate s in
  let before = Marshal.to_string (u, c) [] in
  let result = E.compatible c u in
  Alcotest.(check bool) "compatible" expected (Result.is_ok result);
  (match failure, result with
   | Some (path, reason), Error e ->
       Alcotest.(check bool) "failure path" true (path = e.path);
       Alcotest.(check bool) "failure reason" true (reason = e.reason)
   | Some _, Ok () -> Alcotest.fail "expected failure"
   | None, _ -> ());
  Alcotest.(check bool) "repeatable" expected (Result.is_ok (E.compatible c u));
  Alcotest.(check string) "inputs unchanged" before (Marshal.to_string (u, c) [])

let test name f = Alcotest.test_case name `Quick f

let () = Alcotest.run "match" [ ("types and substitutions", [
  test "concrete types" (fun () ->
    check true (fn [ Num ] String) (scheme (S.Function ([ S.Num ], S.String)));
    check ~failure:([ Result ], E.Type_clash) false (fn [ Num ] Num) (scheme (S.Function ([ S.Num ], S.String))));
  test "arity" (fun () ->
    check ~failure:([], E.Arity (1, 2)) false (fn [ Num; Num ] Num) (scheme (S.Function ([ S.Num ], S.Num))));
  test "a generic signature admits a rigid usage" (fun () ->
    let a = rigid "A" in check true (fn [ a ] a) (scheme (S.Function ([ S.Var 0 ], S.Var 0))));
  test "rigids with the same spelling remain distinct" (fun () ->
    check false (fn [ rigid "A" ] (rigid "A")) (scheme (S.Function ([ S.Var 0 ], S.Var 0))));
  test "a rigid usage cannot become a concrete type" (fun () ->
    check false (fn [ rigid "A" ] Num) (scheme (S.Function ([ S.Num ], S.Num))));
  test "repeated signature variable" (fun () ->
    check false (fn [ Num; String ] Num) (scheme (S.Function ([ S.Var 0; S.Var 0 ], S.Var 0))));
  test "separate signature variables may have equal instances" (fun () ->
    let a = rigid "A" in
    check true (fn [ a; a ] a) (scheme (S.Function ([ S.Var 0; S.Var 1 ], S.Var 0))));
  test "repeated flexible usage variable" (fun () ->
    let b = var () in
    check ~failure:([ Result; Element ], E.Type_clash) false (fn [ List b ] (List b))
      (scheme (S.Function ([ S.List S.Num ], S.List S.String))));
  test "aliases resolve to one consistent substitution" (fun () ->
    check true (fn [ var () ] Num) (scheme (S.Function ([ S.Var 0 ], S.Var 0)));
    check true (fn [ Num ] (var ())) (scheme (S.Function ([ S.Var 0 ], S.Var 0))));
  test "shared flexible variables inside a generalized structure" (fun () ->
    let b = var () in
    check false (fn [ List b; b ] (List String))
      (scheme (S.Function ([ S.Var 0; S.Num ], S.Var 0))));
  test "type occurs check crosses both substitution namespaces" (fun () ->
    let b = var () in
    check ~failure:([ Result ], E.Infinite_type) false (fn [ b ] (List b))
      (scheme (S.Function ([ S.List (S.Var 0) ], S.Var 0))));
  test "numeric IDs cannot alias across namespaces" (fun () ->
    let u = source (fn [ var () ] String) in
    let id = match u.ty with Function ([ Var b ], _) -> b.id | _ -> assert false in
    let c = candidate (scheme (S.Function ([ S.Num ], S.Var id))) in
    Alcotest.(check bool) "separate namespaces" true (Result.is_ok (E.compatible c u)));
  test "a failed comparison does not poison the next one" (fun () ->
    let c = candidate (scheme (S.Function ([ S.Var 0 ], S.Var 0))) in
    Alcotest.(check bool) "first fails" false (Result.is_ok (E.compatible c (source (fn [ Num ] String))));
    Alcotest.(check bool) "second succeeds" true (Result.is_ok (E.compatible c (source (fn [ String ] String)))));
  test "a mismatch remembers the earlier binding path" (fun () ->
    let c = candidate (scheme (S.Function ([ S.Var 0 ], S.Var 0))) in
    match E.compatible c (source (fn [ Num ] String)) with
    | Ok () -> Alcotest.fail "expected conflict"
    | Error e -> Alcotest.(check bool) "earlier parameter" true (e.previous = Some [ Parameter 0 ]));
]); ("labels and Never", [
  test "negative labels use lower bounds only" (fun () ->
    check true (fn [ labels ~upper:[ "a"; "ignored" ] [ "a" ] ] Num)
      (scheme (S.Function ([ S.Labels [ "a"; "b" ] ], S.Num))));
  test "negative labels must be included" (fun () ->
    check ~failure:([ Parameter 0 ], E.Labels_outside [ "b" ]) false (fn [ labels [ "b" ] ] Num)
      (scheme (S.Function ([ S.Labels [ "a" ] ], S.Num))));
  test "positive observations may be a subset" (fun () ->
    check true (labels [ "a" ]) (scheme (S.Labels [ "a"; "b" ])));
  test "positive handled labels must equal the signature set" (fun () ->
    check true (labels ~upper:[ "b"; "a" ] [ "a" ]) (scheme (S.Labels [ "a"; "b" ]));
    check false (labels ~upper:[ "a" ] [ "a" ]) (scheme (S.Labels [ "a"; "b" ]));
    check false (labels ~upper:[ "a"; "b" ] [ "a" ]) (scheme (S.Labels [ "a" ])));
  test "unbounded label observations remain compatible" (fun () ->
    check true (labels []) (scheme (S.Labels [ "a" ])));
  test "a generalized label type solves all occurrences" (fun () ->
    check true (fn [ labels [ "a" ] ] (labels [ "b" ]))
      (scheme (S.Function ([ S.Var 0 ], S.Var 0)));
    check false (fn [ labels [ "a" ] ] (labels ~upper:[ "b" ] [ "b" ]))
      (scheme (S.Function ([ S.Var 0 ], S.Var 0))));
  test "fixed sets cannot widen through a flexible type alias" (fun () ->
    let b = var () in
    check false (fn [ b ] b) (scheme (S.Function ([ S.Labels [ "a" ] ], S.Labels [ "a"; "b" ]))));
  test "a shared usage label is checked at each polarity" (fun () ->
    let l = labels [ "a" ] in
    check true (fn [ l ] l) (scheme (S.Function ([ S.Labels [ "a"; "b" ] ], S.Labels [ "a" ]))));
  test "callback parameters are positive" (fun () ->
    let u = fn [ fn [ labels ~upper:[ "a"; "b" ] [ "a" ] ] Num ] Num in
    check false u (scheme (S.Function ([ S.Function ([ S.Labels [ "a" ] ], S.Num) ], S.Num))));
  test "callback results are negative" (fun () ->
    let u = fn [ fn [ Num ] (labels ~upper:[ "a"; "extra" ] [ "a" ]) ] Num in
    check true u (scheme (S.Function ([ S.Function ([ S.Num ], S.Labels [ "a"; "b" ]) ], S.Num))));
  test "positive Never matches concrete and rigid types" (fun () ->
    check true (List Never) (scheme (S.List S.Num));
    let a = rigid "A" in
    check true (fn [ a ] (List Never)) (scheme (S.Function ([ S.Var 0 ], S.List (S.Var 0)))));
  test "signature Never does not accept a concrete observation" (fun () ->
    check false (List Num) (scheme (S.List S.Never)));
  test "negative Never is concrete" (fun () ->
    check false (fn [ Never ] Num) (scheme (S.Function ([ S.Num ], S.Num)));
    check true (fn [ Never ] Num) (scheme (S.Function ([ S.Never ], S.Num))));
  test "Never is independent at separate positive occurrences" (fun () ->
    check true (exact [ "a", Never; "b", Never ])
      (scheme (S.Record ([ "a", S.Num; "b", S.String ], S.Closed))));
  test "bottom does not erase later substitution constraints" (fun () ->
    check false (exact [ "a", List Never; "b", List Num; "c", List String ])
      (scheme (S.Record ([ "a", S.Var 0; "b", S.Var 0; "c", S.Var 0 ], S.Closed))));
]); ("records and rows", [
  test "record order is irrelevant" (fun () ->
    check true (exact [ "b", String; "a", Num ])
      (scheme (S.Record ([ "a", S.Num; "b", S.String ], S.Closed))));
  test "open observations are included in a closed result" (fun () ->
    check true (Record ([ "a", Num ], row ~lacks:[ "a" ] ()))
      (scheme (S.Record ([ "a", S.Num; "b", S.String ], S.Closed))));
  test "exact observations require all result fields" (fun () ->
    check ~failure:([ Field "b" ], E.Missing_field "b") false (exact [ "a", Num ])
      (scheme (S.Record ([ "a", S.Num; "b", S.String ], S.Closed))));
  test "an extra observed result field is rejected" (fun () ->
    check ~failure:([ Field "b" ], E.Extra_field "b") false
      (Record ([ "a", Num; "b", String ], row ~lacks:[ "a"; "b" ] ()))
      (scheme (S.Record ([ "a", S.Num ], S.Closed))));
  test "exact parameters are not widened" (fun () ->
    check false (fn [ exact [ "a", Num; "b", String ] ] Num)
      (scheme (S.Function ([ S.Record ([ "a", S.Num ], S.Closed) ], S.Num))));
  test "generic row absorbs a remainder" (fun () ->
    check true (fn [ exact [ "a", Num; "b", String ] ] (exact [ "b", String ]))
      (scheme (S.Function ([ S.Record ([ "a", S.Num ], S.Row_var 0) ], S.Record ([], S.Row_var 0)))));
  test "generic row remainder must be consistent" (fun () ->
    check false (fn [ exact [ "a", Num; "b", String ] ] (exact [ "b", Num ]))
      (scheme (S.Function ([ S.Record ([ "a", S.Num ], S.Row_var 0) ], S.Record ([], S.Row_var 0)))));
  test "extra signature lacks constraints are enforced" (fun () ->
    let s = { S.body = S.Record ([ "a", S.Num ], S.Row_var 0); lacks = [ 0, [ "a"; "b" ] ] } in
    check ~failure:([ Field "b" ], E.Row_lacks "b") false (exact [ "a", Num; "b", String ]) s);
  test "usage flexible-row lacks constraints are enforced" (fun () ->
    check false (Record ([ "a", Num ], row ~lacks:[ "a"; "b" ] ()))
      (scheme (S.Record ([ "a", S.Num; "b", S.String ], S.Closed))));
  test "a usage rigid row cannot be closed" (fun () ->
    check ~failure:([], E.Fixed_row) false (Record ([ "a", Num ], rigid_row ~lacks:[ "a" ] ()))
      (scheme (S.Record ([ "a", S.Num ], S.Closed))));
  test "a generic row can instantiate to a rigid row" (fun () ->
    check true (Record ([ "a", Num ], rigid_row ~lacks:[ "a" ] ()))
      (scheme (S.Record ([ "a", S.Num ], S.Row_var 0))));
  test "a rigid row cannot acquire a lacks constraint" (fun () ->
    check false (Record ([ "a", Num ], rigid_row ~lacks:[ "a" ] ()))
      { S.body = S.Record ([ "a", S.Num ], S.Row_var 0); lacks = [ 0, [ "a"; "b" ] ] });
  test "distinct rigid rows cannot satisfy one repeated row" (fun () ->
    check false (fn [ Record ([], rigid_row ()) ] (Record ([], rigid_row ())))
      (scheme (S.Function ([ S.Record ([], S.Row_var 0) ], S.Record ([], S.Row_var 0)))));
  test "shared flexible tails must have the same residual fields" (fun () ->
    let r = row ~lacks:[ "x"; "y" ] () in
    let u = exact [ "a", Record ([ "x", Num ], r); "b", Record ([ "y", Num ], r) ] in
    let s b = scheme (S.Record ([
        "a", S.Record ([ "x", S.Num; "z", S.String ], S.Closed);
        "b", S.Record ([ "y", S.Num; "z", b ], S.Closed) ], S.Closed)) in
    check true u (s S.String);
    check false u (s S.Num));
  test "row occurs check through a field" (fun () ->
    let r = row () in
    check ~failure:([ Result ], E.Infinite_type) false
      (fn [ Record ([], r) ] (exact [ "a", Record ([], r) ]))
      (scheme (S.Function ([ S.Record ([], S.Row_var 0) ], S.Record ([], S.Row_var 0)))));
  test "same-tail mismatch terminates" (fun () ->
    let r = row () in
    check false (fn [ Record ([], r) ] (Record ([ "a", Num ], r)))
      (scheme (S.Function ([ S.Record ([], S.Row_var 0) ], S.Record ([], S.Row_var 0)))));
  test "two open rows share a fresh residual tail" (fun () ->
    check true (Record ([ "b", String ], row ~lacks:[ "b" ] ()))
      (scheme (S.Record ([ "a", S.Num ], S.Row_var 0))));
  test "merged open rows preserve lacks on later bindings" (fun () ->
    check ~failure:([ Parameter 1; Field "a" ], E.Row_lacks "a") false
      (fn [ Record ([ "b", String ], row ~lacks:[ "b" ] ()); exact [ "a", Num; "b", String ] ] Num)
      (scheme (S.Function ([ S.Record ([ "a", S.Num ], S.Row_var 0);
                             S.Record ([], S.Row_var 0) ], S.Num))));
]) ]
