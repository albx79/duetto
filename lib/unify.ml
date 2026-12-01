(* Unification of inference types (formal core, section 3.3): making two
   types equal by binding flexible variables. Records and rows come with
   step 3c, and label sets with step 4.

   Unification is eager: each equation is solved when typing meets it, so
   a failure is reported where it is found. A failure leaves the bindings
   made so far in place; it aborts type checking, so they are never
   used. *)

open Ty

type failure =
  (* The types differ at these subterms: the expected one, then the actual
     one. *)
  | Clash of ty * ty
  (* Binding the variable to the type would make it contain itself, as in
     x -> x(x). *)
  | Infinite of tvar * ty
  (* Functions with different numbers of parameters: expected, actual. *)
  | Arity of int * int

exception Error of failure

let fail f = raise (Error f)

exception Occurs

(* Before [v] is bound to [t]: [t] must not contain [v], and every variable
   in [t] that is deeper than [v] moves up to [v]'s level. Otherwise a
   variable that is now reachable from [v] could be generalized at a
   binding where [v] cannot. *)
let rec occurs_adjust v t =
  match repr t with
  | Num | String -> ()
  | List t -> occurs_adjust v t
  | Function (params, result) ->
      List.iter (occurs_adjust v) params;
      occurs_adjust v result
  | Record (fields, row) ->
      let fields, row = record_fields fields row in
      List.iter (fun (_, t) -> occurs_adjust v t) fields;
      (match row with
       | Closed -> ()
       | Row_var r -> if r.row_level > v.level then r.row_level <- v.level)
  | Var u ->
      if u == v then raise Occurs;
      if u.level > v.level then u.level <- v.level

let bind v t =
  if v.level = generic_level then
    invalid_arg "Unify.bind: a generalized variable must be instantiated first";
  (try occurs_adjust v t with Occurs -> fail (Infinite (v, t)));
  v.link <- Some t

(* Makes [expected] and [actual] equal. The order only matters for the
   failure reported. *)
let rec unify expected actual =
  let expected = repr expected and actual = repr actual in
  match expected, actual with
  | Var v, Var u when v == u -> ()
  | Var v, _ -> bind v actual
  | _, Var u -> bind u expected
  | Num, Num | String, String -> ()
  | List e, List a -> unify e a
  | Function (pe, re), Function (pa, ra) ->
      let ne = List.length pe and na = List.length pa in
      if ne <> na then fail (Arity (ne, na));
      List.iter2 unify pe pa;
      unify re ra
  | Record _, Record _ -> invalid_arg "Unify.unify: records come with step 3c"
  | _ -> fail (Clash (expected, actual))
