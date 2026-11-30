(* The built-in environment Γ₀ (formal core, section 2.2): the operators,
   and the primitives that cannot be written in Duetto. Each has exactly
   one type. *)

type t =
  | Add
  | Sub
  | Mul
  | Div
  | Mod
  | Neg     (* unary minus *)
  | Concat  (* ++ *)
  | Length
  (* Lists cannot be taken apart or built one element at a time (spec,
     section 4.5), so these cannot be written in Duetto. *)
  | Fold
  | Map
  | Filter

(* The built-ins that are written as names. Operators are not: they are
   reached only through their syntax. *)
let of_identifier = function
  | "length" -> Some Length
  | "fold" -> Some Fold
  | "map" -> Some Map
  | "filter" -> Some Filter
  | _ -> None

let to_string = function
  | Add -> "+"
  | Sub -> "-"
  | Mul -> "*"
  | Div -> "/"
  | Mod -> "%"
  | Neg -> "neg"
  | Concat -> "++"
  | Length -> "length"
  | Fold -> "fold"
  | Map -> "map"
  | Filter -> "filter"

let scheme b =
  let open Scheme in
  let x = Var 0 and y = Var 1 in
  of_ty
    (match b with
     | Add | Sub | Mul | Div | Mod -> Function ([Num; Num], Num)
     | Neg -> Function ([Num], Num)
     | Concat -> Function ([String; String], String)
     | Length -> Function ([List x], Num)
     (* fold(xs, initial, (accumulated, element) -> next) *)
     | Fold -> Function ([List x; y; Function ([y; x], y)], y)
     | Map -> Function ([List x; Function ([x], y)], List y)
     | Filter -> Function ([List x; Function ([x], Labels ["true"; "false"])], List x))
