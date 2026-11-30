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

(* The built-ins that are written as names. Operators are not: they are
   reached only through their syntax. *)
let of_identifier = function
  | "length" -> Some Length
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

let scheme b =
  let open Scheme in
  of_ty
    (match b with
     | Add | Sub | Mul | Div | Mod -> Function ([Num; Num], Num)
     | Neg -> Function ([Num], Num)
     | Concat -> Function ([String; String], String)
     | Length -> Function ([List (Var 0)], Num))
