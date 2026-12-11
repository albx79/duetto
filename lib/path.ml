(* A position within a type: the path from its root. Extraction joins and
   matches usages by path (formal core, section 6), and messages name
   positions with the phrases below. *)

type step = Parameter of int | Result | Element | Field of string

(* Root first; parameter indices are zero-based, including the implicit
   empty-record parameter of a zero-argument function. *)
type t = step list

let child path step = path @ [ step ]

let to_string = function
  | [] -> "the whole type"
  | steps -> String.concat ", then " (List.map (function
      | Parameter i -> "parameter " ^ string_of_int (i + 1)
      | Result -> "the result"
      | Element -> "the list element"
      | Field f -> "field '" ^ f ^ "'") steps)

(* Phrases for messages, outermost step last: [Result; Element] is
   "the elements of the result". *)
let step_phrase = function
  | Parameter i -> "parameter " ^ string_of_int (i + 1)
  | Result -> "the result"
  | Element -> "the elements"
  | Field f -> "field '" ^ f ^ "'"

let wrap inner path = List.fold_left (fun acc step -> step_phrase step ^ " of " ^ acc) inner path

(* "parameter 1", "field 'size' of the result" *)
let relative = function
  | [] -> "the whole type"
  | root :: rest -> wrap (step_phrase root) rest

(* "the result of 'f'", or "'f'" for the whole type. *)
let of_field name = function
  | [] -> "'" ^ name ^ "'"
  | path -> relative path ^ " of '" ^ name ^ "'"

(* "its result", "the elements of its result" *)
let its = function
  | [] -> "its type"
  | root :: rest ->
      let root =
        match root with
        | Parameter i -> "its parameter " ^ string_of_int (i + 1)
        | Result -> "its result"
        | Element -> "its elements"
        | Field f -> "its field '" ^ f ^ "'"
      in
      wrap root rest

(* Parameters flip the polarity (formal core, section 3.2). *)
let negative path = List.length (List.filter (function Parameter _ -> true | _ -> false) path) mod 2 = 1

let parent path = List.rev (List.tl (List.rev path))
