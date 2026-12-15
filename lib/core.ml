(* The form the type checker reads (formal core, section 2). Lowering
   (lib/lower.ml) produces it from the parsed file:

   - names are resolved: each use says whether it is a binding inferred
     like a local, a field of the file, or a built-in;
   - operators are calls of built-ins (formal core, section 2.2);
   - type aliases are expanded, so requests use Scheme types;
   - law marks retain their resolved declarations alongside those types.
   Recipe and law execution is gated separately by the runner. *)

type location = Ast.location

(* A binding: a local, a field, a parameter or a spec local. The id is
   unique within a file, so a use names its binding without regard to
   shadowing. *)
type var = {
  id : int;
  name : string;
  loc : location;
}

type expr = {
  node : expr_node;
  loc : location;
}

and expr_node =
  | Num of string
  | String of string
  | Label of string
  (* A binding whose type is inferred (formal core, section 4.1): a local,
     a parameter, a field of a nested record, or a spec local. *)
  | Var of var
  (* A field of the file, whose type is its signature. *)
  | Field of var
  | Builtin of Builtins.t
  | List of expr list
  | Proj of expr * string
  (* No parameters means one parameter of type {} (spec, section 4.6). *)
  | Lambda of var list * expr
  (* No arguments means the one argument {} (spec, section 4.6). *)
  | Apply of expr * expr list
  | Eq of expr * expr
  (* A case on labels. The labels are distinct. *)
  | Case of expr * (string * expr) list
  | Struct of struct_

(* A brace group: a record if [result] is None, otherwise a block, which
   has no fields (formal core, section 4.3). *)
and struct_ = {
  bindings : binding list;
  result : expr option;
}

and binding = {
  var : var;
  is_field : bool;
  value : expr;
}

(* The spelling and declaration of a resolved title mark. Declarations
   distinguish shadowed aliases; expanded subject types govern structural
   applicability. Repeated title occurrences retain their own locations. *)
type law_mark = {
  name : string;
  declaration : location;
  arity : int;
  loc : location;
}

type spec_entry =
  | Let of var * expr
  (* x = some(T). Its type and row variables are rigid in the spec (formal
     core, section 5.2). *)
  | Some_value of var * Scheme.ty * location
  | Every_value of var * Scheme.ty * law_mark * location
  (* ensure e, and the position of the ensure itself. *)
  | Ensure of expr * location

type spec = {
  title : string;
  law_marks : law_mark list;
  loc : location;
  entries : spec_entry list;
  (* The names of the spec's ?A and ..?R variables, for messages. An
     anonymous row has no name. *)
  type_var_names : (int * string) list;
  row_var_names : (int * string) list;
}

(* The file's fields and locals, in source order, and its specs. Type
   entries have been expanded away. *)
type file = {
  bindings : binding list;
  specs : spec list;
}

(* A debug rendering, close to Duetto syntax, that shows how names were
   resolved: a binding is written name#id, a field of the file by its name
   alone, and a built-in with a leading %, as in %+(a, b). A spec's types
   use the spec's own variable names. *)

let var_to_string (v : var) = v.name ^ "#" ^ string_of_int v.id

let rec expr_to_string ?(operand = false) e =
  let wrap s = if operand then "(" ^ s ^ ")" else s in
  let list f items = String.concat ", " (List.map f items) in
  match e.node with
  | Num n -> n
  | String s -> Printf.sprintf "%S" s
  | Label l -> "'" ^ l
  | Var v -> var_to_string v
  | Field v -> v.name
  | Builtin b -> "%" ^ Builtins.to_string b
  | List items -> "[" ^ list expr_to_string items ^ "]"
  | Proj (e, f) -> expr_to_string ~operand:true e ^ "." ^ f
  | Lambda (params, body) ->
      wrap ("(" ^ list var_to_string params ^ ") -> " ^ expr_to_string body)
  | Apply (f, args) -> expr_to_string ~operand:true f ^ "(" ^ list expr_to_string args ^ ")"
  | Eq (a, b) ->
      wrap (expr_to_string ~operand:true a ^ " == " ^ expr_to_string ~operand:true b)
  | Case (scrutinee, branches) ->
      let branch (l, body) = "'" ^ l ^ " -> " ^ expr_to_string body in
      wrap ("case " ^ expr_to_string ~operand:true scrutinee ^ " { " ^ list branch branches ^ " }")
  | Struct s -> struct_to_string s

and binding_to_string b =
  var_to_string b.var ^ (if b.is_field then ": " else " = ") ^ expr_to_string b.value

and struct_to_string { bindings; result } =
  let entries =
    List.map binding_to_string bindings
    @ (match result with None -> [] | Some e -> ["<< " ^ expr_to_string e])
  in
  if entries = [] then "{}" else "{ " ^ String.concat ", " entries ^ " }"

let spec_to_string spec =
  (* A variable is written with "?" at its first occurrence in the spec. *)
  let seen_types = Hashtbl.create 8 in
  let seen_rows = Hashtbl.create 8 in
  let name seen names id =
    let n = List.assoc id names in
    if Hashtbl.mem seen id then n
    else begin
      Hashtbl.add seen id ();
      "?" ^ n
    end
  in
  let type_to_string t =
    Scheme.print t
      ~type_var:(name seen_types spec.type_var_names)
      ~row_var:(fun r ->
        if List.mem_assoc r spec.row_var_names then name seen_rows spec.row_var_names r
        else "")
  in
  let entry = function
    | Let (v, e) -> var_to_string v ^ " = " ^ expr_to_string e
    | Some_value (v, t, _) -> var_to_string v ^ " = some(" ^ type_to_string t ^ ")"
    | Every_value (v, t, _, _) -> var_to_string v ^ " = every(" ^ type_to_string t ^ ")"
    | Ensure (e, _) -> "ensure " ^ expr_to_string e
  in
  "spec " ^ spec.title ^ " { " ^ String.concat ", " (List.map entry spec.entries) ^ " }"

(* One entry per line. *)
let to_string { bindings; specs } =
  String.concat ",\n" (List.map binding_to_string bindings @ List.map spec_to_string specs)
