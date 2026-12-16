(* An interpreter over checked core files. Preparation computes function
   identity without reading runtime values. Scope initialization shares
   slots with closures and fills computed bindings in source order. *)

module Captures = struct
  module Sites = Map.Make (struct
    type t = Position.t
    let compare = Stdlib.compare
  end)

  module Vars = Map.Make (Int)

  (* Source positions identify lambda literals. Captures are sorted by
     resolved binding id, independently of reference or hash-table order. *)
  type t = Core.var list Sites.t

  let of_lambda (analysis : Dependency.analysis) (lambda : Dependency.lambda) =
    let pending = Queue.create () and visited = Hashtbl.create 8 in
    let captures = ref Vars.empty in
    Option.iter
      (fun (binding : Dependency.binding_info) -> Hashtbl.add visited binding.var.id ())
      lambda.binding;
    Queue.add lambda.references pending;
    while not (Queue.is_empty pending) do
      List.iter
        (fun (reference : Dependency.reference) ->
          match lambda.binding, Hashtbl.find_opt analysis.by_id reference.var.id with
          | Some owner, Some target when target.is_lambda && target.scope = owner.scope ->
              (* Siblings contribute their external captures, never their
                 closures: following closure values would re-enter cycles. *)
              if not (Hashtbl.mem visited target.var.id) then begin
                Hashtbl.add visited target.var.id ();
                Queue.add target.references pending
              end
          | _ -> captures := Vars.add reference.var.id reference.var !captures)
        (Queue.take pending)
    done;
    List.map snd (Vars.bindings !captures)

  let analyze (analysis : Dependency.analysis) : t =
    List.fold_left
      (fun captures (lambda : Dependency.lambda) ->
        Sites.add lambda.site (of_lambda analysis lambda) captures)
      Sites.empty analysis.lambdas

  (* A missing site is an internal error: preparation indexes every lambda
     in the file, including those in nested expressions and spec bodies. *)
  let find (captures : t) site = Sites.find site captures
end

type program = {
  core : Core.file;
  captures : Captures.t;
  (* Includes nested lambdas in production bindings. A closure retains its
     own program, so provenance is correct even across program instances. *)
  production_sites : unit Captures.Sites.t;
}

(* The caller checks the file first. Neither preparation nor the later
   file initializer runs specs; the runner reuses this metadata per case. *)
let prepare core =
  let production = Dependency.analyze { core with Core.specs = [] } in
  let production_sites = List.fold_left
      (fun sites (lambda : Dependency.lambda) -> Captures.Sites.add lambda.site () sites)
      Captures.Sites.empty production.lambdas in
  { core; captures = Captures.analyze (Dependency.analyze core); production_sites }

module Vars = Map.Make (Int)
module Fields = Map.Make (String)

(* The runner supplies namespaces and members for abstract generated
   values. Production code has no operation to inspect their contents. *)
type opaque = { namespace : int; member : int }

type value =
  | Num of Num.t
  | String of string
  | Label of string
  | List of value list
  | Record of value Fields.t
  | Closure of closure
  | Builtin of Builtins.t
  | Opaque of opaque

and closure = {
  (* Retain the originating program for nested lambda preparation, even
     when a caller passes this function into another program. *)
  program : program;
  params : Core.var list;
  body : Core.expr;
  env : environment;
  site : Position.t;
  (* In prepared id order. These slots may still be uninitialized when
     the closure is installed; equality will read through this list later. *)
  captures : slot list;
}

and environment = slot Vars.t

and slot = {
  var : Core.var;
  mutable contents : value option;
}

let invariant fmt =
  Printf.ksprintf (fun message -> invalid_arg ("Eval: " ^ message)) fmt

let binding_description (var : Core.var) =
  Printf.sprintf "'%s' at %s" (Core.var_to_string var) (Position.to_string var.loc.start_pos)

module Env = struct
  type t = environment

  let empty : t = Vars.empty

  (* Persistent maps preserve the enclosing environment. Only these new
     slots will be initialized; an existing binding is never overwritten. *)
  let allocate env vars =
    List.fold_left
      (fun env (var : Core.var) ->
        if Vars.mem var.id env then
          invariant "binding %s is already allocated" (binding_description var);
        Vars.add var.id { var; contents = None } env)
      env vars

  let slot env (var : Core.var) =
    match Vars.find_opt var.id env with
    | Some slot -> slot
    | None -> invariant "binding %s is not allocated" (binding_description var)

  let read slot =
    match slot.contents with
    | Some value -> value
    | None -> invariant "binding %s is read before initialization" (binding_description slot.var)

  let find env var = read (slot env var)

  let initialize env var value =
    let slot = slot env var in
    match slot.contents with
    | None -> slot.contents <- Some value
    | Some _ -> invariant "binding %s is already initialized" (binding_description var)
end

let unit = Record Fields.empty

let field value name =
  match value with
  | Record fields ->
      (match Fields.find_opt name fields with
       | Some value -> value
       | None -> invariant "record has no field '%s'" name)
  | _ -> invariant "projection of '%s' from a non-record" name

let make_closure (program : program) env (lambda : Core.expr) =
  match lambda.node with
  | Core.Lambda (params, body) ->
      let site = lambda.loc.start_pos in
      let captures = List.map (Env.slot env) (Captures.find program.captures site) in
      Closure { program; params; body; env; site; captures }
  | _ -> invariant "closure creation needs a lambda"

(* Allocation and lambda installation are available separately for step
   10: a spec also allocates some bindings, and runs ensures between its
   computed entries. Neither operation reads captured values. *)
let install_lambdas program env bindings =
  List.iter
    (fun (binding : Core.binding) ->
      match binding.value.node with
      | Core.Lambda _ -> Env.initialize env binding.var (make_closure program env binding.value)
      | _ -> ())
    bindings

let enter_scope program outer bindings =
  let env = Env.allocate outer (List.map (fun (binding : Core.binding) -> binding.var) bindings) in
  install_lambdas program env bindings;
  env

let exports env bindings =
  Record
    (List.fold_left
       (fun fields (binding : Core.binding) ->
         if binding.is_field then Fields.add binding.var.name (Env.find env binding.var) fields
         else fields)
       Fields.empty bindings)

(* Compare runtime values, never whole lexical environments. Captures
   have a canonical order for each lambda site; their values are read only
   when two closures from that site are compared. Initialization checking
   ensures these comparisons cannot re-enter a recursive sibling group. *)
let rec equal_value a b =
  match a, b with
  | Num a, Num b -> Num.equal a b
  | String a, String b | Label a, Label b -> String.equal a b
  | List a, List b -> equal_values a b
  | Record a, Record b -> Fields.equal equal_value a b
  | Builtin a, Builtin b -> a = b
  | Opaque a, Opaque b -> a.namespace = b.namespace && a.member = b.member
  | Closure a, Closure b -> a.site = b.site && equal_captures a.captures b.captures
  | _ -> false

and equal_values a b =
  match a, b with
  | [], [] -> true
  | a :: rest_a, b :: rest_b -> equal_value a b && equal_values rest_a rest_b
  | _ -> false

and equal_captures a b =
  match a, b with
  | [], [] -> true
  | a :: rest_a, b :: rest_b ->
      let a = Env.read a in
      let b = Env.read b in
      equal_value a b && equal_captures rest_a rest_b
  | _ -> false

let rec eval_expr program env (e : Core.expr) =
  match e.node with
  | Core.Num n -> Num (Num.of_string n)
  | Core.String s -> String s
  | Core.Label label -> Label label
  | Core.Var var | Core.Field var -> Env.find env var
  | Core.Builtin builtin -> Builtin builtin
  | Core.List items -> List (eval_exprs program env items)
  | Core.Proj (receiver, name) -> field (eval_expr program env receiver) name
  | Core.Lambda _ -> make_closure program env e
  | Core.Apply (callee, args) ->
      let callee = eval_expr program env callee in
      let args = eval_exprs program env args in
      apply_value callee args
  | Core.Struct { bindings; result } ->
      let env = initialize_scope program env bindings in
      (match result with
       | Some result -> eval_expr program env result
       | None -> exports env bindings)
  | Core.Case (scrutinee, branches) ->
      (match eval_expr program env scrutinee with
       | Label label ->
           (match List.assoc_opt label branches with
            | Some body -> eval_expr program env body
            | None -> invariant "case at %s has no branch for '%s" (Position.to_string e.loc.start_pos) label)
       | _ -> invariant "case at %s has a non-label scrutinee" (Position.to_string e.loc.start_pos))
  | Core.Eq (a, b) ->
      let a = eval_expr program env a in
      let b = eval_expr program env b in
      Label (if equal_value a b then "true" else "false")

and eval_exprs program env = function
  | [] -> []
  | item :: rest ->
      let value = eval_expr program env item in
      value :: eval_exprs program env rest

and apply_value callee args =
  (* No arguments means one {} argument, including when a unary function
     is called as f(). A syntactic () lambda accepts and ignores {}. *)
  let args = match args with [] -> [ unit ] | _ -> args in
  match callee with
  | Closure closure ->
      let env =
        match closure.params, args with
        | [], [ Record fields ] when Fields.is_empty fields -> closure.env
        | (_ :: _ as params), args when List.length params = List.length args ->
            let env = Env.allocate closure.env params in
            List.iter2 (Env.initialize env) params args;
            env
        | _ -> invariant "arguments do not match the lambda at %s" (Position.to_string closure.site)
      in
      eval_expr closure.program env closure.body
  | Builtin builtin -> eval_primitive builtin args
  | _ -> invariant "application of a non-function"

and eval_primitive builtin args =
  let bad_arguments () = invariant "arguments do not match primitive '%s'" (Builtins.to_string builtin) in
  let unary operation =
    match args with
    | [ Num n ] -> Num (operation n)
    | _ -> bad_arguments ()
  in
  let binary operation =
    match args with
    | [ Num a; Num b ] -> Num (operation a b)
    | _ -> bad_arguments ()
  in
  match builtin with
  | Builtins.Add -> binary Num.add
  | Builtins.Sub -> binary Num.sub
  | Builtins.Mul -> binary Num.mul
  | Builtins.Div -> binary Num.div
  | Builtins.Mod -> binary Num.rem
  | Builtins.Neg -> unary Num.neg
  | Builtins.Concat ->
      (match args with
       | [ String a; String b ] -> String (a ^ b)
       | _ -> bad_arguments ())
  | Builtins.Length ->
      (match args with
       | [ List items ] -> Num (Num.of_ints (List.length items) 1)
       | _ -> bad_arguments ())
  | Builtins.Fold ->
      (match args with
       | [ List items; initial; callback ] ->
           List.fold_left (fun acc item -> apply_value callback [ acc; item ]) initial items
       | _ -> bad_arguments ())
  | Builtins.Map ->
      (match args with
       | [ List items; callback ] ->
           let reversed =
             List.fold_left
               (fun acc item -> let value = apply_value callback [ item ] in value :: acc)
               [] items
           in
           List (List.rev reversed)
       | _ -> bad_arguments ())
  | Builtins.Filter ->
      (match args with
       | [ List items; callback ] ->
           let reversed =
             List.fold_left
               (fun acc item ->
                 match apply_value callback [ item ] with
                 | Label "true" -> item :: acc
                 | Label "false" -> acc
                 | _ -> invariant "filter predicate did not return 'true or 'false")
               [] items
           in
           List (List.rev reversed)
       | _ -> bad_arguments ())

and initialize_value program env (binding : Core.binding) =
  match binding.value.node with
  | Core.Lambda _ -> () (* Already installed on entering the scope. *)
  | _ ->
      let value = eval_expr program env binding.value in
      Env.initialize env binding.var value

and initialize_scope program outer bindings =
  let env = enter_scope program outer bindings in
  List.iter (initialize_value program env) bindings;
  env

(* Protect public evaluation entries once. Recursive calls use the raw
   interpreter below these boundaries, preserving tail calls and letting
   an overflow unwind before constructing its diagnostic. Positions refer
   to the expression or call the client requested, not an arbitrary frame
   where the host stack happened to run out. *)
let with_stack_error ?position f =
  try f () with
  | Stack_overflow -> raise (Diagnostic.Error (Diagnostic.Runtime_stack_overflow { position }))

let equal ?at a b = with_stack_error ?position:at (fun () -> equal_value a b)

let expr program env (e : Core.expr) =
  with_stack_error ~position:e.loc.start_pos (fun () -> eval_expr program env e)

let apply ?at callee args =
  let position =
    match at, callee with
    | Some position, _ -> Some position
    | None, Closure closure -> Some closure.site
    | None, _ -> None
  in
  with_stack_error ?position (fun () -> apply_value callee args)

let primitive ?at builtin args = apply ?at (Builtin builtin) args

let initialize_binding program env (binding : Core.binding) =
  with_stack_error ~position:binding.value.loc.start_pos
    (fun () -> initialize_value program env binding)

let initialize_bindings program outer bindings =
  let position =
    match bindings with [] -> None | (binding : Core.binding) :: _ -> Some binding.var.loc.start_pos
  in
  with_stack_error ?position (fun () ->
    let env = enter_scope program outer bindings in
    List.iter (initialize_binding program env) bindings;
    env)

type instance = {
  env : environment;
  exports : value;
}

let file program =
  with_stack_error (fun () ->
    let env = initialize_bindings program Env.empty program.core.bindings in
    { env; exports = exports env program.core.bindings })
