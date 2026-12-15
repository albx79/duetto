(* Lowering: from the parsed file to the core form that the type checker
   reads (lib/core.ml).

   - Names are resolved by the scoping rules of spec section 3.5: in a
     struct, a binding whose value is a lambda is visible to every entry,
     and any other binding only to later entries, unless the entry using it
     is itself a lambda binding. A binding that is not yet visible is not
     in scope, so { x } finds an x outside the struct.
   - Type aliases are expanded (formal core, section 2.1), and a name that
     is not a type is reported (spec, section 4.7).
   - Recipe requests and resolved law subjects extend the typing fragment;
     their execution remains gated by the runner. Other unsupported syntax
     is rejected here, so the type checker never meets it. *)

module A = Ast.Located

let error e = raise (Diagnostic.Error e)
let position (loc : Ast.location) = loc.start_pos

let not_supported feature loc =
  error (Diagnostic.Not_supported { feature; position = position loc })

type state = {
  mutable next_var : int;
  mutable next_type_var : int;
  mutable next_row_var : int;
  mutable warnings : Diagnostic.warning list;
}

(* ---- Types ---- *)

type alias = {
  params : string list;
  declaration : Ast.location;
  body : A.type_expr;
  (* The aliases visible where this one is defined, innermost first: a
     body is expanded in its own scope, not in the scope of its use. *)
  scope : (string, alias) Hashtbl.t list;
  mutable expanding : bool;
}

(* The type and row variables of one spec, introduced by ?A and ..?R. *)
type spec_vars = {
  type_vars : (string, int) Hashtbl.t;
  row_vars : (string, int) Hashtbl.t;
  mutable type_var_names : (int * string) list;
  mutable row_var_names : (int * string) list;
}

type type_ctx = {
  aliases : (string, alias) Hashtbl.t list;
  (* The arguments of the alias being expanded. *)
  params : (string * Scheme.ty) list;
  (* Some in a spec's some(T), where ?A and ..?R may be introduced. *)
  vars : spec_vars option;
}

let builtin_type = function
  | "Num" -> Some Scheme.Num
  | "String" -> Some Scheme.String
  | "Never" -> Some Scheme.Never
  | _ -> None

let rec find_alias tables name =
  match tables with
  | [] -> None
  | table :: rest ->
      (match Hashtbl.find_opt table name with
       | Some alias -> Some alias
       | None -> find_alias rest name)

let fresh_type_var st =
  let id = st.next_type_var in
  st.next_type_var <- id + 1;
  id

let fresh_row_var st =
  let id = st.next_row_var in
  st.next_row_var <- id + 1;
  id

(* Lowering goes left to right throughout, with explicit lets where OCaml
   would otherwise evaluate right to left: ?A must be met before A. *)
let rec lower_type st tctx (t : A.type_expr) : Scheme.ty =
  let loc = t.loc in
  match t.node with
  | A.Type_ref (_ :: _, _) | A.Type_apply (_ :: _, _, _) ->
      not_supported "A type reached through a module path" loc
  | A.Type_ref ([], name) -> resolve_type st tctx name [] loc
  | A.Type_apply ([], name, args) -> resolve_type st tctx name args loc
  | A.Type_var name ->
      (match tctx.vars with
       | None -> not_supported "A type variable in a type alias that is not a parameter" loc
       | Some vars ->
           check_new_variable tctx vars name loc;
           let id = fresh_type_var st in
           Hashtbl.add vars.type_vars name id;
           vars.type_var_names <- vars.type_var_names @ [ (id, name) ];
           Scheme.Var id)
  | A.Type_record fields -> Scheme.Record (lower_fields st tctx fields loc, Scheme.Closed)
  | A.Type_open_record (fields, row) ->
      let fields = lower_fields st tctx fields loc in
      let row = lower_row st tctx row loc in
      Scheme.Record (fields, row)
  | A.Type_label l -> Scheme.Labels [ l ]
  | A.Type_union members -> lower_union st tctx members loc
  | A.Type_list t -> Scheme.List (lower_type st tctx t)
  | A.Type_function (params, result) ->
      let params =
        match params with
        | [] -> [ Scheme.Record ([], Scheme.Closed) ]
        | _ -> List.map (lower_type st tctx) params
      in
      let result = lower_type st tctx result in
      Scheme.Function (params, result)

and resolve_type st tctx name args loc =
  let arity expected =
    let actual = List.length args in
    if actual <> expected then
      error (Diagnostic.Type_arity { name; expected; actual; position = position loc })
  in
  let spec_var =
    match tctx.vars with
    | Some vars -> Hashtbl.find_opt vars.type_vars name
    | None -> None
  in
  match List.assoc_opt name tctx.params, spec_var with
  | Some t, _ ->
      arity 0;
      t
  | None, Some id ->
      arity 0;
      Scheme.Var id
  | None, None ->
      (match find_alias tctx.aliases name, builtin_type name with
       | Some alias, _ ->
           arity (List.length alias.params);
           let args = List.map (lower_type st tctx) args in
           expand st name alias args loc
       | None, Some t ->
           arity 0;
           t
       | None, None -> error (Diagnostic.Unknown_type { name; position = position loc }))

and expand st name alias args loc =
  if alias.expanding then not_supported (Printf.sprintf "The recursive type '%s'" name) loc;
  alias.expanding <- true;
  let t =
    lower_type st
      { aliases = alias.scope; params = List.combine alias.params args; vars = None }
      alias.body
  in
  alias.expanding <- false;
  t

(* A type variable must not take the name of another type in scope, or of
   another variable of the spec. *)
and check_new_variable tctx vars name loc =
  if Hashtbl.mem vars.type_vars name || Hashtbl.mem vars.row_vars name then
    error (Diagnostic.Type_variable_reintroduced { name; position = position loc });
  if find_alias tctx.aliases name <> None || builtin_type name <> None then
    error (Diagnostic.Duplicate_type { name; position = position loc })

and lower_fields st tctx fields loc =
  let seen = Hashtbl.create 8 in
  List.map
    (fun (name, t) ->
      if Hashtbl.mem seen name then
        error (Diagnostic.Duplicate_field { name; position = position loc });
      Hashtbl.add seen name ();
      (name, lower_type st tctx t))
    fields

and lower_row st tctx row loc =
  match row, tctx.vars with
  | A.Anonymous_row, _ -> Scheme.Row_var (fresh_row_var st)
  | A.Row_var _, None -> not_supported "A row variable in a type alias" loc
  | A.Row_var name, Some vars ->
      check_new_variable tctx vars name loc;
      let id = fresh_row_var st in
      Hashtbl.add vars.row_vars name id;
      vars.row_var_names <- vars.row_var_names @ [ (id, name) ];
      Scheme.Row_var id
  | A.Row_ref name, Some vars when Hashtbl.mem vars.row_vars name ->
      Scheme.Row_var (Hashtbl.find vars.row_vars name)
  | A.Row_ref name, _ -> error (Diagnostic.Unknown_type { name; position = position loc })

(* A union is the set of its members' labels, after aliases are expanded
   (spec, section 4.2). A repeated label is a warning. *)
and lower_union st tctx members loc =
  let members = List.map (lower_type st tctx) members in
  let labels =
    List.concat_map
      (function
        | Scheme.Labels labels -> labels
        | Scheme.Record _ -> not_supported "A union of records" loc
        | _ -> error (Diagnostic.Invalid_union_member { position = position loc }))
      members
  in
  let warned = Hashtbl.create 8 in
  let rec dedupe seen = function
    | [] -> List.rev seen
    | l :: rest when List.mem l seen ->
        if not (Hashtbl.mem warned l) then begin
          Hashtbl.add warned l ();
          (* An alias is expanded at every use, but warned about once. *)
          let warning =
            Diagnostic.Repeated_union_member { member = "'" ^ l; position = position loc }
          in
          if not (List.mem warning st.warnings) then st.warnings <- warning :: st.warnings
        end;
        dedupe seen rest
    | l :: rest -> dedupe (l :: seen) rest
  in
  Scheme.Labels (dedupe [] labels)

(* Defines the type entries of one scope. They may refer to each other in
   any order, since types are not computed. Returns their names in source
   order. *)
let define_aliases table scope entries =
  List.map
    (fun (name, params, body, loc) ->
      if Hashtbl.mem table name || builtin_type name <> None then
        error (Diagnostic.Duplicate_type { name; position = position loc });
      let seen = Hashtbl.create 4 in
      List.iter
        (fun p ->
          if Hashtbl.mem seen p then
            error (Diagnostic.Duplicate_type { name = p; position = position loc });
          Hashtbl.add seen p ())
        params;
      Hashtbl.add table name { params; declaration = loc; body; scope; expanding = false };
      name)
    entries

(* An alias that is never used must still be valid, so every body is
   expanded once, in source order, with placeholder arguments. *)
let check_aliases st table names =
  List.iter
    (fun name ->
      let alias : alias = Hashtbl.find table name in
      let args = List.map (fun _ -> Scheme.Var (-1)) alias.params in
      ignore (expand st name alias args alias.body.loc))
    names

(* ---- Values ---- *)

type target =
  | Inferred
  | File_field
  | File_local

type binding_info = {
  var : Core.var;
  index : int;
  is_lambda : bool;
  target : target;
}

(* The bindings of one struct, spec body or parameter list, and the entry
   being lowered, which decides what is visible. *)
type frame = {
  names : (string, binding_info) Hashtbl.t;
  mutable current : int;
  mutable current_is_lambda : bool;
}

type ctx = {
  frames : frame list;  (* innermost first *)
  in_spec : bool;
  aliases : (string, alias) Hashtbl.t list;
}

let visible frame info =
  info.is_lambda || info.index < frame.current || frame.current_is_lambda

let new_frame () = { names = Hashtbl.create 8; current = 0; current_is_lambda = false }

let fresh_var st name loc =
  let id = st.next_var in
  st.next_var <- id + 1;
  { Core.id; name; loc }

let add_binding frame info loc =
  if Hashtbl.mem frame.names info.var.name then
    error (Diagnostic.Duplicate_name { name = info.var.name; position = position loc });
  Hashtbl.add frame.names info.var.name info

let is_lambda (e : A.expr) =
  match e.node with
  | A.Lambda _ -> true
  | _ -> false

let resolve ctx name loc : Core.expr_node =
  let rec go hidden = function
    | [] ->
        (match Builtins.of_identifier name with
         | Some b -> Core.Builtin b
         | None when hidden -> error (Diagnostic.Defined_later { name; position = position loc })
         | None -> error (Diagnostic.Unknown_name { name; position = position loc }))
    | frame :: rest ->
        (match Hashtbl.find_opt frame.names name with
         | Some info when visible frame info ->
             (match info.target with
              | Inferred -> Core.Var info.var
              | File_field -> Core.Field info.var
              | File_local when ctx.in_spec ->
                  not_supported (Printf.sprintf "A spec that uses the file's local '%s'" name) loc
              | File_local -> Core.Var info.var)
         | Some _ -> go true rest
         | None -> go hidden rest)
  in
  go false ctx.frames

let rec lower_expr st ctx (e : A.expr) : Core.expr =
  let loc = e.loc in
  let mk node = { Core.node; loc } in
  let apply b args = mk (Core.Apply (mk (Core.Builtin b), args)) in
  let binary b x y =
    let x = lower_expr st ctx x in
    let y = lower_expr st ctx y in
    apply b [ x; y ]
  in
  match e.node with
  | A.Num n -> mk (Core.Num n)
  | A.String s -> mk (Core.String s)
  | A.Label l -> mk (Core.Label l)
  | A.Ident name -> mk (resolve ctx name loc)
  | A.Proj (e, f) -> mk (Core.Proj (lower_expr st ctx e, f))
  | A.Call (f, args) ->
      let f = lower_expr st ctx f in
      let args = List.map (lower_expr st ctx) args in
      mk (Core.Apply (f, args))
  | A.Lambda (params, body) ->
      let frame = new_frame () in
      let params =
        List.map
          (fun name ->
            let var = fresh_var st name loc in
            add_binding frame { var; index = -1; is_lambda = false; target = Inferred } loc;
            var)
          params
      in
      let body = lower_expr st { ctx with frames = frame :: ctx.frames } body in
      mk (Core.Lambda (params, body))
  | A.List items -> mk (Core.List (List.map (lower_expr st ctx) items))
  | A.Eq (a, b) ->
      let a = lower_expr st ctx a in
      let b = lower_expr st ctx b in
      mk (Core.Eq (a, b))
  | A.Concat (a, b) -> binary Builtins.Concat a b
  | A.Add (a, b) -> binary Builtins.Add a b
  | A.Sub (a, b) -> binary Builtins.Sub a b
  | A.Mul (a, b) -> binary Builtins.Mul a b
  | A.Div (a, b) -> binary Builtins.Div a b
  | A.Mod (a, b) -> binary Builtins.Mod a b
  | A.Neg a -> apply Builtins.Neg [ lower_expr st ctx a ]
  | A.Case (scrutinee, branches) ->
      let scrutinee = lower_expr st ctx scrutinee in
      let seen = Hashtbl.create 8 in
      let branches =
        List.map
          (fun ({ pattern; body } : A.case_branch) ->
            match pattern.node with
            | A.Label_pattern l ->
                if Hashtbl.mem seen l then
                  error (Diagnostic.Duplicate_label { label = l; position = position pattern.loc });
                Hashtbl.add seen l ();
                (l, lower_expr st ctx body)
            | _ -> not_supported "A case pattern other than a label" pattern.loc)
          branches
      in
      mk (Core.Case (scrutinee, branches))
  | A.Record entries -> mk (Core.Struct (lower_struct st ctx entries None))
  | A.Block (entries, result) -> mk (Core.Struct (lower_struct st ctx entries (Some result)))
  | A.Some_val _ when ctx.in_spec ->
      not_supported "'some' other than as the whole value of a spec local" loc
  | A.Some_val _ -> error (Diagnostic.Some_outside_spec { position = position loc })
  | A.Every _ ->
      error (Diagnostic.Invalid_law {
        message = "'every' must be the value of a named law-subject binding";
        position = position loc })
  | A.Double _ -> not_supported "A double" loc
  | A.Compare _ -> not_supported "A comparison with an ordering" loc

(* A nested brace group: its fields and locals are inferred like locals
   (formal core, section 4.2). *)
and lower_struct st ctx entries result : Core.struct_ =
  let frame = new_frame () in
  let bindings =
    List.concat
      (List.mapi
         (fun index (entry : A.struct_entry) ->
           match entry.node with
           | A.Field (name, value) | A.Local (name, value) ->
               let is_field = match entry.node with A.Field _ -> true | _ -> false in
               let var = fresh_var st name entry.loc in
               add_binding frame
                 { var; index; is_lambda = is_lambda value; target = Inferred }
                 entry.loc;
               [ (index, var, is_field, value) ]
           | A.Type_field _ | A.Type_local _ ->
               not_supported "A type entry in a nested struct" entry.loc
           | A.Ensure _ when ctx.in_spec ->
               not_supported "An 'ensure' inside an expression of a spec" entry.loc
           | A.Ensure _ -> not_supported "An 'ensure' outside a spec" entry.loc
           | A.Do _ -> not_supported "A 'do' entry" entry.loc
           | A.Spec _ -> not_supported "A spec in a nested struct" entry.loc)
         entries)
  in
  let ctx = { ctx with frames = frame :: ctx.frames } in
  let bindings = lower_bindings st ctx frame bindings in
  let result =
    Option.map
      (fun e ->
        frame.current <- List.length entries;
        frame.current_is_lambda <- false;
        lower_expr st ctx e)
      result
  in
  { Core.bindings; result }

(* Lowers the values of a struct's bindings in order, each seeing what its
   position allows. *)
and lower_bindings st ctx frame bindings =
  List.map
    (fun (index, (var : Core.var), is_field, (value : A.expr)) ->
      frame.current <- index;
      frame.current_is_lambda <- is_lambda value;
      { Core.var; is_field; value = lower_expr st ctx value })
    bindings

(* ---- Specs ---- *)

let invalid_law loc message =
  error (Diagnostic.Invalid_law { message; position = position loc })

let resolve_mark aliases (segment : A.title_segment) =
  match segment.node with
  | A.Title_text _ -> None
  | A.Title_mark (_ :: _, _) ->
      not_supported "A law mark reached through a module path" segment.loc
  | A.Title_mark ([], name) ->
      (match find_alias aliases name with
       | None -> invalid_law segment.loc ("'" ^ name ^ "' must name a type alias in scope")
       | Some alias ->
           Some { Core.name; declaration = alias.declaration;
                  arity = List.length alias.params; loc = segment.loc })

let subject_mark aliases marks (t : A.type_expr) =
  if marks = [] then invalid_law t.loc "'every' is available only in a law spec";
  match t.node with
  | A.Type_ref ([], name) | A.Type_apply ([], name, _) ->
      (match find_alias aliases name with
       | Some alias ->
           (match List.find_opt (fun (mark : Core.law_mark) ->
                     mark.declaration = alias.declaration) marks with
            | Some mark -> mark
            | None -> invalid_law t.loc ("'" ^ name ^ "' is not marked in the law's title"))
       | None -> invalid_law t.loc ("'" ^ name ^ "' must name a marked type alias"))
  | A.Type_ref (_ :: _, _) | A.Type_apply (_ :: _, _, _) ->
      not_supported "A type reached through a module path" t.loc
  | _ -> invalid_law t.loc "'every' requires a marked type alias, optionally with arguments"

let title_to_string (title : A.spec_title) =
  String.concat ""
    (List.map
       (fun (segment : A.title_segment) ->
         match segment.node with
         | A.Title_text s -> s
         | A.Title_mark (path, name) -> "`" ^ String.concat "." (path @ [ name ]) ^ "`")
       title)

(* A spec body: locals, private types and ensures (formal core, section
   2.3). Its locals follow the scoping rules of any struct (spec, section
   7). It sees every field of the file, whatever their order. *)
let lower_spec st ctx title entries loc : Core.spec =
  let types = Hashtbl.create 8 in
  let aliases = types :: ctx.aliases in
  let names =
    define_aliases types aliases
      (List.filter_map
         (fun (entry : A.struct_entry) ->
           match entry.node with
           | A.Type_local (name, params, body) -> Some (name, params, body, entry.loc)
           | _ -> None)
         entries)
  in
  check_aliases st types names;
  let law_marks = List.filter_map (resolve_mark aliases) title in
  let subjects = Hashtbl.create 4 in
  let frame = new_frame () in
  List.iteri
    (fun index (entry : A.struct_entry) ->
      match entry.node with
      | A.Local (name, value) ->
          let var = fresh_var st name entry.loc in
          add_binding frame { var; index; is_lambda = is_lambda value; target = Inferred } entry.loc
      | _ -> ())
    entries;
  let ctx = { frames = frame :: ctx.frames; in_spec = true; aliases } in
  let vars =
    { type_vars = Hashtbl.create 8; row_vars = Hashtbl.create 8;
      type_var_names = []; row_var_names = [] }
  in
  let lowered =
    List.concat
      (List.mapi
         (fun index (entry : A.struct_entry) ->
           frame.current <- index;
           match entry.node with
           | A.Local (name, value) ->
               let info = Hashtbl.find frame.names name in
               frame.current_is_lambda <- info.is_lambda;
               (match value.node with
                | A.Some_val t ->
                    let t = lower_type st { aliases; params = []; vars = Some vars } t in
                    [ Core.Some_value (info.var, t, value.loc) ]
                | A.Every t ->
                    let mark = subject_mark aliases law_marks t in
                    let t = lower_type st { aliases; params = []; vars = Some vars } t in
                    if not (Scheme.contains_function t) then
                      invalid_law value.loc "'every' requires a function-carrying type";
                    if Hashtbl.mem subjects mark.declaration then
                      invalid_law value.loc
                        ("'" ^ mark.name ^ "' has more than one 'every' subject");
                    Hashtbl.add subjects mark.declaration ();
                    [ Core.Every_value (info.var, t, mark, value.loc) ]
                | _ -> [ Core.Let (info.var, lower_expr st ctx value) ])
           | A.Ensure e ->
               frame.current_is_lambda <- false;
               [ Core.Ensure (lower_expr st ctx e, entry.loc) ]
           | A.Type_local _ -> []
           (* The parser reports the other entries (spec, section 3.2). *)
           | _ -> not_supported "This entry in a spec" entry.loc)
         entries)
  in
  List.iter (fun (mark : Core.law_mark) ->
    if not (Hashtbl.mem subjects mark.declaration) then
      invalid_law mark.loc ("'" ^ mark.name ^ "' has no 'every' subject")) law_marks;
  {
    Core.title = title_to_string title;
    law_marks;
    loc;
    entries = lowered;
    type_var_names = vars.type_var_names;
    row_var_names = vars.row_var_names;
  }

(* ---- Files ---- *)

let file (e : A.expr) : Core.file * Diagnostic.warning list =
  let entries =
    match e.node with
    | A.Record entries -> entries
    | _ -> invalid_arg "Lower.file: a file is parsed as a record"
  in
  let st = { next_var = 0; next_type_var = 0; next_row_var = 0; warnings = [] } in
  let types = Hashtbl.create 8 in
  let aliases = [ types ] in
  let names =
    define_aliases types aliases
      (List.filter_map
         (fun (entry : A.struct_entry) ->
           match entry.node with
           | A.Type_field (name, params, body) | A.Type_local (name, params, body) ->
               Some (name, params, body, entry.loc)
           | _ -> None)
         entries)
  in
  check_aliases st types names;
  let frame = new_frame () in
  let bindings =
    List.concat
      (List.mapi
         (fun index (entry : A.struct_entry) ->
           match entry.node with
           | A.Field (name, value) | A.Local (name, value) ->
               let is_field = match entry.node with A.Field _ -> true | _ -> false in
               let var = fresh_var st name entry.loc in
               add_binding frame
                 { var; index; is_lambda = is_lambda value;
                   target = (if is_field then File_field else File_local) }
                 entry.loc;
               [ (index, var, is_field, value) ]
           | A.Ensure _ -> not_supported "An 'ensure' outside a spec" entry.loc
           | A.Type_field _ | A.Type_local _ | A.Spec _ -> []
           (* The parser reports 'do' at file level (spec, section 3.2). *)
           | A.Do _ -> not_supported "A 'do' entry" entry.loc)
         entries)
  in
  let ctx = { frames = [ frame ]; in_spec = false; aliases } in
  let bindings = lower_bindings st ctx frame bindings in
  (* Specs run after the file is initialized, so they see every binding. *)
  frame.current <- max_int;
  let specs =
    List.filter_map
      (fun (entry : A.struct_entry) ->
        match entry.node with
        | A.Spec (title, body) -> Some (lower_spec st ctx title body entry.loc)
        | _ -> None)
      entries
  in
  ({ Core.bindings; specs }, List.rev st.warnings)
