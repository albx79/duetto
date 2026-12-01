(* Type inference for expressions (formal core, section 3.1). Structs and
   generalization come with step 3e, and labels, == and case with step 4.

   Each rule creates fresh variables and unifies at once. A failure is
   reported at the expression being checked, with the types as they were
   before unification, which may have bound some of their variables before
   it failed. *)

open Ty
module Int_map = Map.Make (Int)

type env = {
  (* The level of the binding being typed: variables created now get it,
     and generalization (3e) quantifies those deeper than its own. *)
  level : int;
  (* The types of bindings in scope, by id. *)
  vars : ty Int_map.t;
  (* The signatures of the file's fields, by id (step 7). *)
  fields : (int, Scheme.t) Hashtbl.t;
}

let empty_env () = { level = 0; vars = Int_map.empty; fields = Hashtbl.create 8 }

let error e = raise (Diagnostic.Error e)
let position (loc : Ast.location) = loc.start_pos

let unit = Record ([], Closed)

(* A fresh copy of a signature: each generalization variable becomes a
   fresh flexible one, and each row variable a fresh row with its lacks
   set (formal core, section 3.3). *)
let instantiate level (s : Scheme.t) =
  let types = Hashtbl.create 8 and rows = Hashtbl.create 8 in
  let rec copy = function
    | Scheme.Num -> Num
    | Scheme.String -> String
    | Scheme.Never | Scheme.Labels _ ->
        invalid_arg "Infer.instantiate: labels and Never come with step 4"
    | Scheme.List t -> List (copy t)
    | Scheme.Record (fields, row) ->
        let fields = List.map (fun (f, t) -> (f, copy t)) fields in
        Record (fields, copy_row row)
    | Scheme.Function (params, result) ->
        let params = List.map copy params in
        Function (params, copy result)
    | Scheme.Var x ->
        (match Hashtbl.find_opt types x with
         | Some t -> t
         | None ->
             let t = fresh_var ~level in
             Hashtbl.add types x t;
             t)
  and copy_row = function
    | Scheme.Closed -> Closed
    | Scheme.Row_var r ->
        (match Hashtbl.find_opt rows r with
         | Some row -> row
         | None ->
             let lacks = Names.of_list (Option.value ~default:[] (List.assoc_opt r s.lacks)) in
             let row = fresh_row ~level ~lacks in
             Hashtbl.add rows r row;
             row)
  in
  copy s.body

(* The number of arguments a function takes, as written: a function from
   {} takes none. *)
let written_arity params =
  match List.map repr params with
  | [ Record (fields, row) ] when record_fields fields row = ([], Closed) -> 0
  | _ -> List.length params

(* Unifies, and turns a failure into a diagnostic at [loc]. *)
let unify_at loc ~expected ~actual =
  let before = [ to_scheme actual; to_scheme expected ] in
  try Unify.unify expected actual with
  | Unify.Error failure ->
      let position = position loc in
      let detail =
        match failure with
        | Unify.Infinite _ -> error (Diagnostic.Infinite_type { position })
        | Unify.Clash _ -> None
        | Unify.Missing_field f -> Some (Printf.sprintf "the field '%s' is missing" f)
        | Unify.Extra_field f -> Some (Printf.sprintf "the field '%s' is not expected" f)
        | Unify.Duplicate_field f -> Some (Printf.sprintf "the field '%s' would appear twice" f)
        | Unify.Arity (e, a) ->
            Some (Printf.sprintf "a function with %d parameters cannot take %d" a e)
      in
      (match Scheme.to_strings before with
       | [ actual; expected ] ->
           error (Diagnostic.Type_mismatch { actual; expected; detail; position })
       | _ -> assert false)

let rec infer env (e : Core.expr) : ty =
  match e.node with
  | Core.Num _ -> Num
  | Core.String _ -> String
  | Core.Label _ | Core.Eq _ | Core.Case _ ->
      invalid_arg "Infer.infer: labels, == and case come with step 4"
  | Core.Struct _ -> invalid_arg "Infer.infer: structs come with step 3e"
  | Core.Var v ->
      (match Int_map.find_opt v.id env.vars with
       | Some t -> t
       | None -> invalid_arg ("Infer.infer: unbound " ^ Core.var_to_string v))
  | Core.Field v ->
      (match Hashtbl.find_opt env.fields v.id with
       | Some s -> instantiate env.level s
       | None -> invalid_arg ("Infer.infer: no signature for " ^ v.name))
  | Core.Builtin b -> instantiate env.level (Builtins.scheme b)
  | Core.List items ->
      let element = fresh_var ~level:env.level in
      List.iter
        (fun (item : Core.expr) ->
          let t = infer env item in
          unify_at item.loc ~expected:element ~actual:t)
        items;
      List element
  | Core.Proj (record, f) ->
      let t = infer env record in
      let field = fresh_var ~level:env.level in
      let row = fresh_row ~level:env.level ~lacks:(Names.singleton f) in
      unify_at record.loc ~expected:(Record ([ (f, field) ], row)) ~actual:t;
      field
  | Core.Lambda (params, body) ->
      let types = List.map (fun _ -> fresh_var ~level:env.level) params in
      let vars =
        List.fold_left2 (fun vars (p : Core.var) t -> Int_map.add p.id t vars) env.vars params types
      in
      let result = infer { env with vars } body in
      Function ((match types with [] -> [ unit ] | _ -> types), result)
  | Core.Apply (callee, args) ->
      let callee_type = infer env callee in
      let args = List.map (fun (a : Core.expr) -> (a, infer env a)) args in
      apply env callee callee_type args

(* A call: each argument must have its parameter's type. A call with no
   arguments passes {} (spec, section 4.6). *)
and apply env (callee : Core.expr) callee_type args =
  match repr callee_type, args with
  | Function (params, result), [] ->
      (match params with
       | [ param ] ->
           (try Unify.unify param unit
            with Unify.Error _ ->
              error (Diagnostic.Wrong_arity
                       { expected = written_arity params; actual = 0; position = position callee.loc }))
       | _ ->
           error (Diagnostic.Wrong_arity
                    { expected = written_arity params; actual = 0; position = position callee.loc }));
      result
  | Function (params, result), _ ->
      if List.length params <> List.length args then
        error (Diagnostic.Wrong_arity
                 { expected = written_arity params; actual = List.length args;
                   position = position callee.loc });
      List.iter2
        (fun param ((arg : Core.expr), arg_type) -> unify_at arg.loc ~expected:param ~actual:arg_type)
        params args;
      result
  | Var _, _ ->
      let result = fresh_var ~level:env.level in
      let arg_types = match args with [] -> [ unit ] | _ -> List.map snd args in
      unify_at callee.loc ~expected:(Function (arg_types, result)) ~actual:callee_type;
      result
  | _ -> error (Diagnostic.Not_a_function { actual = to_string callee_type; position = position callee.loc })
