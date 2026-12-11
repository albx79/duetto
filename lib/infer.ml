(* Type inference for expressions and structs (formal core, sections 3.1,
   3.2 and 4).

   Each rule creates fresh variables and unifies at once. A failure is
   reported at the expression being checked, with the types as they were
   before unification, which may have bound some of their variables before
   it failed. *)

open Ty
module Int_map = Map.Make (Int)
module Int_set = Set.Make (Int)

(* One use of a field of the file in a spec being elaborated: its own
   variable, recorded where it occurs (formal core, section 5.1). *)
type field_use = {
  field : Core.var;
  at : Position.t;
  ty : ty;
}

(* How a use of a field of the file is typed: by the field's signature,
   in production code and when specs are re-typed (step 7), or as a usage
   of a spec being elaborated, with a fresh variable for each use. *)
type field_mode =
  | Signatures of (int, Scheme.t) Hashtbl.t
  | Usages of field_use list ref

type env = {
  (* The level of the binding being typed: variables created now get it,
     and generalization quantifies those deeper than the level outside. *)
  level : int;
  (* The types of bindings in scope, by id. A generalized local's type has
     variables at [generic_level], which each use copies. *)
  vars : ty Int_map.t;
  fields : field_mode;
  (* Every case typed so far: its scrutinee's label set, its branch
     labels and its position, to find unreachable branches once all
     constraints are in. *)
  cases : (lvar * string list * Position.t) list ref;
}

let empty_env () =
  { level = 0; vars = Int_map.empty; fields = Signatures (Hashtbl.create 8); cases = ref [] }

(* What a field's signature owes to its specs, for messages while the field
   is checked (formal core, section 7.4, step 5). *)
type provenance = {
  (* The spec uses that supplied this position of the signature, each with
     the labels or fields it observed there. *)
  sources : Path.t -> (Diagnostic.spec_use * string list) list;
  (* The positions where Never came from specs that only observed an empty
     list, and those specs. *)
  empty_lists : (Path.t * Diagnostic.spec_use list) list;
}

let no_provenance = { sources = (fun _ -> []); empty_lists = [] }

let error e = raise (Diagnostic.Error e)
let position (loc : Ast.location) = loc.start_pos

let unit = Record ([], Closed)

(* A fresh copy of the signature of [name], used at [origin]: each
   generalization variable becomes a fresh flexible one, and each row
   variable a fresh row with its lacks set (formal core, section 3.3).

   Concrete label sets and Never are freshened by polarity (section 3.2).
   At a positive position, a label set becomes a fresh variable with that
   lower bound: the labels may come out of [name]. At a negative one it
   becomes the upper bound: only those labels may go in. Never becomes a
   fresh variable at a positive position, since a source of no values can
   be used at any type, and stays Never at a negative one.

   [polarity] is that of the whole type: Positive at a use (fresh⁺), and
   Negative when a field's body is checked against its own signature
   (fresh⁻, step 7).

   [type_var] and [row_var], when given, say what each generalization
   variable and row variable becomes, instead of a fresh flexible one: a
   rigid variable for a spec's some(T) (section 5.2), and for a field's
   own signature when it is checked (step 7). They are called at every
   occurrence, so they must return the same result for the same id.

   [own], when given, says that this is the signature of the field being
   checked, with what it owes to its specs: a label set the body receives
   then comes from the specs that pass it, and one the body returns is
   restricted to what its specs observe, so that messages can say so. *)
let instantiate ?(polarity = Positive) ?type_var ?row_var ?own ~(origin : Position.t) ~name level
    (s : Scheme.t) =
  let types = Hashtbl.create 8 and rows = Hashtbl.create 8 in
  let rec copy polarity path = function
    | Scheme.Num -> Num
    | Scheme.String -> String
    | Scheme.Never ->
        (match polarity with
         | Positive -> fresh_var ~level
         | Negative -> Never)
    | Scheme.Labels set ->
        (match polarity, own with
         | Positive, None -> fresh_labels ~lower:(List.map (fun l -> (l, origin)) set) ()
         | Negative, None -> fresh_labels ~upper:[ (set, { at = origin; kind = Signature name }) ] ()
         | Positive, Some provenance ->
             let sources = provenance.sources path in
             let passing label =
               List.filter_map (fun (use, observed) -> if List.mem label observed then Some use else None) sources
             in
             fresh_labels
               ~origins:
                 (List.map
                    (fun l -> (l, Diagnostic.Passed { where = Path.of_field name path; specs = passing l }))
                    set)
               ()
         | Negative, Some provenance ->
             let observers = List.map fst (provenance.sources path) in
             let kind = Diagnostic.Result_of { field = name; where = Path.its path; observers } in
             fresh_labels ~upper:[ (set, { at = origin; kind }) ] ())
    | Scheme.List t -> List (copy polarity (Path.child path Path.Element) t)
    | Scheme.Record (fields, row) ->
        let fields = List.map (fun (f, t) -> (f, copy polarity (Path.child path (Path.Field f)) t)) fields in
        Record (fields, copy_row row)
    | Scheme.Function (params, result) ->
        let params = List.mapi (fun i t -> copy (flip polarity) (Path.child path (Path.Parameter i)) t) params in
        Function (params, copy polarity (Path.child path Path.Result) result)
    | Scheme.Var x ->
        (match type_var with
         | Some f -> f x
         | None ->
             (match Hashtbl.find_opt types x with
              | Some t -> t
              | None ->
                  let t = fresh_var ~level in
                  Hashtbl.add types x t;
                  t))
  and copy_row = function
    | Scheme.Closed -> Closed
    | Scheme.Row_var r ->
        (match row_var with
         | Some f -> f r
         | None ->
             (match Hashtbl.find_opt rows r with
              | Some row -> row
              | None ->
                  let lacks = Names.of_list (Option.value ~default:[] (List.assoc_opt r s.lacks)) in
                  let row = fresh_row ~level ~lacks in
                  Hashtbl.add rows r row;
                  row))
  in
  copy polarity [] s.body

(* Marks the variables deeper than [level] as generalized. Only variables
   created while typing the binding are that deep: anything reachable from
   an outer binding has been moved up to its level by unification. Label
   sets will never be generalized (formal core, section 3.2). *)
let rec generalize level t =
  match repr t with
  | Num | String | Never | Labels _ | Rigid _ -> ()
  | List t -> generalize level t
  | Function (params, result) ->
      List.iter (generalize level) params;
      generalize level result
  | Record (fields, row) ->
      let fields, row = record_fields fields row in
      List.iter (fun (_, t) -> generalize level t) fields;
      (match row with
       | Row_var r when r.row_level > level -> r.row_level <- generic_level
       | _ -> ())
  | Var v -> if v.level > level then v.level <- generic_level

(* A fresh copy of a local's type: its generalized variables become fresh
   ones at [level], and everything else is shared. *)
let instantiate_local level t =
  let types = Hashtbl.create 8 and rows = Hashtbl.create 8 in
  let rec copy t =
    match repr t with
    | (Num | String | Never | Labels _ | Rigid _) as t -> t
    | List t -> List (copy t)
    | Record (fields, row) ->
        let fields, row = record_fields fields row in
        let fields = List.map (fun (f, t) -> (f, copy t)) fields in
        Record (fields, copy_row row)
    | Function (params, result) ->
        let params = List.map copy params in
        Function (params, copy result)
    | Var v when v.level = generic_level ->
        (match Hashtbl.find_opt types v.id with
         | Some t -> t
         | None ->
             let t = if v.empty_origin then fresh_empty_origin_var ~level else fresh_var ~level in
             Hashtbl.add types v.id t;
             t)
    | Var _ as t -> t
  and copy_row = function
    | Row_var r when r.row_level = generic_level ->
        (match Hashtbl.find_opt rows r.row_id with
         | Some row -> row
         | None ->
             let row = fresh_row ~level ~lacks:r.lacks in
             Hashtbl.add rows r.row_id row;
             row)
    | row -> row
  in
  copy t

(* The ids of the bindings an expression mentions. Ids are unique in a
   file, so bindings inside the expression need not be removed. *)
let rec mentions acc (e : Core.expr) =
  match e.node with
  | Core.Var v -> Int_set.add v.id acc
  | Core.Num _ | Core.String _ | Core.Label _ | Core.Field _ | Core.Builtin _ -> acc
  | Core.List items -> List.fold_left mentions acc items
  | Core.Proj (e, _) -> mentions acc e
  | Core.Lambda (_, body) -> mentions acc body
  | Core.Apply (f, args) -> List.fold_left mentions (mentions acc f) args
  | Core.Eq (a, b) -> mentions (mentions acc a) b
  | Core.Case (e, branches) ->
      List.fold_left (fun acc (_, body) -> mentions acc body) (mentions acc e) branches
  | Core.Struct { bindings; result } ->
      let acc = List.fold_left (fun acc (b : Core.binding) -> mentions acc b.value) acc bindings in
      Option.fold ~none:acc ~some:(mentions acc) result

(* The strongly connected components of a struct's dependency graph, where
   a binding depends on the bindings its value mentions (formal core,
   section 4.2). Tarjan's algorithm emits a component after every
   component it depends on, so the result is in typing order. Each
   component keeps the source order of its bindings. *)
let components (bindings : Core.binding list) =
  let nodes = Array.of_list bindings in
  let n = Array.length nodes in
  let index_of_id = Hashtbl.create n in
  Array.iteri (fun i (b : Core.binding) -> Hashtbl.add index_of_id b.var.id i) nodes;
  let edges =
    Array.map
      (fun (b : Core.binding) ->
        Int_set.fold
          (fun id acc ->
            match Hashtbl.find_opt index_of_id id with
            | Some j -> j :: acc
            | None -> acc)
          (mentions Int_set.empty b.value) []
        |> List.sort compare)
      nodes
  in
  let index = Array.make n (-1) and lowlink = Array.make n 0 and on_stack = Array.make n false in
  let stack = ref [] and counter = ref 0 and result = ref [] in
  let rec visit v =
    index.(v) <- !counter;
    lowlink.(v) <- !counter;
    incr counter;
    stack := v :: !stack;
    on_stack.(v) <- true;
    List.iter
      (fun w ->
        if index.(w) < 0 then begin
          visit w;
          lowlink.(v) <- min lowlink.(v) lowlink.(w)
        end
        else if on_stack.(w) then lowlink.(v) <- min lowlink.(v) index.(w))
      edges.(v);
    if lowlink.(v) = index.(v) then begin
      let rec pop acc =
        match !stack with
        | w :: rest ->
            stack := rest;
            on_stack.(w) <- false;
            if w = v then w :: acc else pop (w :: acc)
        | [] -> assert false
      in
      let component = List.sort compare (pop []) in
      result := List.map (fun i -> nodes.(i)) component :: !result
    end
  in
  for v = 0 to n - 1 do
    if index.(v) < 0 then visit v
  done;
  List.rev !result

(* The number of arguments a function takes, as written: a function from
   {} takes none. *)
let written_arity params =
  match List.map repr params with
  | [ Record (fields, row) ] when record_fields fields row = ([], Closed) -> 0
  | _ -> List.length params

(* Turns a unification failure into a diagnostic at [loc]. [before] are
   snapshots of the actual and expected types, taken before unifying. *)
let report loc before failure =
  let position = position loc in
  let rigid_detail r = Printf.sprintf "%s stands for any type in %s" r.rigid_name r.rigid_scope in
  let detail =
    match failure with
    | Unify.Infinite _ -> error (Diagnostic.Infinite_type { position })
    (* Reported where the label and the case are, wherever the two sets
       happened to meet. *)
    | Unify.Unhandled_label { label; origin; handler; handled } ->
        error
          (Diagnostic.Unhandled_label
             { label; origin; handler = handler.at; handler_kind = handler.kind; handled })
    | Unify.Clash (Rigid r, _) | Unify.Clash (_, Rigid r) -> Some (rigid_detail r)
    | Unify.Clash _ -> None
    | Unify.Fixed_row r ->
        Some (Printf.sprintf "'%s' stands for any other fields in %s" (rigid_row_to_string r) r.rigid_row_scope)
    | Unify.Missing_field f -> Some (Printf.sprintf "the field '%s' is missing" f)
    | Unify.Extra_field f -> Some (Printf.sprintf "the field '%s' is not expected" f)
    | Unify.Duplicate_field f -> Some (Printf.sprintf "the field '%s' would appear twice" f)
    | Unify.Arity (e, a) -> Some (Printf.sprintf "a function with %d parameters cannot take %d" a e)
  in
  match strings_of_snapshots before with
  | [ actual; expected ] -> error (Diagnostic.Type_mismatch { actual; expected; detail; position })
  | _ -> assert false

(* Unifies, and turns a failure into a diagnostic at [loc]. *)
let unify_at loc ~expected ~actual =
  let before = [ snapshot actual; snapshot expected ] in
  try Unify.unify expected actual with Unify.Error failure -> report loc before failure

let rec infer env (e : Core.expr) : ty =
  match e.node with
  | Core.Num _ -> Num
  | Core.String _ -> String
  (* [Label]: {'a} ⊆ ℓ. *)
  | Core.Label l -> fresh_labels ~lower:[ (l, position e.loc) ] ()
  (* [Eq]: both sides have one type, and the result may be either label. *)
  | Core.Eq (a, b) ->
      let ta = infer env a in
      let tb = infer env b in
      unify_at b.loc ~expected:ta ~actual:tb;
      let here = position e.loc in
      fresh_labels ~lower:[ ("true", here); ("false", here) ] ()
  (* [Case]: the scrutinee is a label set that only the branch labels may
     reach, and every branch has the result's type. *)
  | Core.Case (scrutinee, branches) ->
      let t = infer env scrutinee in
      let labels = List.map fst branches in
      let handler = { at = position e.loc; kind = Diagnostic.Case } in
      let scrutinee_set = { label_id = fresh_id (); lower = []; upper = [ (labels, handler) ]; label_link = None } in
      unify_at scrutinee.loc ~expected:(Labels scrutinee_set) ~actual:t;
      env.cases := (scrutinee_set, labels, handler.at) :: !(env.cases);
      let result = fresh_var ~level:env.level in
      List.iter
        (fun (_, (body : Core.expr)) ->
          let tb = infer env body in
          unify_at body.loc ~expected:result ~actual:tb)
        branches;
      result
  | Core.Struct s -> infer_struct env s
  | Core.Var v ->
      (match Int_map.find_opt v.id env.vars with
       | Some t -> instantiate_local env.level t
       | None -> invalid_arg ("Infer.infer: unbound " ^ Core.var_to_string v))
  | Core.Field v ->
      (match env.fields with
       | Signatures signatures ->
           (match Hashtbl.find_opt signatures v.id with
            | Some s -> instantiate ~origin:(position e.loc) ~name:v.name env.level s
            | None -> invalid_arg ("Infer.infer: no signature for " ^ v.name))
       (* [FieldUse]: a fresh variable at the outermost level, since it is
          free in the spec's environment. Created deeper, it could be
          generalized with a local of a nested block, and the constraints
          on that local's later uses would never reach the usage. *)
       | Usages uses ->
           let t = fresh_var ~level:0 in
           uses := { field = v; at = position e.loc; ty = t } :: !uses;
           t)
  | Core.Builtin b ->
      instantiate ~origin:(position e.loc) ~name:(Builtins.to_string b) env.level (Builtins.scheme b)
  | Core.List items ->
      (* An empty list's element type is marked: a spec that only observes
         an empty list there gets Never (formal core, section 5.3). *)
      let element =
        match items with
        | [] -> fresh_empty_origin_var ~level:env.level
        | _ -> fresh_var ~level:env.level
      in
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

(* A brace group (formal core, section 4.3): a block has the type of its
   result, and a record has exactly its fields. *)
and infer_struct env (s : Core.struct_) =
  let env = infer_bindings env s.bindings in
  match s.result with
  | Some result -> infer env result
  | None ->
      let fields =
        List.filter_map
          (fun (b : Core.binding) ->
            if b.is_field then Some (b.var.name, Int_map.find b.var.id env.vars) else None)
          s.bindings
      in
      Record (fields, Closed)

(* Types bindings in dependency order, one component at a time (formal
   core, section 4.2). A component is typed one level deeper and then
   generalized, unless it contains a field of a nested record: then it is
   typed at the current level, so that nothing in it is ever generalized,
   not even by a later sibling that mentions it. *)
and infer_bindings env bindings =
  List.fold_left
    (fun env (component : Core.binding list) ->
      let generalized = not (List.exists (fun (b : Core.binding) -> b.is_field) component) in
      let inner = if generalized then { env with level = env.level + 1 } else env in
      let types = List.map (fun _ -> fresh_var ~level:inner.level) component in
      let add vars (b : Core.binding) t = Int_map.add b.var.id t vars in
      let inner = { inner with vars = List.fold_left2 add inner.vars component types } in
      List.iter2
        (fun (b : Core.binding) t ->
          let actual = infer inner b.value in
          unify_at b.value.loc ~expected:t ~actual)
        component types;
      if generalized then List.iter (generalize env.level) types;
      { env with vars = List.fold_left2 add env.vars component types })
    env (components bindings)

(* A branch is unreachable if its label is not in the final lower bound of
   the scrutinee's set (formal core, section 3.1). A case that nothing
   reaches at all is not reported: the problem there is the unused code
   around it. *)
let unreachable_branches cases =
  List.concat_map
    (fun (set, labels, position) ->
      match lower_bound set with
      | [] -> []
      | reaching ->
          List.filter_map
            (fun label ->
              if List.mem label reaching then None
              else Some (Diagnostic.Unreachable_branch { label; position }))
            labels)
    cases
  |> List.stable_sort (fun w1 w2 ->
         match w1, w2 with
         | Diagnostic.Unreachable_branch { position = p1; _ },
           Diagnostic.Unreachable_branch { position = p2; _ } ->
             compare (p1.line, p1.column) (p2.line, p2.column)
         | _ -> 0)

(* Infers the types of a file's locals, and the warnings found once every
   constraint is in. Fields have signatures, and are checked against them
   in step 7. *)
let file ?(fields = Hashtbl.create 8) (f : Core.file) =
  let locals = List.filter (fun (b : Core.binding) -> not b.is_field) f.bindings in
  let start = { (empty_env ()) with fields = Signatures fields } in
  let env = infer_bindings start locals in
  let types = List.map (fun (b : Core.binding) -> (b.var, Int_map.find b.var.id env.vars)) locals in
  (types, unreachable_branches (List.rev !(start.cases)))

(* The rigid variables a field's own signature is checked with: each
   generalization variable becomes a rigid one, and each row variable a
   rigid row with its lacks set (formal core, section 7.2). They take the
   names the signature prints, so that messages match it. *)
let skolems ~field (s : Scheme.t) =
  let scope = Printf.sprintf "the signature of '%s'" field in
  let type_names, row_names = Scheme.names s in
  let types = Hashtbl.create 8 and rows = Hashtbl.create 8 in
  let memo table key make =
    match Hashtbl.find_opt table key with
    | Some v -> v
    | None ->
        let v = make () in
        Hashtbl.add table key v;
        v
  in
  let type_var x = memo types x (fun () -> fresh_rigid ~name:(List.assoc x type_names) ~scope) in
  let row_var r =
    memo rows r (fun () ->
        let lacks = Names.of_list (Option.value ~default:[] (List.assoc_opt r s.lacks)) in
        fresh_rigid_row ?name:(List.assoc r row_names) ~lacks ~scope ())
  in
  (type_var, row_var)

(* Checks [e] against [expected], the part of the field [name]'s own
   signature at [path]. A lambda checked against a function type with as
   many parameters takes the parameter types from it, and its body is
   checked against the result, so that a conflict is reported where it is,
   as in [x + 1] for a parameter of a generic type, not at the whole
   lambda. Anything else is inferred, then unified. Both find the same
   constraints (formal core, section 7.2), in a different order.

   The path of a failure within the signature tells two cases apart (step
   7b): a field the specs do not observe in a result (R22), and a value
   where the specs only observed an empty list (R20). *)
let rec check_against ~name ~provenance ~path env (e : Core.expr) expected =
  match e.node, repr expected with
  | Core.Lambda (params, body), Function (expected_params, result)
    when List.length params = written_arity expected_params ->
      let types = match params with [] -> [] | _ -> expected_params in
      let vars =
        List.fold_left2 (fun vars (p : Core.var) t -> Int_map.add p.id t vars) env.vars params types
      in
      check_against ~name ~provenance ~path:(Path.child path Path.Result) { env with vars } body result
  | _ ->
      let actual = infer env e in
      let before = [ snapshot actual; snapshot expected ] in
      (try Unify.unify_at_path expected actual with
       | Unify.Error_at (failure, within) ->
           let at = path @ within in
           let sources = provenance.sources at in
           (match failure with
            | Unify.Extra_field extra when not (Path.negative at) ->
                error
                  (Diagnostic.Unobserved_field
                     { field = name; extra; where = Path.its at; position = position e.loc;
                       observers = List.map fst sources;
                       observed = List.fold_left (fun acc (_, fs) -> union acc fs) [] sources })
            | Unify.Clash (Never, actual) when List.mem_assoc at provenance.empty_lists ->
                error
                  (Diagnostic.Empty_list_result
                     { field = name; actual = to_string actual; where = Path.its at; position = position e.loc;
                       observers = List.assoc at provenance.empty_lists })
            | failure -> report e.loc before failure))

and union xs ys = List.fold_left (fun xs y -> if List.mem y xs then xs else xs @ [ y ]) xs ys

(* Checks a file's production code against its fields' signatures (formal
   core, section 7): the locals are inferred, then each field's body is
   checked against its signature, copied with flipped polarity (fresh⁻) and
   rigid variables ([Check]). Every local is generalized, so each check is
   independent of the others, except for the label sets of locals, which
   every check shares (section 3.2). Returns the locals' types, and the
   warnings found once every check is done.

   [provenance] gives, for each field by id, what its signature owes to
   its specs, so that messages can name them (step 7b). *)
let check ~signatures ?(provenance = fun _ -> no_provenance) (f : Core.file) =
  let locals = List.filter (fun (b : Core.binding) -> not b.is_field) f.bindings in
  let start = { (empty_env ()) with fields = Signatures signatures } in
  let env = infer_bindings start locals in
  List.iter
    (fun (b : Core.binding) ->
      if b.is_field then begin
        let s =
          match Hashtbl.find_opt signatures b.var.id with
          | Some s -> s
          | None -> invalid_arg ("Infer.check: no signature for " ^ b.var.name)
        in
        let type_var, row_var = skolems ~field:b.var.name s in
        let provenance = provenance b.var.id in
        let expected =
          instantiate ~polarity:Negative ~type_var ~row_var ~own:provenance ~origin:(position b.var.loc)
            ~name:b.var.name env.level s
        in
        check_against ~name:b.var.name ~provenance ~path:[] env b.value expected
      end)
    f.bindings;
  let types = List.map (fun (b : Core.binding) -> (b.var, Int_map.find b.var.id env.vars)) locals in
  (types, unreachable_branches (List.rev !(start.cases)))
