(* Spec elaboration (formal core, section 5): typing a spec's body to find
   what it says about each field of the file. Each occurrence of a field is
   one usage, with its own usage type; extraction (step 6) reads them. *)

open Ty

type usage = {
  field : Core.var;
  (* The spec, by its position among the file's specs, and its title. *)
  spec : int;
  spec_title : string;
  (* Where the field occurs. *)
  at : Position.t;
  (* Frozen: extraction only reads it. *)
  ty : ty;
}

type request_kind = Sample | Subject of Core.law_mark

type request = {
  binding : Core.var;
  (* Expanded source type, with the spec's source variable IDs. The final
     solved binding type is also retained in [checked.bindings]. *)
  ty : Scheme.ty;
  loc : Core.location;
  kind : request_kind;
}

type checked = {
  index : int;
  core : Core.spec;
  (* All named spec bindings, in source order, from the final re-check. *)
  bindings : (Core.var * Spec_type.t) list;
  requests : request list;
  recipe_requests : request list;
  subjects : request list;
  (* Source IDs, including anonymous rows. Anchoring is a runtime role;
     these variables remain rigid while checking. *)
  anchored_types : int list;
  anchored_rows : int list;
}

type elaboration = {
  usages : usage list;
  warnings : Diagnostic.warning list;
  checked : checked;
}

let requests (spec : Core.spec) =
  List.filter_map (function
    | Core.Some_value (binding, ty, loc) -> Some { binding; ty; loc; kind = Sample }
    | Core.Every_value (binding, ty, mark, loc) ->
        Some { binding; ty; loc; kind = Subject mark }
    | Core.Let _ | Core.Ensure _ -> None) spec.entries

let anchored_variables requests =
  let types = ref [] and rows = ref [] in
  let add ids id = if not (List.mem id !ids) then ids := id :: !ids in
  let rec walk = function
    | Scheme.Num | Scheme.String | Scheme.Never | Scheme.Labels _ -> ()
    | Scheme.Var id -> add types id
    | Scheme.List t -> walk t
    | Scheme.Record (fields, row) ->
        List.iter (fun (_, t) -> walk t) fields;
        (match row with Scheme.Closed -> () | Scheme.Row_var id -> add rows id)
    | Scheme.Function (params, result) -> List.iter walk params; walk result
  in
  List.iter (fun request -> walk request.ty) requests;
  List.rev !types, List.rev !rows

let scope = "this spec"
let position (loc : Ast.location) = loc.start_pos

(* The lacks set of each row variable of the spec's some/every types: the
   fields next to it in every occurrence, computed before typing anything
   (formal core, section 5.2). *)
let row_lacks (spec : Core.spec) =
  let lacks = Hashtbl.create 8 in
  let rec walk = function
    | Scheme.Num | Scheme.String | Scheme.Never | Scheme.Labels _ | Scheme.Var _ -> ()
    | Scheme.List t -> walk t
    | Scheme.Record (fields, row) ->
        List.iter (fun (_, t) -> walk t) fields;
        (match row with
         | Scheme.Closed -> ()
         | Scheme.Row_var r ->
             let known = Option.value ~default:Names.empty (Hashtbl.find_opt lacks r) in
             Hashtbl.replace lacks r (Names.union known (Names.of_list (List.map fst fields))))
    | Scheme.Function (params, result) ->
        List.iter walk params;
        walk result
  in
  List.iter (function
    | Core.Some_value (_, t, _) | Core.Every_value (_, t, _, _) -> walk t
    | _ -> ()) spec.entries;
  fun r -> Option.value ~default:Names.empty (Hashtbl.find_opt lacks r)

(* The usages of one spec, the [index]-th of its file, and the warnings
   found in it.

   With [signatures], the spec is re-typed instead (formal core, section
   7.4, step 4): each use of a field instantiates its signature, so a spec
   whose uses are each compatible with the signatures, but which is
   ill-typed as a whole, is caught here (case R14). It then has no
   usages. *)
let elaborate_full ?signatures ~index (spec : Core.spec) =
  (* [Some/Every]: each ?A is one rigid variable for the whole spec, and
     each row variable, named or not, a rigid row with its lacks set. *)
  let lacks = row_lacks spec in
  let rigid_types = Hashtbl.create 8 and rigid_rows = Hashtbl.create 8 in
  let memo table key make =
    match Hashtbl.find_opt table key with
    | Some v -> v
    | None ->
        let v = make () in
        Hashtbl.add table key v;
        v
  in
  let type_var x =
    memo rigid_types x (fun () -> fresh_rigid ~name:(List.assoc x spec.type_var_names) ~scope)
  in
  let row_var r =
    memo rigid_rows r (fun () ->
        fresh_rigid_row ?name:(List.assoc_opt r spec.row_var_names) ~lacks:(lacks r) ~scope ())
  in
  let uses = ref [] in
  let fields =
    match signatures with
    | Some signatures -> Infer.Signatures signatures
    | None -> Infer.Usages uses
  in
  let env = { (Infer.empty_env ()) with level = 1; fields } in
  (* [Let]: spec locals are never generalized, so every local is bound up
     front, and the entries are typed in source order. *)
  let vars =
    List.fold_left
      (fun vars entry ->
        match entry with
        | Core.Let (v, _) -> Infer.Int_map.add v.Core.id (fresh_var ~level:env.level) vars
        | (Core.Some_value (v, t, loc) | Core.Every_value (v, t, _, loc)) as entry ->
            let name = match entry with Core.Every_value _ -> "every" | _ -> "some" in
            let t =
              Infer.instantiate ~type_var ~row_var ~origin:(position loc) ~name env.level
                (Scheme.of_ty t)
            in
            Infer.Int_map.add v.Core.id t vars
        | Core.Ensure _ -> vars)
      env.vars spec.entries
  in
  let env = { env with vars } in
  List.iter
    (function
      | Core.Let (v, e) ->
          let t = Infer.infer env e in
          Infer.unify_at e.loc ~expected:(Infer.Int_map.find v.id vars) ~actual:t
      | Core.Some_value _ | Core.Every_value _ -> ()
      (* [Ensure]: the expression is 'true or 'false. *)
      | Core.Ensure (e, loc) ->
          let t = Infer.infer env e in
          let handler = { at = position loc; kind = Diagnostic.Ensure } in
          Infer.unify_at e.loc ~expected:(fresh_labels ~upper:[ ([ "true"; "false" ], handler) ] ()) ~actual:t)
    spec.entries;
  (* Solving (section 5.3): each usage is frozen. *)
  let usages =
    List.rev_map
      (fun (use : Infer.field_use) ->
        { field = use.field; spec = index; spec_title = spec.title; at = use.at; ty = Usage.freeze use.ty })
      !uses
  in
  let type_ids = Hashtbl.create 8 and row_ids = Hashtbl.create 8 in
  Hashtbl.iter (fun source -> function
    | Rigid r -> Hashtbl.add type_ids r.rigid_id source
    | _ -> assert false) rigid_types;
  Hashtbl.iter (fun source -> function
    | Rigid_row r -> Hashtbl.add row_ids r.rigid_row_id source
    | _ -> assert false) rigid_rows;
  let freeze = Spec_type.freezer
      ~type_id:(Hashtbl.find type_ids) ~row_id:(Hashtbl.find row_ids) () in
  let bindings = List.filter_map (function
    | Core.Let (v, _) | Core.Some_value (v, _, _) | Core.Every_value (v, _, _, _) ->
        Some (v, freeze (Infer.Int_map.find v.id vars))
    | Core.Ensure _ -> None) spec.entries in
  let requests = requests spec in
  let recipe_requests = List.filter (fun request -> Scheme.contains_function request.ty) requests in
  let subjects = List.filter (fun request -> match request.kind with
      | Subject _ -> true | Sample -> false) requests in
  let anchored_types, anchored_rows = anchored_variables recipe_requests in
  {
    usages;
    warnings = Infer.unreachable_branches (List.rev !(env.cases));
    checked = { index; core = spec; bindings; requests; recipe_requests;
                subjects; anchored_types; anchored_rows };
  }

let elaborate ?signatures ~index spec =
  let result = elaborate_full ?signatures ~index spec in
  result.usages, result.warnings

(* Retain metadata only from re-checking against the selected signatures. *)
let check_file ~signatures (f : Core.file) =
  let results = List.mapi (fun index spec -> elaborate_full ~signatures ~index spec) f.specs in
  List.map (fun result -> result.checked) results,
  List.concat_map (fun result -> result.warnings) results

(* The usages of every spec of a file, in source order, and the warnings
   found in them; or, with [signatures], no usages, and the warnings found
   when the specs are re-typed. *)
let file ?signatures (f : Core.file) =
  let results = List.mapi (fun index spec -> elaborate ?signatures ~index spec) f.specs in
  (List.concat_map fst results, List.concat_map snd results)
