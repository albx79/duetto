module Type = struct
  type t = Scheme.ty

  exception Non_concrete

  let fields fields =
    let fields = List.sort (fun (a, _) (b, _) -> String.compare a b) fields in
    let rec check = function
      | (a, _) :: ((b, _) :: _ as rest) ->
          if a = b then invalid_arg "Recipe.Type: duplicate record field";
          check rest
      | _ -> ()
    in
    check fields;
    fields

  let of_scheme ty =
    let rec canonical = function
      | (Scheme.Num | Scheme.String | Scheme.Never) as ty -> ty
      | Scheme.Labels labels -> Scheme.Labels (List.sort_uniq String.compare labels)
      | Scheme.List ty -> Scheme.List (canonical ty)
      | Scheme.Record (fs, Scheme.Closed) ->
          Scheme.Record (fields (List.map (fun (name, ty) -> name, canonical ty) fs), Scheme.Closed)
      | Scheme.Function (params, result) ->
          let params = match params with [] -> [Scheme.Record ([], Scheme.Closed)] | _ -> params in
          Scheme.Function (List.map canonical params, canonical result)
      | Scheme.Var _ | Scheme.Record (_, Scheme.Row_var _) -> raise Non_concrete
    in
    try Some (canonical ty) with Non_concrete -> None

  let to_scheme ty = ty
  let compare = Stdlib.compare
  let contains_function = Scheme.contains_function
end

type id = int

type exclusion =
  | Non_concrete_type
  | Function_free_type
  | Spec_closure of Position.t
  | Opaque_value

let behavior value =
  (* Checked programs cannot form cycles through designated captures:
     recursive siblings contribute their external captures instead. Do not
     walk lexical environments, which contain unrelated values and cycles. *)
  let rec walk = function
    | Eval.Num _ | Eval.String _ | Eval.Label _ | Eval.Builtin _ -> Ok ()
    | Eval.Opaque _ -> Error Opaque_value
    | Eval.List values -> all values
    | Eval.Record fields -> all (List.map snd (Eval.Fields.bindings fields))
    | Eval.Closure closure ->
        if not (Eval.Captures.Sites.mem closure.site closure.program.production_sites) then
          Error (Spec_closure closure.site)
        else captures closure.captures
  and all = function
    | [] -> Ok ()
    | value :: rest -> (match walk value with Ok () -> all rest | Error _ as error -> error)
  and captures = function
    | [] -> Ok ()
    | slot :: rest ->
        (match walk (Eval.Env.read slot) with Ok () -> captures rest | Error _ as error -> error)
  in
  Eval.with_stack_error (fun () -> walk value)

type input = { binding : Core.var; ty : Scheme.ty; value : Eval.value }
type draw = { binding : Core.var; recipe : id }
type instantiation = {
  types : (int * Type.t) list;
  rows : (int * (string * Type.t) list) list;
  draws : draw list;
}

let no_inputs = { types = []; rows = []; draws = [] }

type producer = { index : int; title : string; loc : Core.location }
type origin = {
  producer : producer;
  binding : Core.var;
  instantiation : instantiation;
  case_number : int;
  generated_inputs : input list;
}

type entry = { id : id; ty : Type.t; value : Eval.value; origins : origin list }
module Entries = Map.Make (Int)
module Types = Map.Make (Type)

type t = {
  next_id : int;
  entries : entry Entries.t;
  by_type : id list Types.t;
}

let empty = { next_id = 0; entries = Entries.empty; by_type = Types.empty }
let entries catalogue = List.map snd (Entries.bindings catalogue.entries)
let find catalogue id = Entries.find_opt id catalogue.entries

(* Matching and concrete instantiation: see the 11c design in
   NEXT_STEPS.md. Request types use the spec's source variable IDs. *)

module Ids = Map.Make (Int)

type substitution = {
  bound_types : Type.t Ids.t;
  bound_rows : (string * Type.t) list Ids.t;
}

let no_substitution = { bound_types = Ids.empty; bound_rows = Ids.empty }

exception Mismatch

(* A request type under a substitution; unbound variables and rows stay. *)
let rec substitute s = function
  | (Scheme.Num | Scheme.String | Scheme.Never | Scheme.Labels _) as ty -> ty
  | Scheme.Var id as ty -> Option.value ~default:ty (Ids.find_opt id s.bound_types)
  | Scheme.List ty -> Scheme.List (substitute s ty)
  | Scheme.Function (params, result) ->
      Scheme.Function (List.map (substitute s) params, substitute s result)
  | Scheme.Record (fields, row) ->
      let fields = List.map (fun (name, ty) -> name, substitute s ty) fields in
      (match row with
       | Scheme.Row_var id when Ids.mem id s.bound_rows ->
           Scheme.Record (fields @ Ids.find id s.bound_rows, Scheme.Closed)
       | Scheme.Row_var _ | Scheme.Closed -> Scheme.Record (fields, row))

let subset a b = List.for_all (fun label -> List.mem label b) a

(* Extend [s] so that the canonical entry type [e] can be used as the
   request type [t]; [positive] is the polarity of the position. Variables
   and rows bind exactly; label sets and Never follow polarity. *)
let rec serves lacks s ~positive e t =
  match t, e with
  | Scheme.Var id, _ ->
      (match Ids.find_opt id s.bound_types with
       | Some bound -> if bound = e then s else raise Mismatch
       | None -> { s with bound_types = Ids.add id e s.bound_types })
  | _, Scheme.Never when positive -> s
  | Scheme.Never, _ when not positive -> s
  | Scheme.Num, Scheme.Num | Scheme.String, Scheme.String | Scheme.Never, Scheme.Never -> s
  | Scheme.Labels t, Scheme.Labels e ->
      if (if positive then subset e t else subset t e) then s else raise Mismatch
  | Scheme.List t, Scheme.List e -> serves lacks s ~positive e t
  | Scheme.Function (tp, tr), Scheme.Function (ep, er) ->
      let tp = match tp with [] -> [Scheme.Record ([], Scheme.Closed)] | _ -> tp in
      if List.length tp <> List.length ep then raise Mismatch;
      let s = List.fold_left2 (fun s e t -> serves lacks s ~positive:(not positive) e t) s ep tp in
      serves lacks s ~positive er tr
  | Scheme.Record (tf, row), Scheme.Record (ef, Scheme.Closed) ->
      let s = List.fold_left (fun s (name, t) ->
        match List.assoc_opt name ef with
        | Some e -> serves lacks s ~positive e t
        | None -> raise Mismatch) s tf in
      let extra = List.filter (fun (name, _) -> not (List.mem_assoc name tf)) ef in
      (match row with
       | Scheme.Closed -> if extra = [] then s else raise Mismatch
       | Scheme.Row_var id ->
           if List.exists (fun (name, _) -> Ty.Names.mem name (lacks id)) extra then raise Mismatch;
           (match Ids.find_opt id s.bound_rows with
            | Some bound -> if bound = extra then s else raise Mismatch
            | None -> { s with bound_rows = Ids.add id extra s.bound_rows }))
  | _ -> raise Mismatch

type plan = {
  instantiation : instantiation;
  generated : (Spec.request * Scheme.ty) list;
  case_count : int;
}

type obstacle =
  | Unfilled of { request : Spec.request; ty : Scheme.ty }
  | Emptied of { request : Spec.request; ty : Scheme.ty }
  | Undetermined of Spec.request

type plans =
  | Plans of plan list
  | Missing of Spec.request list
  | Incompatible of obstacle list

let drawn draws (request : Spec.request) =
  List.exists (fun (draw : draw) -> draw.binding.id = request.binding.id) draws

(* Every compatible combination, in enumeration order, drawing a request's
   entries from [choose]. A request is drawn when its type carries a
   function under the substitution so far. Rejections other than conflicts
   between entries are passed to [note]. *)
let search ?(note = ignore) (spec : Spec.checked) ~choose =
  let lacks = Spec.row_lacks spec.core in
  let complete s draws =
    let undetermined = List.filter (fun request ->
      let types, rows = Spec.anchored_variables [request] in
      not (List.for_all (fun id -> Ids.mem id s.bound_types) types
           && List.for_all (fun id -> Ids.mem id s.bound_rows) rows))
      (List.filter (drawn draws) spec.requests) in
    let generated = List.filter_map (fun (request : Spec.request) ->
      if drawn draws request then None else Some (request, substitute s request.ty)) spec.requests in
    let emptied = List.filter (fun ((request : Spec.request), ty) ->
      Option.is_some (Scheme.uninhabited_path ty)
      && Option.is_none (Scheme.uninhabited_path request.ty)) generated in
    List.iter (fun request -> note (Undetermined request)) undetermined;
    List.iter (fun (request, ty) -> note (Emptied { request; ty })) emptied;
    if undetermined <> [] || emptied <> [] then None
    else
      let draws = List.sort (fun (a : draw) (b : draw) -> compare a.binding.id b.binding.id) draws in
      Some {
        instantiation = { types = Ids.bindings s.bound_types; rows = Ids.bindings s.bound_rows; draws };
        generated;
        case_count = (if generated = [] then 1 else 100);
      }
  in
  let rec go s draws =
    let pending = List.find_opt (fun (request : Spec.request) ->
      not (drawn draws request) && Scheme.contains_function (substitute s request.ty)) spec.requests in
    match pending with
    | None -> Option.to_list (complete s draws)
    | Some request ->
        let served = List.filter_map (fun (entry : entry) ->
          match serves lacks s ~positive:true entry.ty request.ty with
          | s -> Some (s, entry)
          | exception Mismatch -> None) (choose request) in
        (* A request that carries no function in the source gets its whole
           function-carrying type from the substitution: no entry has it. *)
        if served = [] && not (List.exists (fun (r : Spec.request) ->
            r.binding.id = request.binding.id) spec.recipe_requests) then
          note (Unfilled { request; ty = substitute s request.ty });
        List.concat_map (fun (s, (entry : entry)) ->
          go s ({ binding = request.binding; recipe = entry.id } :: draws)) served
  in
  go no_substitution []

let plan catalogue (spec : Spec.checked) =
  let entries = entries catalogue in
  let lacks = Spec.row_lacks spec.core in
  let alone (request : Spec.request) (entry : entry) =
    match serves lacks no_substitution ~positive:true entry.ty request.ty with
    | _ -> true
    | exception Mismatch -> false in
  match List.filter (fun request -> not (List.exists (alone request) entries)) spec.recipe_requests with
  | _ :: _ as missing -> Missing missing
  | [] ->
      let obstacles = ref [] in
      let key = function
        | Unfilled { request; ty } -> 0, request.binding.id, Some ty
        | Emptied { request; ty } -> 1, request.binding.id, Some ty
        | Undetermined request -> 2, request.binding.id, None in
      let note obstacle =
        if not (List.exists (fun known -> key known = key obstacle) !obstacles) then
          obstacles := obstacle :: !obstacles in
      (match search ~note spec ~choose:(fun _ -> entries) with
       | [] -> Incompatible (List.rev !obstacles)
       | plans -> Plans plans)

let binding_type (spec : Spec.checked) instantiation ty =
  (* Unresolved variables and rows get IDs past the spec's own. *)
  let types, rows = Spec.anchored_variables spec.requests in
  let past ids = 1 + List.fold_left max (-1) ids in
  let type_base = past (types @ List.map fst spec.core.type_var_names) and row_base = past rows in
  let rec convert ~positive = function
    | Spec_type.Num -> Scheme.Num
    | Spec_type.String -> Scheme.String
    | Spec_type.Never -> Scheme.Never
    | Spec_type.Labels { lower; upper; _ } ->
        Scheme.Labels (if positive then lower else Option.value ~default:lower upper)
    | Spec_type.List ty -> Scheme.List (convert ~positive ty)
    | Spec_type.Function (params, result) ->
        Scheme.Function (List.map (convert ~positive:(not positive)) params, convert ~positive result)
    | Spec_type.Record (fields, row) ->
        let fields = List.map (fun (name, ty) -> name, convert ~positive ty) fields in
        (match row with
         | Spec_type.Closed -> Scheme.Record (fields, Scheme.Closed)
         | Spec_type.Rigid_row { id; _ } ->
             (match List.assoc_opt id instantiation.rows with
              | Some extra -> Scheme.Record (fields @ extra, Scheme.Closed)
              | None -> Scheme.Record (fields, Scheme.Row_var id))
         | Spec_type.Unresolved_row { id; _ } -> Scheme.Record (fields, Scheme.Row_var (row_base + id)))
    | Spec_type.Rigid id ->
        Option.value ~default:(Scheme.Var id) (List.assoc_opt id instantiation.types)
    | Spec_type.Unresolved { empty_origin = true; _ } -> Scheme.Never
    | Spec_type.Unresolved { id; _ } -> Scheme.Var (type_base + id)
  in
  convert ~positive:true ty

type candidate = { ty : Type.t; value : Eval.value; origin : origin }
type batch = {
  spec : Spec.checked;
  instantiation : instantiation;
  required : int;
  completed : int;
  (* None means failure; successful earlier cases are discarded. *)
  staged : candidate list option;
}
type successful_batch = candidate list
type unfinished = Failed | Incomplete of { completed : int; required : int }

let unique_sorted name key items =
  let items = List.sort (fun a b -> compare (key a) (key b)) items in
  let rec check = function
    | a :: (b :: _ as rest) ->
        if key a = key b then invalid_arg ("Recipe: duplicate " ^ name);
        check rest
    | _ -> ()
  in
  check items;
  items

let begin_batch ~snapshot ~(spec : Spec.checked) ~instantiation ~case_count =
  if case_count <= 0 then invalid_arg "Recipe.begin_batch: non-positive case count";
  let types = unique_sorted "type argument" fst instantiation.types in
  let rows = unique_sorted "row argument" fst instantiation.rows
      |> List.map (fun (id, fields) -> id, unique_sorted "row field" fst fields) in
  let draws = unique_sorted "recipe input" (fun (draw : draw) -> draw.binding.id) instantiation.draws in
  List.iter (fun (draw : draw) ->
    if Option.is_none (find snapshot draw.recipe) then
      invalid_arg "Recipe.begin_batch: draw is absent from the snapshot") draws;
  let instantiation = { types; rows; draws } in
  (* The instantiation must be exactly what matching gives for its draws. *)
  let choose request = List.filter_map (fun (draw : draw) ->
    if draw.binding.id = request.Spec.binding.id then find snapshot draw.recipe else None) draws in
  let key i = i.types, i.rows, List.map (fun (draw : draw) -> draw.binding.id, draw.recipe) i.draws in
  (match search spec ~choose with
   | [plan] when key plan.instantiation = key instantiation -> ()
   | _ -> invalid_arg "Recipe.begin_batch: instantiation is not a compatible assignment for this spec");
  { spec; instantiation; required = case_count; completed = 0; staged = Some [] }

let pass_case batch ~inputs ~values =
  let staged = match batch.staged with
    | None -> invalid_arg "Recipe.pass_case: failed batch"
    | Some staged -> staged in
  if batch.completed = batch.required then invalid_arg "Recipe.pass_case: completed batch";
  let values = unique_sorted "candidate binding" (fun ((v : Core.var), _, _) -> v.id) values in
  List.iter (fun (binding, _, _) ->
    if not (List.exists (fun (v, _) -> v = binding) batch.spec.bindings) then
      invalid_arg "Recipe.pass_case: candidate is not a named binding of this spec") values;
  let inputs = unique_sorted "generated input" (fun (input : input) -> input.binding.id) inputs in
  List.iter (fun (input : input) ->
    if not (List.exists (fun (request : Spec.request) ->
      request.binding = input.binding && request.kind = Spec.Sample) batch.spec.requests) then
      invalid_arg "Recipe.pass_case: input is not a some binding of this spec";
    if List.exists (fun (draw : draw) -> draw.binding = input.binding) batch.instantiation.draws then
      invalid_arg "Recipe.pass_case: input is both generated and drawn") inputs;
  let producer = { index = batch.spec.index; title = batch.spec.core.title; loc = batch.spec.core.loc } in
  let case_number = batch.completed + 1 in
  let staged, excluded = List.fold_left (fun (staged, excluded) ((binding : Core.var), _) ->
    match List.find_opt (fun ((v : Core.var), _, _) -> v.id = binding.id) values with
    | None -> staged, excluded
    | Some (_, ty, value) ->
        let eligible = match Type.of_scheme ty with
          | None -> Error Non_concrete_type
          | Some ty when not (Type.contains_function ty) -> Error Function_free_type
          | Some ty -> (match behavior value with Ok () -> Ok ty | Error _ as error -> error) in
        (match eligible with
         | Error reason -> staged, (binding, reason) :: excluded
         | Ok ty ->
             let origin = { producer; binding; instantiation = batch.instantiation;
                            case_number; generated_inputs = inputs } in
             { ty; value; origin } :: staged, excluded))
    (staged, []) batch.spec.bindings in
  { batch with completed = case_number; staged = Some staged }, List.rev excluded

let fail batch = { batch with staged = None }
let finish batch = match batch.staged with
  | None -> Error Failed
  | Some _ when batch.completed <> batch.required ->
      Error (Incomplete { completed = batch.completed; required = batch.required })
  | Some staged -> Ok (List.rev staged)

(* A case/binding in one concrete instantiation has one deterministic
   construction origin. Compare only this key, never lexical environments
   or the generated values stored for replay. *)
let same_origin a b =
  let key origin =
    origin.producer.index, origin.producer.loc, origin.binding.id, origin.case_number,
    origin.instantiation.types, origin.instantiation.rows,
    List.map (fun (draw : draw) -> draw.binding.id, draw.recipe) origin.instantiation.draws in
  key a = key b

type changes = { added : id list; origins_added : id list }

let commit catalogue batches =
  (* Dependencies must predate this commit. A successful batch cannot be
     moved to a catalogue that lacks the recipes from its input snapshot. *)
  List.iter (List.iter (fun (candidate : candidate) ->
    List.iter (fun (draw : draw) ->
      if Option.is_none (find catalogue draw.recipe) then
        invalid_arg "Recipe.commit: dependency is absent from the catalogue")
      candidate.origin.instantiation.draws)) batches;
  let admit (catalogue, changes) (candidate : candidate) =
    let ids = Option.value ~default:[] (Types.find_opt candidate.ty catalogue.by_type) in
    let existing = List.find_opt (fun id ->
      Eval.equal candidate.value (Entries.find id catalogue.entries).value) ids in
    match existing with
    | Some id ->
        let entry = Entries.find id catalogue.entries in
        if List.exists (same_origin candidate.origin) entry.origins then catalogue, changes
        else
          let entry = { entry with origins = entry.origins @ [candidate.origin] } in
          let origins_added = if List.mem id changes.origins_added then changes.origins_added
            else id :: changes.origins_added in
          { catalogue with entries = Entries.add id entry catalogue.entries }, { changes with origins_added }
    | None ->
        let id = catalogue.next_id in
        let entry = { id; ty = candidate.ty; value = candidate.value; origins = [candidate.origin] } in
        { next_id = id + 1;
          entries = Entries.add id entry catalogue.entries;
          by_type = Types.add candidate.ty (ids @ [id]) catalogue.by_type },
        { changes with added = id :: changes.added }
  in
  let catalogue, changes = List.fold_left (fun state batch -> List.fold_left admit state batch)
      (catalogue, { added = []; origins_added = [] }) batches in
  catalogue, { added = List.rev changes.added; origins_added = List.rev changes.origins_added }
