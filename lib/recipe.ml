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
  List.iter (fun (id, _) ->
    if not (List.mem_assoc id spec.core.type_var_names) then
      invalid_arg "Recipe.begin_batch: type argument is not a variable of this spec") types;
  let _, row_ids = Spec.anchored_variables spec.requests in
  List.iter (fun (id, _) ->
    if not (List.mem id row_ids) then
      invalid_arg "Recipe.begin_batch: row argument is not a variable of this spec") rows;
  let draws = unique_sorted "recipe input" (fun (draw : draw) -> draw.binding.id) instantiation.draws in
  List.iter (fun (draw : draw) ->
    if not (List.exists (fun (request : Spec.request) -> request.binding = draw.binding) spec.requests) then
      invalid_arg "Recipe.begin_batch: draw is not a request of this spec";
    if Option.is_none (find snapshot draw.recipe) then
      invalid_arg "Recipe.begin_batch: draw is absent from the snapshot") draws;
  { spec; instantiation = { types; rows; draws }; required = case_count; completed = 0; staged = Some [] }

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
