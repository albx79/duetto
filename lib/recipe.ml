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

let instantiation_key i =
  List.sort compare i.types,
  List.sort compare (List.map (fun (id, fields) -> id, Type.fields fields) i.rows),
  List.sort compare (List.map (fun (draw : draw) -> draw.binding.id, draw.recipe) i.draws)

let compare_instantiation a b = compare (instantiation_key a) (instantiation_key b)

type producer = { index : int; title : string; loc : Core.location }
type origin = {
  producer : producer;
  binding : Core.var;
  instantiation : instantiation;
  case_number : int;
  generated_inputs : input list;
}

type entry = { id : id; ty : Type.t; value : Eval.value; origins : origin list; depth : int }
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

let origin_depth catalogue origin =
  match origin.instantiation.draws with
  | [] -> 0
  | draws ->
      let deepest = List.fold_left (fun depth (draw : draw) ->
        match find catalogue draw.recipe with
        | Some entry -> max depth entry.depth
        | None -> invalid_arg "Recipe.origin_depth: dependency is absent") 0 draws in
      if deepest = max_int then invalid_arg "Recipe.origin_depth: depth exhausted";
      deepest + 1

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

let candidates catalogue (spec : Spec.checked) (request : Spec.request) =
  let lacks = Spec.row_lacks spec.core in
  List.filter (fun (entry : entry) ->
    match serves lacks no_substitution ~positive:true entry.ty request.ty with
    | _ -> true
    | exception Mismatch -> false) (entries catalogue)

let subject_combinations catalogue (spec : Spec.checked) =
  let lacks = Spec.row_lacks spec.core in
  let rec combine substitution draws = function
    | [] -> [List.rev draws]
    | (request : Spec.request) :: rest ->
        List.concat_map (fun (entry : entry) ->
          match serves lacks substitution ~positive:true entry.ty request.ty with
          | s -> combine s ({ binding = request.binding; recipe = entry.id } :: draws) rest
          | exception Mismatch -> []) (entries catalogue) in
  (* Do not require all variables to be determined yet: an auxiliary draw
     may anchor variables skipped by a subject's positive Never. *)
  combine no_substitution [] spec.subjects

let plan ?(fixed = []) catalogue (spec : Spec.checked) =
  let entries = entries catalogue in
  let seen = ref [] in
  List.iter (fun (draw : draw) ->
    if List.mem draw.binding.id !seen
       || not (List.exists (fun (r : Spec.request) -> r.binding = draw.binding) spec.requests)
       || Option.is_none (find catalogue draw.recipe) then
      invalid_arg "Recipe.plan: invalid fixed draw";
    seen := draw.binding.id :: !seen) fixed;
  let choose (request : Spec.request) = match List.find_opt (fun (draw : draw) ->
    draw.binding.id = request.binding.id) fixed with
    | None -> entries
    | Some draw -> [Option.get (find catalogue draw.recipe)] in
  let lacks = Spec.row_lacks spec.core in
  let alone (request : Spec.request) (entry : entry) =
    match serves lacks no_substitution ~positive:true entry.ty request.ty with
    | _ -> true
    | exception Mismatch -> false in
  match List.filter (fun request -> not (List.exists (alone request) (choose request))) spec.recipe_requests with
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
      let plans = search ~note spec ~choose |> List.filter (fun plan ->
        List.for_all (fun (fixed : draw) -> List.exists (fun (draw : draw) ->
          draw.binding.id = fixed.binding.id && draw.recipe = fixed.recipe)
          plan.instantiation.draws) fixed) in
      (match plans with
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
let constructions batch = List.map (fun (c : candidate) -> c.ty, c.origin) batch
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

type changes = { added : id list; origins_added : id list; depths_lowered : id list }

let admit ~max_depth catalogue batches =
  if max_depth < 0 then invalid_arg "Recipe.admit: negative depth limit";
  (* Dependencies must predate this commit. A successful batch cannot be
     moved to a catalogue that lacks the recipes from its input snapshot. *)
  List.iter (List.iter (fun (candidate : candidate) ->
    List.iter (fun (draw : draw) ->
      if Option.is_none (find catalogue draw.recipe) then
        invalid_arg "Recipe.commit: dependency is absent from the catalogue")
      candidate.origin.instantiation.draws)) batches;
  let original = catalogue in
  let existing catalogue candidate =
    let ids = Option.value ~default:[] (Types.find_opt candidate.ty catalogue.by_type) in
    List.find_opt (fun id ->
      Eval.equal candidate.value (Entries.find id catalogue.entries).value) ids in
  let admit (catalogue, pending) (candidate : candidate) =
    let ids = Option.value ~default:[] (Types.find_opt candidate.ty catalogue.by_type) in
    match existing catalogue candidate with
    | Some id ->
        let entry = Entries.find id catalogue.entries in
        if List.exists (same_origin candidate.origin) entry.origins then catalogue, pending
        else
          let entry = { entry with origins = entry.origins @ [candidate.origin] } in
          { catalogue with entries = Entries.add id entry catalogue.entries }, pending
    | None ->
        let depth = origin_depth catalogue candidate.origin in
        if depth > max_depth then catalogue, candidate :: pending else
        let id = catalogue.next_id in
        let entry = { id; ty = candidate.ty; value = candidate.value;
                      origins = [candidate.origin]; depth } in
        { next_id = id + 1;
          entries = Entries.add id entry catalogue.entries;
          by_type = Types.add candidate.ty (ids @ [id]) catalogue.by_type },
        pending
  in
  (* Relax only downward from established finite depths. Self-references
     introduced by deduplication therefore cannot invent a base case. *)
  let rec relax catalogue =
    let changed = ref false in
    let entries = Entries.map (fun entry ->
      let depth = List.fold_left (fun d origin -> min d (origin_depth catalogue origin))
          entry.depth entry.origins in
      if depth < entry.depth then changed := true;
      { entry with depth }) catalogue.entries in
    let catalogue = { catalogue with entries } in
    if !changed then relax catalogue else catalogue
  in
  let rec settle catalogue candidates =
    let catalogue, pending = List.fold_left admit (catalogue, []) candidates in
    let catalogue = relax catalogue and pending = List.rev pending in
    if List.exists (fun candidate -> origin_depth catalogue candidate.origin <= max_depth
      || Option.is_some (existing catalogue candidate)) pending then
      settle catalogue pending
    else catalogue, pending
  in
  let catalogue, pending = settle catalogue (List.concat batches) in
  let added = ref [] and origins_added = ref [] and depths_lowered = ref [] in
  Entries.iter (fun id entry -> match find original id with
    | None -> added := id :: !added
    | Some before ->
        if List.length entry.origins > List.length before.origins then
          origins_added := id :: !origins_added;
        if entry.depth < before.depth then depths_lowered := id :: !depths_lowered) catalogue.entries;
  catalogue,
  { added = List.rev !added; origins_added = List.rev !origins_added;
    depths_lowered = List.rev !depths_lowered },
  (if pending = [] then [] else [pending])

let commit catalogue batches =
  let catalogue, changes, _ = admit ~max_depth:(max_int - 1) catalogue batches in
  catalogue, changes

module Grounding = struct
  type output = { spec : Spec.checked; binding : Core.var; ty : Scheme.ty }
  type need = { request : Spec.request; producers : output list }
  type node = { spec : Spec.checked; needs : need list }
  type gap = { spec : Spec.checked; need : need }
  type result = {
    nodes : node list;
    possible : int list;
    blocked : gap list;
    cycles : int list list;
  }

  (* This is a finite may-produce relation, not the concrete matcher.
     Forget variable equalities and correlations between requests/outputs.
     An edge may be spurious; absence of an edge must be conclusive. *)
  let rec may_serve ~producer_lacks ~request_lacks ~positive e t =
    let recur = may_serve ~producer_lacks ~request_lacks in
    match e, t with
    | Scheme.Var _, _ | _, Scheme.Var _ -> true
    | Scheme.Never, _ when positive -> true
    | _, Scheme.Never when not positive -> true
    | Scheme.Num, Scheme.Num | Scheme.String, Scheme.String | Scheme.Never, Scheme.Never -> true
    | Scheme.Labels e, Scheme.Labels t -> if positive then subset e t else subset t e
    | Scheme.List e, Scheme.List t -> recur ~positive e t
    | Scheme.Function (ep, er), Scheme.Function (tp, tr) ->
        let params = function [] -> [Scheme.Record ([], Scheme.Closed)] | ps -> ps in
        let ep = params ep and tp = params tp in
        List.length ep = List.length tp
        && List.for_all2 (recur ~positive:(not positive)) ep tp && recur ~positive er tr
    | Scheme.Record (ef, er), Scheme.Record (tf, tr) ->
        let allows lacks row name = match row with
          | Scheme.Closed -> false
          | Scheme.Row_var id -> not (Ty.Names.mem name (lacks id)) in
        List.for_all (fun (name, t) -> match List.assoc_opt name ef with
          | Some e -> recur ~positive e t
          | None -> allows producer_lacks er name) tf
        && List.for_all (fun (name, _) ->
          List.mem_assoc name tf || allows request_lacks tr name) ef
    | _ -> false

  let outputs (spec : Spec.checked) =
    (* Substitution can turn a data request into a draw and anchor further
       variables. Compute a may-anchor closure without enumerating types. *)
    let rec may_function types rows = function
      | Scheme.Function _ -> true
      | Scheme.Var id -> List.mem id types
      | Scheme.List t -> may_function types rows t
      | Scheme.Record (fields, row) ->
          List.exists (fun (_, t) -> may_function types rows t) fields
          || (match row with Scheme.Closed -> false | Scheme.Row_var id -> List.mem id rows)
      | _ -> false in
    let rec anchors types rows =
      let requests = List.filter (fun (request : Spec.request) ->
        may_function types rows request.ty) spec.requests in
      let ts, rs = Spec.anchored_variables requests in
      let ts = List.sort_uniq compare (types @ ts) and rs = List.sort_uniq compare (rows @ rs) in
      if ts = types && rs = rows then ts, rs else anchors ts rs in
    let types, rows = anchors [] [] in
    let rec concrete = function
      | Scheme.Var id -> List.mem id types
      | Scheme.List t -> concrete t
      | Scheme.Function (ps, r) -> List.for_all concrete ps && concrete r
      | Scheme.Record (fs, row) ->
          List.for_all (fun (_, t) -> concrete t) fs
          && (match row with Scheme.Closed -> true | Scheme.Row_var id -> List.mem id rows)
      | _ -> true in
    List.filter_map (fun (binding, ty) ->
      (* Draw bindings are already catalogue entries, not constructions.
         Including them would turn every missing producer into a self-cycle. *)
      let constructed = List.exists (function
        | Core.Let (v, _) -> v = binding | _ -> false) spec.core.entries in
      let ty = binding_type spec no_inputs ty in
      if constructed && concrete ty && may_function types rows ty then Some { spec; binding; ty }
      else None) spec.bindings

  let analyze specs =
    let outputs = List.concat_map outputs specs in
    let nodes = List.map (fun (spec : Spec.checked) ->
      let needs = List.map (fun (request : Spec.request) ->
        let producers = List.filter (fun (output : output) ->
          may_serve ~producer_lacks:(Spec.row_lacks output.spec.core)
            ~request_lacks:(Spec.row_lacks spec.core) ~positive:true output.ty request.ty) outputs in
        { request; producers }) spec.recipe_requests in
      { spec; needs }) specs in
    let rec reach possible =
      let next = List.filter_map (fun (node : node) ->
        if List.for_all (fun need -> List.exists (fun (output : output) ->
          List.mem output.spec.index possible) need.producers) node.needs
        then Some node.spec.index else None) nodes in
      if possible = next then possible else reach next in
    let possible = reach [] in
    let blocked = List.concat_map (fun (node : node) ->
      List.filter_map (fun need ->
        if List.exists (fun (output : output) -> List.mem output.spec.index possible) need.producers
        then None else Some { spec = node.spec; need }) node.needs) nodes in
    let pending = List.filter (fun (node : node) -> not (List.mem node.spec.index possible)) nodes in
    let edges id =
      let node = List.find (fun (node : node) -> node.spec.index = id) pending in
      List.concat_map (fun need -> List.map (fun (output : output) -> output.spec.index) need.producers) node.needs
      |> List.filter (fun id -> not (List.mem id possible)) |> List.sort_uniq compare in
    let rec visit seen = function
      | [] -> seen
      | id :: rest when List.mem id seen -> visit seen rest
      | id :: rest -> visit (id :: seen) (edges id @ rest) in
    let rec components = function
      | [] -> []
      | id :: rest ->
          let forward = visit [] [id] in
          let component = id :: List.filter (fun other ->
            List.mem other forward && List.mem id (visit [] [other])) rest in
          let remaining = List.filter (fun id -> not (List.mem id component)) rest in
          let cyclic = List.length component > 1 || List.mem id (edges id) in
          (if cyclic then [component] else []) @ components remaining in
    { nodes; possible; blocked;
      cycles = components (List.map (fun (node : node) -> node.spec.index) pending) }
end
