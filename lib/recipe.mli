(** Catalogue storage and successful producer batches. Matching, concrete
    instantiation, depth limits and scheduling are separate stages; the
    source runner still rejects recipe execution. *)

module Type : sig
  (** A concrete expanded type, canonicalized for exact structural identity.
      This is not the compatibility relation used to select recipes. *)
  type t

  val of_scheme : Scheme.ty -> t option
  val to_scheme : t -> Scheme.ty
  val compare : t -> t -> int
  val contains_function : t -> bool
end

type id = private int

type exclusion =
  | Non_concrete_type
  | Function_free_type
  | Spec_closure of Position.t
  | Opaque_value

(** Walk records, lists and designated closure captures, including hidden
    data and transitively captured functions. Builtins are production code.
    All reachable capture slots must already be initialized. *)
val behavior : Eval.value -> (unit, exclusion) result

type input = {
  binding : Core.var;
  ty : Scheme.ty;
  value : Eval.value;
}

type draw = { binding : Core.var; recipe : id }

type instantiation = {
  types : (int * Type.t) list;
  rows : (int * (string * Type.t) list) list;
  draws : draw list;
}

val no_inputs : instantiation

type producer = {
  index : int;
  title : string;
  loc : Core.location;
}

type origin = private {
  producer : producer;
  binding : Core.var;
  instantiation : instantiation;
  case_number : int;
  generated_inputs : input list;
}

type entry = private {
  id : id;
  ty : Type.t;
  value : Eval.value;
  origins : origin list;
}

(** Persistent catalogues are round snapshots. Commit returns a new one;
    every previous snapshot, including its origins, remains unchanged. *)
type t

val empty : t
val entries : t -> entry list
val find : t -> id -> entry option

type batch
type successful_batch
type unfinished = Failed | Incomplete of { completed : int; required : int }

(** One batch per checked spec instantiation. Draws must name requests of
    this spec and entries present in [snapshot]. Type/row substitutions and
    draws are canonicalized for provenance identity; variable IDs must
    belong to this spec. Matching validates their compatibility in step 11c.
    Positive quotas only. *)
val begin_batch :
  snapshot:t -> spec:Spec.checked -> instantiation:instantiation -> case_count:int -> batch

(** Record one whole passing case, in order. Supply named spec bindings and
    their instantiated types, obtained from checked metadata (never inferred
    from runtime closures). Unresolved types and fixtures are excluded.

    The caller evaluates all entries/ensures before this call, so closure
    captures are initialized. Only supplied named bindings are candidates;
    unnamed/intermediate values are never discovered or catalogued.
    Repeated or foreign bindings are caller errors.
    Candidates are staged in source order, independent of input list order. *)
val pass_case :
  batch -> inputs:input list -> values:(Core.var * Scheme.ty * Eval.value) list ->
  batch * (Core.var * exclusion) list

(** A failed ensure, generation error or runtime error discards every case's
    candidates. An aborted batch can never yield a successful batch. *)
val fail : batch -> batch
val finish : batch -> (successful_batch, unfinished) result

type changes = { added : id list; origins_added : id list }

(** Commit successful batches in caller order, then case/binding order.
    Equal concrete types and Duetto-equal values share an ID and retain all
    distinct origins. Recommitting the same origins is idempotent. Existing
    values and IDs are retained, including when a value is drawn and rebound.
    The target must extend the batches' input snapshots; dependencies must
    already exist before this commit. Use one catalogue lineage per run.
    This storage operation has no depth policy; scheduling must apply that
    policy before enabling source execution. *)
val commit : t -> successful_batch list -> t * changes
