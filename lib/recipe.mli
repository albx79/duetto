(** Catalogue storage, matching, depth-limited admission, law applicability
    and conservative grounding. Complete execution lives in Run. *)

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

(** Canonical comparison of type/row assignments and (binding ID, recipe
    ID) draws, independent of list order and display metadata. *)
val compare_instantiation : instantiation -> instantiation -> int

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
  depth : int;
}

(** Persistent catalogues are round snapshots. Commit returns a new one;
    every previous snapshot, including its origins, remains unchanged. *)
type t

val empty : t
val entries : t -> entry list
val find : t -> id -> entry option

(** Zero without draws; otherwise one plus the greatest current input
    depth. Actual dependencies are retained, including self-references. *)
val origin_depth : t -> origin -> int

type batch
type successful_batch

(** Candidate types and construction origins, without exposing stored values.
    In a deferred batch these are the candidates still outside the limit. *)
val constructions : successful_batch -> (Type.t * origin) list

type unfinished = Failed | Incomplete of { completed : int; required : int }

(** One compatible combination of entries for a spec's draws. *)
type plan = {
  instantiation : instantiation;
  (** The requests that are not drawn, in source order, with their types
      after substitution: the generator's input. Unbound variables and rows
      remain opaque. *)
  generated : (Spec.request * Scheme.ty) list;
  (** 100 if anything is generated, including opaque tokens; otherwise 1. *)
  case_count : int;
}

(** Why a combination was rejected, other than a conflict between its
    entries (a variable or row that two entries bind differently). *)
type obstacle =
  (** A request that carries no function in the source, but does after
      substitution, and that no entry can fill: a missing recipe of [ty]. *)
  | Unfilled of { request : Spec.request; ty : Scheme.ty }
  (** A generated [some] that substitution left uninhabited, with its
      substituted type. *)
  | Emptied of { request : Spec.request; ty : Scheme.ty }
  (** A drawn request whose variables or rows the entry does not determine,
      as when [() -> Never] fills [() -> [A]]. *)
  | Undetermined of Spec.request

type plans =
  | Plans of plan list
  (** These function-carrying requests have no entry that serves them, even
      on their own. *)
  | Missing of Spec.request list
  (** Every function-carrying request has entries, but no combination is
      compatible. The obstacles that rejected combinations met, without
      duplicates, in the order found; empty when every rejection was a
      conflict between entries. *)
  | Incompatible of obstacle list

(** Every compatible combination for [spec] in [snapshot], in enumeration
    order: requests are drawn in source order, as soon as their type carries
    a function under the substitution so far; entries in ID order.

    An entry serves a request when their structures agree. Label sets
    follow polarity (a positive position needs the entry's labels within the
    request's, a negative one the reverse), as does [Never]. Variables and
    rows bind exactly to the entry's subterms and leftover fields, which must
    avoid the row's lacks set, and every occurrence must agree. A spec
    without draws has exactly one plan. [fixed] restricts named requests
    to the supplied entry IDs, while preserving source-order matching.
    Duplicate, foreign or absent fixed draws are caller errors. *)
val plan : ?fixed:draw list -> t -> Spec.checked -> plans

(** Entries individually compatible with a request, in catalogue order.
    Includes entries whose Never positions leave variables undetermined;
    another request may determine them in a complete instantiation. *)
val candidates : t -> Spec.checked -> Spec.request -> entry list

(** Structurally compatible tuples of all marked subjects, in source/ID
    order, independently of auxiliary requests or generation. Variables
    skipped by Never may remain undetermined here. Use [plan ~fixed:tuple]
    to find complete instantiations and report unavailable auxiliaries. *)
val subject_combinations : t -> Spec.checked -> draw list list

(** A checked binding type under an instantiation, for [pass_case]. Label
    variables denote their lower bound at positive positions and their
    upper bound, if any, at negative ones; empty-list variables become
    [Never]. Opaque and unresolved variables and rows remain variables, so
    the result is concrete exactly when the binding's type is. *)
val binding_type : Spec.checked -> instantiation -> Spec_type.t -> Scheme.ty

(** One batch per checked spec instantiation. Draws must name entries
    present in [snapshot], and the instantiation must be exactly the plan
    that matching gives for these draws (in any order). Positive quotas
    only; the quota is the caller's. *)
val begin_batch :
  snapshot:t -> spec:Spec.checked -> instantiation:instantiation -> case_count:int -> batch

(** Record one whole passing case, in order. Supply named spec bindings and
    their instantiated types, obtained from checked metadata with
    [binding_type] (never inferred from runtime closures). Unresolved types and fixtures are excluded.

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

type changes = { added : id list; origins_added : id list; depths_lowered : id list }

(** Commit successful batches in caller order, then case/binding order.
    Equal concrete types and Duetto-equal values share an ID and retain all
    distinct origins. Recommitting the same origins is idempotent. Existing
    values and IDs are retained, including when a value is drawn and rebound.
    The target must extend the batches' input snapshots; dependencies must
    already exist before this commit. Use one catalogue lineage per run.
    This convenience operation has no practical depth limit. *)
val commit : t -> successful_batch list -> t * changes

(** Admit within a nonnegative depth limit and relax existing depths to
    their minimum over origins. Return deferred candidates as opaque batches
    for reconsideration after later depth improvements, without re-execution.
    A deeper origin of an existing entry is retained even beyond the limit;
    it adds neither an entry nor work. Admission and depth relaxation reach
    a fixed point before returning. Changes list IDs in ascending order. *)
val admit :
  max_depth:int -> t -> successful_batch list -> t * changes * successful_batch list

module Grounding : sig
  type output = { spec : Spec.checked; binding : Core.var; ty : Scheme.ty }
  type need = { request : Spec.request; producers : output list }
  type node = { spec : Spec.checked; needs : need list }
  type gap = { spec : Spec.checked; need : need }
  type result = {
    nodes : node list;
    (** Potential reachability, not proof of a concrete instantiation. *)
    possible : int list;
    (** No potentially reachable producer. An empty producer list means
        no producer; otherwise follow the graph to missing roots/cycles. *)
    blocked : gap list;
    (** Ungrounded strongly connected components, in source order. *)
    cycles : int list list;
  }

  (** Finite, conservative analysis of checked producer schemas. Forgets
      shared-variable equalities and correlations through construction chains;
      it never treats bounded runtime exploration as an impossibility proof.
      Eligibility and success are decided at runtime. Dynamic draws can add
      runtime requirements. Reports facts without deciding law exemptions
      or emitting diagnostics; Run applies the outcome policy. *)
  val analyze : Spec.checked list -> result
end
