(** Preparation, generation, execution and reporting of specs. *)

val default_seed : int64

module Random : sig
  type t

  val create : int64 -> t
  val next : t -> int64

  (** Uniform draw in [0, bound), using rejection over 63 bits.
      [bound] must be positive. *)
  val bounded : t -> int -> int

  (** Independent stream states for a zero-based spec index and a one-based
      case number. The derivation is documented in run.ml. *)
  val case_seed : seed:int64 -> spec_index:int -> case_number:int -> int64
  val for_case : seed:int64 -> spec_index:int -> case_number:int -> t

  (** Streams keyed by spec, canonical assignments, draw IDs and case.
      Independent of rounds/queue positions; an empty instantiation gives
      exactly [case_seed]. IDs belong to one deterministic catalogue lineage. *)
  val instantiation_case_seed :
    seed:int64 -> spec_index:int -> case_number:int -> Recipe.instantiation -> int64
end

type some_value = private {
  var : Core.var;
  ty : Scheme.ty;
  loc : Core.location;
}

type row = private {
  id : int;
  name : string option;
  lacks : Ty.Names.t;
}

type prepared_spec = private {
  core : Core.spec;
  index : int;
  case_count : int;
  some_values : some_value list;
  type_variables : (int * string) list;
  rows : row list;
}

(** Collect some bindings, variables and complete row lacks sets once, in
    source/type traversal order. The caller must check the core first.
    Recipe draws and law subjects raise Unsupported_spec_execution until
    catalogue execution is implemented. *)
val prepare_spec : index:int -> Core.spec -> prepared_spec

module Generator : sig
  type namespaces

  (** Allocate one of these per run and share it across cases and specs.
      Different variable and row-field pools then have disjoint namespaces. *)
  val create_namespaces : unit -> namespaces

  type error = {
    spec_title : string;
    spec_loc : Core.location;
    binding : Core.var;
    some_loc : Core.location;
    ty : Scheme.ty;
    (** Required field names from the root to the uninhabited type. *)
    path : string list;
  }

  type t

  (** A fresh context per case. Creation samples no values or row shapes. *)
  val create :
    namespaces:namespaces -> ?seed:int64 -> ?instantiation:Recipe.instantiation ->
    case_number:int -> prepared_spec -> t

  (** Generate a prepared binding in this context's spec. Empty label sets
      and required Never types return structured errors. A list with an
      uninhabited element type returns [] without consuming randomness. *)
  val generate : t -> some_value -> (Eval.value, error) result
end

(** One successfully generated binding, retained in source order only up
    to the first problem. The failed generator itself has no input value. *)
type input = {
  var : Core.var;
  loc : Core.location;
  ty : Scheme.ty;
  value : Eval.value;
}

type problem =
  | Ensure_failed of Core.location
  | Generation_error of Generator.error
  | Runtime_error of Diagnostic.error

type failure = {
  case_number : int;
  inputs : input list;
  problem : problem;
}

type outcome = Passed | Failed of failure

type spec_result = {
  (** Retains the title, position and variable display names for reports. *)
  spec : Core.spec;
  case_count : int;
  (** Includes the unsuccessful attempt, if any. *)
  attempted_cases : int;
  (** Cases whose entries all succeeded, excluding an unsuccessful attempt. *)
  completed_cases : int;
  outcome : outcome;
}

type result = {
  (** The master replay seed, including for files with no specs. *)
  seed : int64;
  specs : spec_result list;
}

(** Initialize a checked file once, then run its specs in source order with
    fresh local slots and generation contexts per case. Stop a spec at its
    first problem and continue with the next spec. File initialization errors
    propagate as Diagnostic.Error; case diagnostics become Runtime_error.
    Internal invariant failures and other host exceptions propagate. *)
val file : ?seed:int64 -> Core.file -> result

type source_result = {
  run : result;
  warnings : Diagnostic.warning list;
}

(** Parse and lower once, check the retained core, then run it. Warnings
    appear once, in lowering/checking order. [on_warnings] is called once
    after successful checking, before file initialization, so callers can
    display warnings even if initialization raises. It defaults to no I/O.
    Source and file initialization errors propagate as Diagnostic.Error. *)
val source :
  ?seed:int64 -> ?on_warnings:(Diagnostic.warning list -> unit) ->
  Lexing.lexbuf -> source_result

module Rounds : sig
  type execution = {
    checked : Spec.checked;
    plan : Recipe.plan;
    result : spec_result;
  }
  type round = {
    number : int;
    snapshot : Recipe.t;
    executions : execution list;
    changes : Recipe.changes;
  }
  type result = {
    seed : int64;
    max_depth : int;
    grounding : Recipe.Grounding.result;
    catalogue : Recipe.t;
    rounds : round list;
    deferred : Recipe.successful_batch list;
  }

  (** Scheduling kernel over a checked file and its matching final metadata.
      Initialize once; execute each compatible instantiation once, with
      fixed draws for its whole quota and laws first within each snapshot.
      Commit whole successful batches at round end, reconsider deferred
      admissions after depth improvements, and stop at the admission fixed
      point. [max_depth] is explicit and nonnegative; CLI defaults come later.

      This result is an admission history, NOT an overall passing test run.
      Use [Catalogue.file] for final law coverage and overall outcomes. *)
  val file : ?seed:int64 -> max_depth:int -> Core.file -> Spec.checked list -> result
end

module Catalogue : sig
  type outcome = Pass | Fail | Inconclusive
  type subject = { request : Spec.request; recipes : Recipe.id list }
  type obligation = {
    subjects : Recipe.draw list;
    (** Complete instantiations with this fixed subject tuple, or why none
        exists. Auxiliary requests and generation cannot erase the tuple. *)
    plans : Recipe.plans;
    executions : Rounds.execution list;
  }
  type coverage = {
    subjects : subject list;
    obligations : obligation list;
    (** Individually applicable subjects with no compatible subject tuple. *)
    unmatched : Recipe.draw list;
    (** True exactly when ALL subject sets are empty. *)
    vacuous : bool;
  }
  type assumption = { recipe : Recipe.id; law : int }
  type spec_result = {
    checked : Spec.checked;
    executions : Rounds.execution list;
    plans : Recipe.plans;
    missing : Recipe.plan list;
    coverage : coverage option;
    (** Drawn entries with incomplete law coverage, for provenance reports.
        [law] is the checked spec's index. Does not change a successful
        consumer's own outcome; incomplete laws affect the whole run. *)
    assumptions : assumption list;
    outcome : outcome;
  }
  type result = {
    admission : Rounds.result;
    final_executions : Rounds.execution list;
    specs : spec_result list;
    warnings : Diagnostic.warning list;
    outcome : outcome;
  }

  (** Complete recipe-aware execution. Proven grounding gaps in ordinary
      specs raise Ungrounded_recipe before initialization. Law gaps are
      assessed against the final catalogue: no subjects is vacuous with a
      warning; any unchecked subject or tuple is inconclusive. Every full
      instantiation must run, including all compatible auxiliary choices.

      A final law pass executes outstanding work without staging/admission.
      Failed executions take precedence over incomplete coverage; recipes
      and successful independent batches remain admitted. [max_depth] is
      explicit; CLI defaults, reports and exit codes belong to 11f. *)
  val file : ?seed:int64 -> max_depth:int -> Core.file -> Spec.checked list -> result

  (** Final-pass kernel for an existing initialized execution context.
      Reuse the run's namespace allocator. [previous] includes successful
      and failed executions; neither is repeated. Returns only newly run
      laws, without staging any values or changing the supplied catalogue. *)
  val final_pass :
    seed:int64 -> catalogue:Recipe.t -> previous:Rounds.execution list ->
    namespaces:Generator.namespaces -> Eval.program -> Eval.Env.t ->
    Spec.checked list -> Rounds.execution list

  type source_result = { run : result; warnings : Diagnostic.warning list }

  (** Parse/lower/check and execute once. The combined warnings include
      vacuous laws after admission. The legacy source/CLI entry point keeps
      its gate until the new report and exit-status integration in 11f. *)
  val source : ?seed:int64 -> max_depth:int -> Lexing.lexbuf -> source_result
end

module Report : sig
  (** Render generated data as Duetto expressions. Non-integral numbers use
      exact parenthesized division expressions; strings use Duetto escapes.
      Opaque tokens use diagnostic notation, not source syntax, with generic
      pool names in first-occurrence order and one-based member numbers.
      Function values are internal invariant failures. *)
  val value : Eval.value -> string

  (** Like [value], sharing opaque names across this ordered list. *)
  val values : Eval.value list -> string list

  (** Pure, newline-terminated report: seed, one summary per spec and first
      problem details with the input prefix. Opaque names are shared within
      each failing case, using source type-variable and row-field names
      where available. Raw namespace numbers never appear in the report. *)
  val to_string : result -> string
end
