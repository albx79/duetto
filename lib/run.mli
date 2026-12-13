(** Preparation and deterministic generation for checked core specs. *)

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
    source/type traversal order. The caller must check the core first. *)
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
    namespaces:namespaces -> ?seed:int64 -> case_number:int -> prepared_spec -> t

  (** Generate a prepared binding in this context's spec. Empty label sets
      and required Never types return structured errors. A list with an
      uninhabited element type returns [] without consuming randomness. *)
  val generate : t -> some_value -> (Eval.value, error) result
end
