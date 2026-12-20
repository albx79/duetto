type position = Position.t

(* A use of a field in a spec, for messages. *)
type spec_use = {
  spec : string;
  at : position;
}

(* What restricts a label set, for messages: a case, an ensure, the
   signature of a field or built-in used somewhere, or a position of the
   field being checked, which only the labels its specs observe or handle
   may reach (formal core, section 7.2). *)
type handler_kind =
  | Case
  | Ensure
  | Signature of string
  | Result_of of {
      field : string;
      (* "its result" *)
      where : string;
      observers : spec_use list;
    }

(* Where a label comes from, for messages: an expression, or the specs
   that pass it to a field being checked (formal core, section 7.2). *)
type label_origin =
  | At of position
  | Passed of {
      (* "parameter 1 of 'f'" *)
      where : string;
      specs : spec_use list;
    }

(* Why no use of a field can supply its signature (formal core, sections
   6.4 and 8.2). A [where] is a phrase naming a position in the field's
   type, such as "the result of 'same'" or "its result". *)
type extraction_conflict =
  (* R13, R16: the most general use leaves a position unconstrained.
     [parameter] when the position is one that callers fill. *)
  | Unconstrained of { use : spec_use; where : string; parameter : bool }
  (* R25: one spec observes one position with different types. *)
  | Join_types of { spec : string; where : string; types : (string * position) list }
  (* R23: a use observes a field that a complete result lacks. *)
  | Incomplete_result of {
      observer : spec_use;
      field : string;
      complete : spec_use;
      where : string;
    }
  (* R24: two complete results with different fields. *)
  | Different_results of { where : string; results : (string * spec_use) list }
  (* R7: a case, or another handler, does not handle a label that another
     use observes ([observed]) or handles. *)
  | Unhandled_observation of {
      label : string;
      handler : spec_use;
      handler_kind : handler_kind;
      observer : spec_use;
      observed : bool;
      where : string;
    }
  (* R26, R28: each spec observes some labels, and none observes them all.
     [passed] for a parameter, where specs pass the labels. *)
  | Split_labels of { where : string; passed : bool; sides : (string * string list) list }
  (* R27: each spec observes some fields, and none observes them all. *)
  | Split_fields of { where : string; sides : (string * string list) list }
  (* R2: two record types for one parameter, neither fitting the other. *)
  | Incompatible_records of { where : string; records : (string * spec_use) list }
  (* R1: concrete types that differ, and no use is generic. *)
  | Concrete_uses of { where : string; uses : (string * spec_use) list }
  (* R10: a generic spec relates two positions, and another use breaks the
     relationship. *)
  | Broken_relationship of {
      stated : spec_use;
      first : string;
      second : string;
      user : spec_use;
      types : string * string;
    }
  (* R11: each spec is generic in a different position. *)
  | Partially_generic of { sides : (string * string) list }
  (* R3, and any other incompatibility: a use that the most general
     candidate does not cover. *)
  | Not_an_instance of {
      use : spec_use;
      use_type : string;
      general : spec_use;
      general_type : string;
    }

(* Initialization-order witnesses. A chain starts at a binding, ensure
   or block result, then follows declarations. [at] is the position of
   each reference. *)
type initialization_binding = {
  name : string;
  position : position;
}

type initialization_action = Calls | Mentions | Reads

type initialization_site =
  | Binding of initialization_binding
  | Ensure_at of position
  | Result_at of position

type initialization_step = {
  source : initialization_site;
  target : initialization_binding;
  action : initialization_action;
  at : position;
}

type error =
  | Unexpected_character of {
      character: string;
      position: position;
    }
  | Invalid_utf8 of {
      byte: int;
      position: position;
    }
  | Unterminated_string of {
      position: position;
    }
  | Invalid_escape of {
      sequence: string;
      position: position;
    }

  | Unexpected_token of {
      token: string;
      position: position;
    }
  | Unexpected_end_of_input of {
      position: position;
    }
  | Misplaced_comparison of {
      operator: string;
      position: position;
    }
  | Reserved_token of {
      token: string;
      position: position;
    }
  | Invalid_spec_title_character of {
      character: string;
      position: position;
    }
  | Missing_spec_title of {
      position: position;
    }
  | Keyword_as_name of {
      keyword: string;
      position: position;
    }
  | Missing_expression of {
      keyword: string;
      position: position;
    }
  | Unclosed_title_mark of {
      position: position;
    }
  | Invalid_title_mark of {
      text: string;
      position: position;
    }
  | Nested_spec of {
      title: string;
      position: position;
    }
  | Field_in_block of {
      name: string;
      is_type: bool;
      position: position;
    }
  | Result_in_file of {
      position: position;
    }
  | Tuple_type of {
      position: position;
    }
  | Do_in_file of {
      position: position;
    }
  | Field_in_spec of {
      name: string;
      is_type: bool;
      position: position;
    }
  | Do_in_spec of {
      position: position;
    }
  | Result_in_spec of {
      position: position;
    }

  (* Lowering (lib/lower.ml). *)
  | Unknown_name of {
      name: string;
      position: position;
    }
  | Defined_later of {
      name: string;
      position: position;
    }
  | Duplicate_name of {
      name: string;
      position: position;
    }
  | Duplicate_type of {
      name: string;
      position: position;
    }
  | Duplicate_field of {
      name: string;
      position: position;
    }
  | Duplicate_label of {
      label: string;
      position: position;
    }
  | Unknown_type of {
      name: string;
      position: position;
    }
  | Type_arity of {
      name: string;
      expected: int;
      actual: int;
      position: position;
    }
  | Invalid_union_member of {
      position: position;
    }
  | Type_variable_reintroduced of {
      name: string;
      position: position;
    }
  | Some_outside_spec of {
      position: position;
    }
  | Invalid_law of {
      message: string;
      position: position;
    }
  | Unsupported_spec_execution of {
      feature: string;
      position: position;
    }
  | Ungrounded_recipe of {
      spec_title: string;
      ty: string;
      position: position;
      producers: spec_use list;
    }
  | Not_supported of {
      feature: string;
      position: position;
    }

  (* Initialization order (lib/init_order.ml). *)
  | Initialization_order of {
      binding : initialization_binding;
      initializing : initialization_site;
      chain : initialization_step list;
    }

  (* Type inference (lib/infer.ml). Types are printed with shared variable
     names. *)
  | Type_mismatch of {
      actual: string;
      expected: string;
      detail: string option;
      position: position;
    }
  | Infinite_type of {
      position: position;
    }
  | Not_a_function of {
      actual: string;
      position: position;
    }
  | Wrong_arity of {
      expected: int;
      actual: int;
      position: position;
    }
  | Unhandled_label of {
      label: string;
      origin: label_origin;
      handler: position;
      handler_kind: handler_kind;
      (* The labels the handler does accept. *)
      handled: string list;
    }

  (* Checking a field against its signature (formal core, section 7.2). *)
  (* R22: the field returns a record with a field no spec observes. *)
  | Unobserved_field of {
      field: string;
      extra: string;
      (* "its result" *)
      where: string;
      position: position;
      observers: spec_use list;
      observed: string list;
    }
  (* R20: the field returns a value where its specs only observed an
     empty list. *)
  | Empty_list_result of {
      field: string;
      actual: string;
      where: string;
      position: position;
      observers: spec_use list;
    }

  (* Signature extraction (lib/extract.ml). *)
  | Unused_field of { name: string; position: position }
  | Extraction_conflict of {
      name: string;
      position: position;
      conflict: extraction_conflict;
    }

  (* Execution (lib/eval.ml). Direct calls from a host may have no source
     expression; expression evaluation always supplies its entry position. *)
  | Runtime_stack_overflow of { position: position option }

exception Error of error

type warning =
  | Vacuous_law of { title: string; position: position }
  | Repeated_union_member of {
      member: string;
      position: position;
    }
  (* A case branch for a label that never reaches the case (formal core,
     section 3.1). *)
  | Unreachable_branch of {
      label: string;
      position: position;
    }

let string_of_position = Position.to_string

let capitalize = String.capitalize_ascii

let string_of_use u = Printf.sprintf "spec '%s' (%s)" u.spec (string_of_position u.at)

(* 'a, 'a and 'b, 'a, 'b and 'c *)
let and_list = function
  | [] -> ""
  | [ x ] -> x
  | xs ->
      let rev = List.rev xs in
      String.concat ", " (List.rev (List.tl rev)) ^ " and " ^ List.hd rev

let string_of_labels labels = and_list (List.map (fun l -> "'" ^ l) labels)

let both_or_all n = if n = 2 then "both" else "all of them"

(* "from 4:9", or "which spec 'P' (1:30) passes to parameter 1 of 'f'" *)
let string_of_origin = function
  | At p -> "from " ^ string_of_position p
  | Passed { where; specs } ->
      Printf.sprintf "which %s %s to %s"
        (and_list (List.map string_of_use specs))
        (if List.length specs = 1 then "passes" else "pass")
        where

(* " (spec 'P' (1:30))", or nothing when no spec is known. *)
let string_of_observers = function
  | [] -> ""
  | uses -> " (" ^ and_list (List.map string_of_use uses) ^ ")"

(* [name] is the field whose signature could not be extracted; [where]
   phrases already name it where needed. *)
let string_of_conflict name = function
  | Unconstrained { use; where; parameter } ->
      Printf.sprintf "The most general use of '%s', in %s, does not constrain %s; %s"
        name (string_of_use use) where
        (if parameter then "call it with an argument of a known type there"
         else "add an ensure that does")
  | Join_types { spec; where; types } ->
      Printf.sprintf "Spec '%s' observes %s with different types: %s" spec where
        (and_list (List.map (fun (t, at) -> Printf.sprintf "%s at %s" t (string_of_position at)) types))
  | Incomplete_result { observer; field; complete; where } ->
      Printf.sprintf "%s observes the field '%s' of %s, but %s observes the whole record, which has no '%s'"
        (capitalize (string_of_use observer)) field where (string_of_use complete) field
  | Different_results { where; results } ->
      Printf.sprintf "Specs observe different whole records at %s: %s; a record has one set of fields"
        where
        (and_list (List.map (fun (t, u) -> Printf.sprintf "%s in %s" t (string_of_use u)) results))
  | Unhandled_observation { label; handler; handler_kind; observer; observed; where } ->
      let who, verb =
        match handler_kind with
        | Case -> ("The case in " ^ string_of_use handler, "does not handle")
        | Ensure -> ("The ensure in " ^ string_of_use handler, "does not accept")
        | Signature f -> (Printf.sprintf "'%s', used in %s," f (string_of_use handler), "does not accept")
        (* Only checking a field produces this kind; extraction never does. *)
        | Result_of { field; _ } -> (Printf.sprintf "'%s'" field, "does not accept")
      in
      Printf.sprintf "%s %s '%s, which %s %s at %s" who verb label (string_of_use observer)
        (if observed then "observes" else "handles") where
  | Split_labels { where; passed; sides } ->
      let verb = if passed then "passes" else "observes" in
      let described =
        and_list (List.map (fun (s, ls) -> Printf.sprintf "spec '%s' %s %s" s verb (string_of_labels ls)) sides)
      in
      (* Every label, in the order the specs mention them. *)
      let all =
        List.fold_left (fun acc l -> if List.mem l acc then acc else acc @ [ l ]) []
          (List.concat_map snd sides)
      in
      if passed then
        Printf.sprintf "%s to %s; one spec must pass %s, or use some(%s)" (capitalize described) where
          (both_or_all (List.length all))
          (String.concat " | " (List.map (fun l -> "'" ^ l) all))
      else
        Printf.sprintf "%s at %s; one spec must observe %s" (capitalize described) where
          (both_or_all (List.length all))
  | Split_fields { where; sides } ->
      let fields = function
        | [ f ] -> Printf.sprintf "the field '%s'" f
        | fs -> "the fields " ^ and_list (List.map (fun f -> "'" ^ f ^ "'") fs)
      in
      let described =
        and_list (List.map (fun (s, fs) -> Printf.sprintf "spec '%s' observes %s" s (fields fs)) sides)
      in
      let all = List.sort_uniq compare (List.concat_map snd sides) in
      Printf.sprintf "%s of %s; one spec must observe %s" (capitalize described) where
        (both_or_all (List.length all))
  | Incompatible_records { where; records } ->
      Printf.sprintf "%s to %s; records are exact, so neither fits the other"
        (capitalize
           (and_list (List.map (fun (t, u) -> Printf.sprintf "%s passes %s" (string_of_use u) t) records)))
        where
  | Concrete_uses { where; uses } ->
      Printf.sprintf "The uses of %s have different types: %s, and none is generic; did you mean some(?A)?"
        where
        (and_list (List.map (fun (t, u) -> Printf.sprintf "%s in %s" t (string_of_use u)) uses))
  | Broken_relationship { stated; first; second; user; types = t1, t2 } ->
      Printf.sprintf "%s states that %s and %s of '%s' have the same type, but %s uses %s and %s there"
        (capitalize (string_of_use stated)) first second name (string_of_use user) t1 t2
  | Partially_generic { sides } ->
      Printf.sprintf "%s; neither use is more general than the other, so one spec must be generic in %s"
        (capitalize
           (and_list (List.map (fun (s, where) -> Printf.sprintf "spec '%s' is generic in %s" s where) sides)))
        (both_or_all (List.length sides))
  | Not_an_instance { use; use_type; general; general_type } ->
      Printf.sprintf "%s uses '%s' as %s, which does not fit %s from %s"
        (capitalize (string_of_use use)) name use_type general_type (string_of_use general)

let string_of_error = function
  | Unexpected_character { character; position } ->
      Printf.sprintf "Unexpected character '%s' at %s"
        character (string_of_position position)

  | Invalid_utf8 { byte; position } ->
      Printf.sprintf "The byte 0x%02X at %s is not valid UTF-8 (source files must be UTF-8)"
        byte (string_of_position position)

  | Unterminated_string { position } ->
      Printf.sprintf "Unterminated string literal starting at %s"
        (string_of_position position)

  | Invalid_escape { sequence; position } ->
      Printf.sprintf "Invalid escape sequence '%s' at %s"
        sequence (string_of_position position)


  | Unexpected_token { token; position } ->
      Printf.sprintf "Unexpected token '%s' at %s"
        token (string_of_position position)

  | Misplaced_comparison { operator; position } ->
      Printf.sprintf
        "Unexpected '%s' at %s: a comparison names its ordering, as in 'ord ? a %s b', and comparisons cannot be chained"
        operator (string_of_position position) operator

  | Unexpected_end_of_input { position } ->
      Printf.sprintf "Unexpected end of input at %s"
        (string_of_position position)

  | Reserved_token { token; position } ->
      Printf.sprintf "The token '%s' at %s is reserved for future use"
        token (string_of_position position)

  | Invalid_spec_title_character { character = "}"; position } ->
      Printf.sprintf
        "A spec title cannot contain '}', at %s (is the '{' after the title missing?)"
        (string_of_position position)

  | Invalid_spec_title_character { character; position } ->
      Printf.sprintf "A spec title cannot contain '%s', at %s"
        character (string_of_position position)

  | Unclosed_title_mark { position } ->
      Printf.sprintf "The '`' at %s in a spec title is not closed"
        (string_of_position position)

  | Invalid_title_mark { text; position } ->
      Printf.sprintf
        "The mark `%s` at %s is not an interface name: a mark is a type name, such as `Ordering` or `m.Ordering`"
        text (string_of_position position)

  | Nested_spec { title; position } ->
      Printf.sprintf
        "The spec '%s' at %s is inside a nested struct; specs are allowed only at file level"
        title (string_of_position position)

  | Field_in_block { name; is_type = false; position } ->
      Printf.sprintf
        "The field '%s' at %s is in a block: a brace group that ends with '<<' cannot have fields (use '%s = ...' for a local)"
        name (string_of_position position) name

  | Field_in_block { name; is_type = true; position } ->
      Printf.sprintf
        "The public type '%s' at %s is in a block: a brace group that ends with '<<' cannot have public types (use '%s = ...' for a private type)"
        name (string_of_position position) name

  | Tuple_type { position } ->
      Printf.sprintf
        "The parenthesised types at %s are not followed by '->': Duetto has no tuple types"
        (string_of_position position)

  | Result_in_file { position } ->
      Printf.sprintf
        "The '<<' at %s is at file level: a file is a static struct and has no result"
        (string_of_position position)

  | Do_in_file { position } ->
      Printf.sprintf
        "The 'do' at %s is at file level: a file is a static struct and performs no actions"
        (string_of_position position)

  | Field_in_spec { name; is_type = false; position } ->
      Printf.sprintf
        "The field '%s' at %s is in a spec: a spec body cannot have fields (use '%s = ...' for a local)"
        name (string_of_position position) name

  | Field_in_spec { name; is_type = true; position } ->
      Printf.sprintf
        "The public type '%s' at %s is in a spec: a spec body cannot have public types (use '%s = ...' for a private type)"
        name (string_of_position position) name

  | Do_in_spec { position } ->
      Printf.sprintf
        "The 'do' at %s is in a spec: a spec body performs no actions"
        (string_of_position position)

  | Result_in_spec { position } ->
      Printf.sprintf
        "The '<<' at %s is in a spec: a spec body has no result"
        (string_of_position position)

  | Missing_spec_title { position } ->
      Printf.sprintf "The spec at %s has no title"
        (string_of_position position)

  | Keyword_as_name { keyword; position } ->
      Printf.sprintf "'%s' at %s is a keyword and cannot be used as a name"
        keyword (string_of_position position)

  | Missing_expression { keyword; position } ->
      Printf.sprintf "'%s' at %s needs an expression"
        keyword (string_of_position position)

  | Unknown_name { name; position } ->
      Printf.sprintf "Unknown name '%s' at %s"
        name (string_of_position position)

  | Defined_later { name; position } ->
      Printf.sprintf
        "'%s' at %s is defined later in the same struct: a binding that is not a lambda is visible only to later entries"
        name (string_of_position position)

  | Initialization_order { binding; chain; _ } ->
      let declarations =
        List.concat_map
          (fun { source; target; _ } ->
            match source with Binding b -> [ b; target ] | Ensure_at _ | Result_at _ -> [ target ])
          chain
      in
      let name binding =
        if List.exists
             (fun other -> other.name = binding.name && other.position <> binding.position)
             declarations
        then Printf.sprintf "%s at %s" binding.name (string_of_position binding.position)
        else binding.name
      in
      let step { source; target; action; _ } =
        let source =
          match source with
          | Binding b -> name b
          | Ensure_at position -> "ensure at " ^ string_of_position position
          | Result_at position -> "block result at " ^ string_of_position position
        in
        let verb = match action with Calls -> "calls" | Mentions -> "mentions" | Reads -> "reads" in
        Printf.sprintf "%s %s %s" source verb (name target)
      in
      Printf.sprintf "'%s' at %s is used before it is initialized:\n  %s"
        binding.name (string_of_position binding.position)
        (String.concat ", " (List.map step chain))

  | Duplicate_name { name; position } ->
      Printf.sprintf "'%s' at %s is already defined in the same scope"
        name (string_of_position position)

  | Duplicate_type { name; position } ->
      Printf.sprintf "The type '%s' at %s is already defined in the same scope"
        name (string_of_position position)

  | Duplicate_field { name; position } ->
      Printf.sprintf "The record type at %s has the field '%s' more than once"
        (string_of_position position) name

  | Duplicate_label { label; position } ->
      Printf.sprintf "The label '%s at %s already has a branch in the same case"
        label (string_of_position position)

  | Unknown_type { name; position } ->
      Printf.sprintf "Unknown type '%s' at %s"
        name (string_of_position position)

  | Type_arity { name; expected; actual; position } ->
      Printf.sprintf "The type '%s' at %s takes %d argument%s, but is given %d"
        name (string_of_position position) expected
        (if expected = 1 then "" else "s") actual

  | Invalid_union_member { position } ->
      Printf.sprintf
        "The union at %s has a member that is neither a label nor a record: a union may contain only labels and records"
        (string_of_position position)

  | Type_variable_reintroduced { name; position } ->
      Printf.sprintf
        "'?%s' at %s: the variable %s is already introduced, so later occurrences are written '%s'"
        name (string_of_position position) name name

  | Some_outside_spec { position } ->
      Printf.sprintf "'some' at %s is available only in specs"
        (string_of_position position)

  | Invalid_law { message; position } ->
      Printf.sprintf "Invalid law at %s: %s" (string_of_position position) message

  | Unsupported_spec_execution { feature; position } ->
      Printf.sprintf "%s, at %s, is not supported by the spec runner yet"
        feature (string_of_position position)

  | Ungrounded_recipe { spec_title; ty; position; producers } ->
      Printf.sprintf "Spec '%s' at %s has no grounded recipe for %s%s"
        spec_title (string_of_position position) ty
        (match producers with
         | [] -> ": no potential producer"
         | producers -> "; ungrounded producers: " ^ and_list (List.map string_of_use producers))

  | Not_supported { feature; position } ->
      Printf.sprintf "%s, at %s, is not supported by the type checker yet"
        feature (string_of_position position)

  | Type_mismatch { actual; expected; detail; position } ->
      Printf.sprintf "The expression at %s has type %s, but %s is expected%s"
        (string_of_position position) actual expected
        (match detail with Some d -> ": " ^ d | None -> "")

  | Infinite_type { position } ->
      Printf.sprintf "The expression at %s would have a type that contains itself"
        (string_of_position position)

  | Not_a_function { actual; position } ->
      Printf.sprintf "The expression at %s has type %s, which is not a function, so it cannot be called"
        (string_of_position position) actual

  | Wrong_arity { expected; actual; position } ->
      Printf.sprintf "The function at %s takes %d argument%s, but is given %d"
        (string_of_position position) expected
        (if expected = 1 then "" else "s") actual

  | Unhandled_label { label; origin = At origin; handler; handler_kind = Case; _ } ->
      Printf.sprintf "The label '%s from %s can reach the case at %s, which does not handle it"
        label (string_of_position origin) (string_of_position handler)

  | Unhandled_label { label; origin = At origin; handler; handler_kind = Ensure; _ } ->
      Printf.sprintf "The label '%s from %s can reach the ensure at %s, which needs 'true or 'false"
        label (string_of_position origin) (string_of_position handler)

  | Unhandled_label { label; origin = At origin; handler; handler_kind = Signature name; _ } ->
      Printf.sprintf "The label '%s from %s can reach '%s' at %s, which does not accept it"
        label (string_of_position origin) name (string_of_position handler)

  (* A non-exhaustive case on a parameter of the field being checked. *)
  | Unhandled_label { label; origin = Passed _ as origin; handler; handler_kind = Case; _ } ->
      Printf.sprintf "The case at %s does not handle '%s, %s"
        (string_of_position handler) label (string_of_origin origin)

  | Unhandled_label { label; origin = Passed _ as origin; handler; handler_kind = Ensure; _ } ->
      Printf.sprintf "The label '%s, %s, can reach the ensure at %s, which needs 'true or 'false"
        label (string_of_origin origin) (string_of_position handler)

  | Unhandled_label { label; origin = Passed _ as origin; handler; handler_kind = Signature name; _ } ->
      Printf.sprintf "The label '%s, %s, can reach '%s' at %s, which does not accept it"
        label (string_of_origin origin) name (string_of_position handler)

  (* R6, R17, R21: the field returns a label that no spec observes. *)
  | Unhandled_label { label; origin; handler_kind = Result_of { field; where; observers }; handled; _ } ->
      Printf.sprintf "'%s' returns '%s (%s) at %s, but its specs only observe or handle %s there%s"
        field label (string_of_origin origin) where
        (if handled = [] then "no label" else string_of_labels handled)
        (string_of_observers observers)

  | Unobserved_field { field; extra; where; position; observers; observed } ->
      Printf.sprintf "'%s' returns the field '%s' at %s (%s), which no spec observes; its specs observe only %s there%s"
        field extra where (string_of_position position)
        (and_list (List.map (fun f -> "'" ^ f ^ "'") observed))
        (string_of_observers observers)

  | Empty_list_result { field; actual; where; position; observers } ->
      Printf.sprintf
        "'%s' returns %s at %s (%s), but its specs only observed an empty list there%s; add a spec that observes a non-empty one"
        field actual where (string_of_position position) (string_of_observers observers)

  | Unused_field { name; position } ->
      Printf.sprintf "No spec uses '%s', declared at %s" name (string_of_position position)

  | Extraction_conflict { name; position = _; conflict } -> string_of_conflict name conflict

  | Runtime_stack_overflow { position = Some position } ->
      Printf.sprintf "Evaluation at %s ran out of stack" (string_of_position position)

  | Runtime_stack_overflow { position = None } -> "Evaluation ran out of stack"

let string_of_warning = function
  | Vacuous_law { title; position } ->
      Printf.sprintf "Law '%s' at %s has no admitted subjects; this law checked nothing"
        title (string_of_position position)
  | Repeated_union_member { member; position } ->
      Printf.sprintf "The union at %s contains %s more than once"
        (string_of_position position) member
  | Unreachable_branch { label; position } ->
      Printf.sprintf "The case at %s has a branch for '%s, which never reaches it"
        (string_of_position position) label
