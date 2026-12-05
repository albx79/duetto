type position = Position.t

(* What restricts a label set, for messages: a case, an ensure, or the
   signature of a field or built-in, by name. *)
type handler_kind =
  | Case
  | Ensure
  | Signature of string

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
  | Not_supported of {
      feature: string;
      position: position;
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
      origin: position;
      handler: position;
      handler_kind: handler_kind;
    }

  (* Signature extraction (lib/extract.ml). Dedicated explanations follow
     in step 6c; these retain the field and the conflicting observations. *)
  | Unused_field of { name: string; position: position }
  | Extraction_conflict of {
      name: string;
      position: position;
      path: string;
      observations: (string * position) list;
    }

exception Error of error

type warning =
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

  | Unhandled_label { label; origin; handler; handler_kind = Case } ->
      Printf.sprintf "The label '%s from %s can reach the case at %s, which does not handle it"
        label (string_of_position origin) (string_of_position handler)

  | Unhandled_label { label; origin; handler; handler_kind = Ensure } ->
      Printf.sprintf "The label '%s from %s can reach the ensure at %s, which needs 'true or 'false"
        label (string_of_position origin) (string_of_position handler)

  | Unhandled_label { label; origin; handler; handler_kind = Signature name } ->
      Printf.sprintf "The label '%s from %s can reach '%s' at %s, which does not accept it"
        label (string_of_position origin) name (string_of_position handler)

  | Unused_field { name; position } ->
      Printf.sprintf "No spec uses '%s', declared at %s" name (string_of_position position)

  | Extraction_conflict { name; position; path; observations } ->
      let observations = List.map (fun (title, at) ->
          Printf.sprintf "spec '%s' at %s" title (string_of_position at)) observations in
      Printf.sprintf "No usage of '%s', declared at %s, supplies a signature compatible with every usage: %s (%s)"
        name (string_of_position position) path (String.concat "; " observations)

let string_of_warning = function
  | Repeated_union_member { member; position } ->
      Printf.sprintf "The union at %s contains %s more than once"
        (string_of_position position) member
  | Unreachable_branch { label; position } ->
      Printf.sprintf "The case at %s has a branch for '%s, which never reaches it"
        (string_of_position position) label
