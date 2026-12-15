(* Initialization order (design draft, section 3.5), followed by the type
   checker's pipeline (formal core, section 7.4), on a lowered file:

   1. check initialization order, including nested scopes and specs;
   2. elaborate every spec into usage types (section 5);
   3. every field must have a usage, and
   4. extract a signature for every field (section 6);
   5. re-type every spec against the signatures (section 7.4);
   6. infer the locals and check every field against its signature
      (sections 4.2 and 7.2).

   Running the specs is not part of it. The first error is raised as
   [Diagnostic.Error], in stage order. *)

type result = {
  (* Every field of the file, in declaration order, with its signature. *)
  signatures : (Core.var * Scheme.t) list;
  specs : Spec.checked list;
  (* The specs' warnings, from re-typing, then production code's. *)
  warnings : Diagnostic.warning list;
}

let file (core : Core.file) =
  Init_order.file core;
  let usages, _ = Spec.file core in
  let candidates = Extract.file core usages in
  let signatures = Hashtbl.create 8 and provenance = Hashtbl.create 8 in
  List.iter
    (fun (c : Extract.candidate) ->
      Hashtbl.replace signatures c.usage.field.id c.scheme;
      Hashtbl.replace provenance c.usage.field.id (Extract.provenance c))
    candidates;
  (* The first elaboration's warnings are left out: re-typing finds them
     again, with the signatures in place. *)
  let specs, spec_warnings = Spec.check_file ~signatures core in
  let _, warnings =
    Infer.check ~signatures
      ~provenance:(fun id -> Option.value ~default:Infer.no_provenance (Hashtbl.find_opt provenance id))
      core
  in
  {
    signatures = List.map (fun (c : Extract.candidate) -> (c.usage.field, c.scheme)) candidates;
    specs;
    warnings = spec_warnings @ warnings;
  }

(* Parses, lowers and checks a source, with lowering's warnings first. *)
let source lexbuf =
  let core, lowering_warnings = Lower.file (Parse.parse lexbuf) in
  let result = file core in
  { result with warnings = lowering_warnings @ result.warnings }

(* "name : type", as signatures are printed (spec, section 12.5). *)
let signature_to_string ((field : Core.var), scheme) = field.name ^ " : " ^ Scheme.to_string scheme
