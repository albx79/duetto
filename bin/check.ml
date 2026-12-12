(* duetto-check: checks initialization order and types in a Duetto file,
   and prints each field's signature and any warnings, or the first error.

     dune exec duetto-check < file.duetto
     dune exec duetto-check -- file.duetto

   With a path, positions in messages name the file. *)

let () =
  let channel, filename =
    match Sys.argv with
    | [| _ |] -> (stdin, "<stdin>")
    | [| _; path |] -> (open_in_bin path, path)
    | _ ->
        prerr_endline "usage: duetto-check [file.duetto]";
        exit 2
  in
  let lexbuf = Lexing.from_channel channel in
  Lexing.set_filename lexbuf filename;
  match Duetto.Check.source lexbuf with
  | result ->
      List.iter (fun s -> print_endline (Duetto.Check.signature_to_string s)) result.signatures;
      List.iter
        (fun w -> prerr_endline ("Warning: " ^ Duetto.Diagnostic.string_of_warning w))
        result.warnings
  | exception Duetto.Diagnostic.Error e ->
      prerr_endline ("Error: " ^ Duetto.Diagnostic.string_of_error e);
      exit 1
