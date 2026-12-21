(* duetto-test [--seed <signed-64-bit-decimal>] [--max-depth <nonnegative-integer>] [file.duetto] *)

let usage = "usage: duetto-test [--seed <signed-64-bit-decimal>] [--max-depth <nonnegative-integer>] [file.duetto]"

type options = { seed : int64; max_depth : int; path : string option }

let seed_of_string text =
  let length = String.length text in
  let start = if length > 0 && (text.[0] = '+' || text.[0] = '-') then 1 else 0 in
  let rec digits i =
    i = length || (text.[i] >= '0' && text.[i] <= '9' && digits (i + 1))
  in
  if start < length && digits start then Int64.of_string_opt text else None

let depth_of_string text =
  if text = "" || not (String.for_all (fun c -> c >= '0' && c <= '9') text) then None
  else int_of_string_opt text

let arguments args =
  let rec parse seed max_depth path = function
    | [] -> Ok { seed = Option.value ~default:Duetto.Run.default_seed seed;
                 max_depth = Option.value ~default:Duetto.Run.default_max_depth max_depth; path }
    | "--seed" :: value :: rest ->
        if Option.is_some seed then Error "--seed may only be given once"
        else (match seed_of_string value with
          | Some seed -> parse (Some seed) max_depth path rest
          | None -> Error (Printf.sprintf "invalid seed %S: expected a signed 64-bit decimal" value))
    | [ "--seed" ] -> Error "--seed requires a signed 64-bit decimal"
    | "--max-depth" :: value :: rest ->
        if Option.is_some max_depth then Error "--max-depth may only be given once"
        else (match depth_of_string value with
          | Some max_depth -> parse seed (Some max_depth) path rest
          | None -> Error (Printf.sprintf "invalid depth %S: expected a nonnegative decimal integer" value))
    | [ "--max-depth" ] -> Error "--max-depth requires a nonnegative decimal integer"
    | "--" :: rest ->
        (match path, rest with
         | _, [] -> parse seed max_depth path []
         | None, [ path ] -> parse seed max_depth (Some path) []
         | _ -> Error "expected at most one input file")
    | arg :: _ when String.starts_with ~prefix:"-" arg ->
        Error (Printf.sprintf "unknown option %S" arg)
    | arg :: rest ->
        (match path with
         | None -> parse seed max_depth (Some arg) rest
         | Some _ -> Error "expected at most one input file")
  in
  parse None None None args

let print_warnings warnings =
  List.iter
    (fun warning -> prerr_endline ("Warning: " ^ Duetto.Diagnostic.string_of_warning warning))
    warnings

let run options =
  let execute channel filename =
    let lexbuf = Lexing.from_channel channel in
    Lexing.set_filename lexbuf filename;
    let result = Duetto.Run.source ~seed:options.seed ~max_depth:options.max_depth ~on_warnings:print_warnings lexbuf in
    print_string (Duetto.Run.Report.to_string result.run);
    match result.run.outcome with
    | Duetto.Run.Pass -> 0
    | Duetto.Run.Fail -> 1
    | Duetto.Run.Inconclusive -> 3
  in
  try
    match options.path with
    | None -> execute stdin "<stdin>"
    | Some path ->
        let channel = open_in_bin path in
        Fun.protect ~finally:(fun () -> close_in_noerr channel)
          (fun () -> execute channel path)
  with
  | Duetto.Diagnostic.Error error ->
      prerr_endline ("Error: " ^ Duetto.Diagnostic.string_of_error error);
      1
  | Sys_error message ->
      prerr_endline ("Error: " ^ message);
      1

let () =
  match arguments (Array.to_list Sys.argv |> List.tl) with
  | Ok options -> exit (run options)
  | Error message ->
      prerr_endline ("Error: " ^ message);
      prerr_endline usage;
      exit 2
