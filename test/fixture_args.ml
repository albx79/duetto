(* Dune passes fixture paths separately from Alcotest's own arguments. *)
let arguments () =
  let rec fixtures acc = function
    | [] -> (List.rev acc, [])
    | "--" :: rest -> (List.rev acc, rest)
    | path :: rest -> fixtures (path :: acc) rest
  in
  let paths, args =
    match Array.to_list Sys.argv |> List.tl with
    | "--fixtures" :: rest -> fixtures [] rest
    | args -> ([], args)
  in
  (List.sort compare paths, Array.of_list (Sys.argv.(0) :: args))

