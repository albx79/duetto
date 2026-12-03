module N = Duetto.Num

let check_equal name actual expected =
  Alcotest.test_case name `Quick (fun () -> Alcotest.(check string) "value" expected (actual ()))

let check name actual expected =
  check_equal name (fun () -> N.to_fraction_string (actual ())) expected

let check_opt name actual expected =
  Alcotest.test_case name `Quick (fun () ->
    Alcotest.(check (option string)) "value" expected (Option.map N.to_fraction_string (actual ())))

let () =
  let q = N.of_ints in
  let cases = [
  check "already normal" (fun () -> (q 1 2)) "1/2";
  check "common factor" (fun () -> (q 2 4)) "1/2";

  check "already normal zero" (fun () -> (q 0 1)) "0/1";
  check "normalise zero" (fun () -> (q 0 42)) "0/1";
  check "negative den zero" (fun () -> (q 0 (-1))) "0/1";

  check "negative num" (fun () -> (q (-2) 4)) "-1/2";
  check "negative den" (fun () -> (q 2 (-4))) "-1/2";
  check "negative both" (fun () -> (q (-2) (-4))) "1/2";

  check "already normal infty" (fun () -> (q 1 0)) "1/0";
  check "normalize infty" (fun () -> (q 42 0)) "1/0";
  check "negative infty" (fun () -> (q (-42) 0)) "1/0";

  check "bottom" (fun () -> (q 0 0)) "0/0";

  check "add 1/2 1/2" (fun () -> (N.add (q 1 2) (q 1 2))) "1/1";
  check "add negative" (fun () -> (N.add (q 1 2) (q (-1) 2))) "0/1";
  check "add infty" (fun () -> (N.add (q 1 2) (q 1 0))) "1/0";
  check "add bottom" (fun () -> (N.add (q 1 2) (q 0 0))) "0/0";
  check "add bottom lhs" (fun () -> (N.add (q 0 0) (q 1 2))) "0/0";

  check "neg 1/2" (fun () -> (N.neg (q 1 2))) "-1/2";
  check "neg -1/2" (fun () -> (N.neg (q (-1) 2))) "1/2";
  check "neg zero" (fun () -> (N.neg (q 0 (-42)))) "0/1";
  check "neg infty" (fun () -> (N.neg (q (-42) 0))) "1/0";

  check "sub 1/2 1/6" (fun () -> (N.sub (q 1 2) (q 1 6))) "1/3";
  check "sub infty" (fun () -> (N.sub (q 1 2) (q 1 0))) "1/0";
  check "sub infty infty" (fun () -> (N.sub (q 1 0) (q 1 0))) "0/0";
  check "sub bottom" (fun () -> (N.sub (q 1 2) (q 0 0))) "0/0";
  check "sub bottom lhs" (fun () -> (N.sub (q 0 0) (q 1 2))) "0/0";

  check "mul 1/2 1/2" (fun () -> (N.mul (q 1 2) (q 1 2))) "1/4";
  check "mul negative" (fun () -> (N.mul (q 1 2) (q (-1) 2))) "-1/4";
  check "mul infty" (fun () -> (N.mul (q 1 2) (q 1 0))) "1/0";
  check "mul zero infty" (fun () -> (N.mul (q 0 1) (q 1 0))) "0/0";
  check "mul bottom" (fun () -> (N.mul (q 1 2) (q 0 0))) "0/0";
  check "mul bottom lhs" (fun () -> (N.mul (q 0 0) (q 1 2))) "0/0";

  check "inv 1/2" (fun () -> (N.inv (q 1 2))) "2/1";
  check "inv zero" (fun () -> (N.inv (q 0 1))) "1/0";
  check "inv infty" (fun () -> (N.inv (q 1 0))) "0/1";
  check "inv bottom" (fun () -> (N.inv (q 0 0))) "0/0";

  check "div 1/2 1/2" (fun () -> (N.div (q 1 2) (q 1 2))) "1/1";
  check "div negative den" (fun () -> (N.div (q 1 2) (q (-1) 3))) "-3/2";
  check "div by zero is infty" (fun () -> (N.div (q 1 1) (q 0 1))) "1/0";
  check "div by infty is zero" (fun () -> (N.div (q 7 1) (q 1 0))) "0/1";
  check "div zero by zero is bottom" (fun () -> (N.div (q 0 1) (q 0 1))) "0/0";

  check "preserve precision" (fun () -> (N.mul (q 1 3) (q 3 1))) "1/1";

  check "floor -7/2" (fun () -> (N.floor (q (-7) 2))) "-4/1";
  check "floor infty" (fun () -> (N.floor (q 1 0))) "1/0";
  check "floor bottom" (fun () -> (N.floor (q 0 0))) "0/0";

  check "7.5 % 2" (fun () -> (N.rem (q 15 2) (q 2 1))) "3/2";
  check "-7 % 2" (fun () -> (N.rem (q (-7) 1) (q 2 1))) "1/1";
  check "7 % -2" (fun () -> (N.rem (q 7 1) (q (-2) 1))) "-1/1";
  check "7 % 0" (fun () -> (N.rem (q 7 1) (q 0 1))) "0/0";
  check "0 % 0" (fun () -> (N.rem (q 0 1) (q 0 1))) "0/0";
  check "infty % 2" (fun () -> (N.rem (q 1 0) (q 2 1))) "0/0";
  check "7 % infty" (fun () -> (N.rem (q 7 1) (q 1 0))) "0/0";

  check_opt "parse integer" (fun () -> (N.of_string_opt "42")) (Some "42/1");
  check_opt "parse decimal" (fun () -> (N.of_string_opt "7.5")) (Some "15/2");
  check_opt "parse integer with exponent" (fun () -> (N.of_string_opt "7e1")) (Some "70/1");
  check_opt "uppercase exponent" (fun () -> (N.of_string_opt "2E+4")) (Some "20000/1");
  check_opt "parse integer with negative exponent" (fun () -> (N.of_string_opt "7e-2")) (Some "7/100");
  check_opt "parse decimal with exponent" (fun () -> (N.of_string_opt "7.03e1")) (Some "703/10");
  check_opt "parse decimal with negative exponent" (fun () -> (N.of_string_opt "7.03e-3")) (Some "703/100000");
  check_opt "parse large number" (fun () -> (N.of_string_opt "99999999999999999999")) (Some "99999999999999999999/1");
  check_opt "parse long pi" (fun () -> (N.of_string_opt "3.14159265358979323846")) (Some "157079632679489661923/50000000000000000000");
  check_opt "parse empty str" (fun () -> (N.of_string_opt "")) None;
  check_opt "fail parse trailing dot" (fun () -> (N.of_string_opt "1.")) None;
  check_opt "fail parse no digits" (fun () -> (N.of_string_opt "abc")) None;
  check_opt "fail parse empty exp" (fun () -> (N.of_string_opt "1e")) None;
  check_opt "fail parse underscore in literal" (fun () -> (N.of_string_opt "1_000")) None;
  check_opt "fail parse hex numbers" (fun () -> (N.of_string_opt "0x10")) None;
  check_opt "fail parse missing integer part" (fun () -> (N.of_string_opt ".5")) None;
  check_opt "fail parse negative numbers" (fun () -> (N.of_string_opt "-5")) None;
  check_opt "fail parse exp with _" (fun () -> (N.of_string_opt "5e1_2")) None;

  check_equal "print infty" (fun () -> (N.to_string (q 1 0))) "∞";
  check_equal "print bottom" (fun () -> (N.to_string (q 0 0))) "⊥";
  check_equal "print period" (fun () -> (N.to_string (q 1 3))) "0.3̅";
  check_equal "print negative periodic number" (fun () -> (N.to_string (q (-1) 3))) "-0.3̅";
    
  ] in
  Alcotest.run "num" [ ("num", cases) ]
