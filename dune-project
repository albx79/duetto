(lang dune 3.23)

(using menhir 3.0)

(name duetto)

(generate_opam_files true)

(source
 (github albx79/duetto))

(authors "Albx <albx79>")

(maintainers "Albx <albx79>")

(license Apache-2.0)

(documentation https://github.com/albx79/duetto/blob/master/doc/SPEC.md)

(package
 (name duetto)
 (synopsis "spec and production in two voices")
 (description "An experimental programming language where specs define interfaces and check their conformance.")
 (depends
  (alcotest :with-test)
  (ocaml
   (>= 4.14))
  ; menhir's own package requires menhirLib {= version}, and the generated
  ; parser checks it (MenhirLib.StaticVersion), so the two always match.
  (menhir
   (and
    :build
    (>= 20260209)))
  (menhirLib
   (>= 20260209))
  (ppx_deriving
   (>= 6.2))
  (zarith
   (>= 1.14))
 )
 (tags
  (functional "programming language" spec duetto)))

; See the complete stanza docs at https://dune.readthedocs.io/en/stable/reference/dune-project/index.html
