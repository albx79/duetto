<p align="center"><img src="duetto.png" alt="Duetto" width="480"></p>

# Duetto

Duetto is an experimental programming language in which **specifications
define interfaces**. A program has two voices: **specs**, which are
executable examples and laws, and **production code**. You do not write
types for your public functions: the compiler extracts each signature from
how the specs use the function, and then checks the implementation against
it. Specs are at the same time the program's tests, and a catalogue of
example values for other specs to reuse.

Duetto is a whole-program language with exact structural records, labels,
struct unions and no type-directed dispatch. The design is in two documents:

- [`SPEC.md`](doc/SPEC.md), the design draft, which covers the whole language;
- [`FormalCore.md`](doc/FormalCore.md), the formal rules for
  the core fragment: typing, signature extraction and checking. Where the two
  overlap, the formal core is authoritative.

## A taste of Duetto

```duetto
# A function, and the spec its type comes from.
greet: person -> "Hello, " ++ person.name,

spec greets people by name {
    ensure greet({ name: "Ada" }) == "Hello, Ada",
    p = some({ name: String, .. }),
    ensure greet(p) == "Hello, " ++ p.name,
},
```

`greet` has no type annotation. The spec calls it with a record, and with
`some(...)`, an arbitrary record that has at least a `name`, so the compiler
extracts the signature `greet : ({ name: String, .. }) -> String`: it takes
any record with a string `name` and returns a string. The spec's `ensure`s
are then run as tests, with `some` generating the values.

For a longer example, with specs and implementations side by side, see
[`examples/invoice.duetto`](examples/invoice.duetto).

## Status

The parser is complete for the syntax in the design draft. The checker
validates initialization order, then implements the
formal core's typing rules: it extracts every field's signature from the
specs, re-checks the specs against the signatures, and checks the
implementations, with `duetto-check` as its command. The library's core
evaluator runs checked programs, including structural equality and function
identity. The library runner executes specs over deterministic inputs,
including opaque values and shared open rows, and returns structured results
with replay seeds and failing inputs. `Run.Report` formats these results,
including exact concrete values and stable diagnostic names for opaque
tokens. `Run.source` checks and runs source files through this pipeline,
and `duetto-test` exposes it as a command. Extensions beyond the formal core
remain; see
[`NEXT_STEPS.md`](NEXT_STEPS.md) and the roadmap below.

## Building and testing

Duetto is written in OCaml, built with dune and Menhir.

### Quick setup with devbox

[devbox](https://www.jetify.com/devbox) provides opam, a C toolchain and the
other tools in an isolated shell, as listed in `devbox.json`:

```sh
devbox shell                      # enter the environment
opam init --bare -n               # once, if opam has never been initialised
opam switch create . --deps-only --with-test -y   # a local switch in _opam/
eval $(opam env)
```

The local switch installs the OCaml compiler and the dependencies declared in
`duetto.opam`, and is ignored by git.

### Without devbox

Install [opam](https://opam.ocaml.org/doc/Install.html), then run the same
`opam switch create` and `eval $(opam env)` commands as above.

### Build, test and run

```sh
dune build                        # build the library and the executables
dune test                         # run all the tests
dune exec duetto-check -- file.duetto   # type-check a file
dune exec duetto-test -- file.duetto    # check and run every spec
dune exec duetto-test -- --seed -42 file.duetto   # replay with an explicit seed
```

`duetto-check` checks initialization order before elaborating specs or
checking types. It prints the signature of each field, as `name : type`,
and any warnings, or the first error, with exit code 1. It also reads
standard input, as in `dune exec duetto-check < file.duetto`. Try it on
[`examples/invoice.duetto`](examples/invoice.duetto).

`duetto-test [--seed <signed-64-bit-decimal>] [--max-depth <nonnegative-integer>]
[file.duetto]` checks the source, initializes the file once, and runs all
compatible spec instantiations in deterministic catalogue rounds, with laws
first. It also reads stdin. Each instantiation holds its recipe draws fixed;
it runs 100 cases when it synthesizes any inputs and one case otherwise.
The first failed ensure, generation error or runtime error stops that batch.
Independent instantiations still run and successful batches can add recipes.

The seed defaults to `0`. The maximum recipe depth defaults to `3`:
constructions without recipe inputs have depth zero; other constructions
have one plus their deepest input's depth. `--max-depth 0` admits only base
constructions. A higher limit can enable more consumers and law obligations.
All admitted subjects and compatible law combinations are checked, including
outstanding laws in a final pass that admits nothing.

Reports include positions, case counts and generated failure inputs.
Recipe reports also identify concrete type/row assignments, recipe IDs,
producer bindings and cases, construction inputs and dependencies. Failed
laws appear first, and recipes group links to the specs that used them.
Repeated construction origins from the same binding and instantiation are
summarized with their first case's inputs; the structured result retains
every origin. Replay with **the same source, seed and depth limit** to
reconstruct the catalogue and generated cases. Recipe IDs belong to that
run's catalogue, not to other sources or limits. Concrete inputs print as
Duetto expressions; opaque tokens use notation such as `<?A:1>`.

Spec reports go to stdout; warnings and source/file errors go to stderr.

| Exit | Meaning |
| --- | --- |
| `0` | Pass, including empty files and vacuous laws (which warn) |
| `1` | A spec failed, or a source, grounding, file or execution error occurred |
| `2` | Invalid command arguments |
| `3` | Inconclusive: a consumer did not run or a non-vacuous law has unchecked obligations |

A failure takes precedence over incomplete coverage, but reports retain the
gaps. A law is vacuous only when **all** its marked subject sets are empty.
A passing consumer can still be marked as assuming an unchecked recipe.
Recipes are not revoked by a failed law. Missing producers and ungrounded
cycles in ordinary specs are preparation errors; failed producers,
ineligible fixtures and the depth limit can leave consumers without an
admitted recipe during execution.

Seeds must fit a signed 64-bit integer and use decimal digits with an
optional sign. Depths use decimal digits only and must fit a nonnegative
OCaml integer. Each flag may appear once, before or after the file; `--`
ends option parsing. Hexadecimal and underscores are rejected.

Try the passing [invoice example](examples/invoice.duetto), then the
intentionally failing [Ordering example](examples/ordering.duetto):

```sh
dune exec duetto-test -- examples/invoice.duetto
dune exec duetto-test -- --seed 0 --max-depth 3 examples/ordering.duetto
```

Both orderings pass their construction examples. One violates reflexivity
at `'high`, failing a law and a consumer with the same recipe. Change the
branch marked `BUG` from `'gt` to `'eq` to make the entire run pass.

Library callers use `Run.source ?seed ?max_depth ?on_warnings lexbuf`, or
`Run.file ?seed ?max_depth core checked.specs` with metadata from
`Check.file core`. Both return complete outcomes: `Run.Pass`, `Run.Fail` or
`Run.Inconclusive`. Per-instantiation results live under each spec's
`executions`; admission history, seed, depth, catalogue and deferred
constructions live under `admission`. `Run.Report.to_string` formats that
result without I/O. The source warning callback receives checking warnings
before initialization and runtime warnings afterward, when present.

The OCaml tests use Alcotest, which is installed as a test-only dependency.
Individual suites accept Alcotest commands such as `list` and `test`. For
fixture suites, pass paths before `--`, for example:

```sh
dune exec test/test_parser.exe -- --fixtures test/duetto/accepted-specs.duetto -- list
```

The suites are in `test/`:

- `test_lexer.ml` and `test_parser.ml` check tokens, syntax trees and error
  messages, and every file under `test/duetto/` must parse.
  `test/duetto/accepted-specs.duetto` holds the accepted cases of the formal
  core.
- `test_num.ml` checks the arithmetic of `Num`.
- `test_scheme.ml` checks how signatures are printed.
- `test_lower.ml` checks lowering to the formal core, and every file under
  `examples/` must lower without errors or warnings.
- `test_ty.ml` checks inference types and how they are printed.
- `test_unify.ml` checks unification: types, records and rows, label sets,
  and rigid variables.
- `test_infer.ml` checks type inference for expressions and structs.
- `test_init_order.ml` checks initialization order in files, nested structs
  and specs, including lambda execution boundaries and dependency chains.
- `test_run.ml` checks fixed SplitMix64 vectors, seed replay, spec
  preparation and generated inputs, including shared opaque pools, open
  rows and uninhabited types. It also checks case execution, helper scopes,
  failure stopping, runtime diagnostics and every invoice spec at several
  fixed seeds through `Run.source`. Report tests check exact output,
  concrete-expression round trips, complete hidden fields and stable opaque
  names. Source tests check warning order and diagnostic precedence.
- `test_run_cli.ml` runs `duetto-test` as a subprocess, checking reports,
  stdout/stderr separation, all four exit codes, seed and depth arguments,
  replay, diagnostics, warnings, invoice and the Ordering acceptance example.
- `test_report.ml` checks provenance and consumer links, coverage gaps,
  shared type/row arguments, fixture exclusions, depth limits and replay.
  It also checks that fixing the Ordering example makes it pass.
- `test_catalogue.ml`, `test_rounds.ml` and `test_recipe.ml` check complete
  law obligations, snapshot scheduling, grounding, admission and matching.
- `test_usage.ml` checks usage types: freezing, defaulting empty lists to
  `Never`, and printing in the formal core's notation.
- `test_spec.ml` checks spec elaboration against the usage column of the
  formal core's section 8.1, and every file under `examples/` must elaborate
  without errors or warnings.
- `test_match.ml` checks usage/signature compatibility, substitutions,
  label inclusion, `Never` and row constraints.
- `test_extract.ml` checks candidate signatures, label and record joins,
  completeness, signature selection, extraction errors and provenance.
- `test_check.ml` runs the whole pipeline through `Check.source`: every
  case of the formal core's section 8, accepted or rejected at its stage,
  initialization errors and their precedence, warning order, and every
  file under `examples/`, which must check without warnings and
  whose `#   name : type` comments must state the signatures the checker
  prints.

`dune test` prints each suite compactly, as a row of dots, one per test case
(`ALCOTEST_COMPACT`, set in `test/dune`). To see every test case by name,
run a suite directly, as above.

### Editor support

`tree-sitter-duetto/` is a [tree-sitter](https://tree-sitter.github.io/)
grammar for syntax highlighting. With the tree-sitter CLI
(`npm install -g tree-sitter-cli`):

```sh
cd tree-sitter-duetto
tree-sitter generate              # after editing grammar.js
tree-sitter test                  # run its test corpus
```

`editors/zed/` is a [Zed](https://zed.dev) extension that uses it. In Zed,
run "zed: install dev extension" and choose `editors/zed`. On Windows, install
it from a Windows folder rather than from inside WSL.

## Roadmap

The type checker follows the formal core, in five steps, all now done. The
formal core's test cases, accepted (A) and rejected (R), are test cases in
`test/`, and pass.

1. **Name resolution.** Link every name to its definition, report undefined
   and duplicate names, and expand type aliases.
2. **Typing the core.** Type records, labels, lambdas, `case` on labels, `==`
   and arithmetic, with flexible and rigid type variables and `lacks`
   constraints (formal core, sections 3 to 4).
3. **Usages from specs.** Type each spec and record how it uses each field
   (formal core, section 5).
4. **Extraction.** Turn usages into signatures: one spec supplies each
   signature, with label sets and record fields joined within that spec, and
   every other spec checked for inclusion (formal core, section 6).
5. **Checking.** Check each implementation against its extracted signature,
   and re-check the specs (formal core, section 7).

The initialization-order check is also complete and runs before typing,
and the core evaluator preserves structural equality and function identity.
Specs now execute over deterministic generated inputs through `Run.source`
and `duetto-test`, with structured results and replayable reports. The checker
also retains final spec binding types, recipe requests, anchored variables
and resolved law subjects (step 11a). It validates law marks and `every`.
`Recipe` provides production eligibility,
typed deduplication, construction provenance, compatible instantiations and
depth-limited admission of complete passing batches (steps 11b–11d).
Conservative grounding identifies missing producers and ungrounded cycles;
`Run.Rounds` executes deterministic snapshot rounds, retains completed work
and reconsiders deferred admissions when depths improve. `Run.file` and
`Run.source` provide complete law coverage and pass/fail/inconclusive outcomes.
Laws are vacuous, with a warning, only when all subject sets are empty;
partial coverage is inconclusive. Provenance reports, the CLI and the
Ordering acceptance example complete step 11.
Later work includes shrinking, preconditions/discards and broader numeric
domains. Language extensions include struct unions
(formal core, section 9.3), whose cases U1 to U5 are already written down.
