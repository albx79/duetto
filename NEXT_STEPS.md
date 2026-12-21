# Next steps: the type checker, then execution

After parsing and lowering, `Check.file` checks initialization order
(design draft, section 3.5), then follows the typing pipeline of
[`doc/FormalCore.md`](doc/FormalCore.md), section 7.4:

1. Check initialization order, including nested scopes and specs (step 8).
2. Elaborate every spec into usage types (step 5).
3. Every field must have at least one usage (step 6).
4. Extract a signature for every field (step 6).
5. Re-type every spec against the signatures (step 7).
6. Infer locals and check fields against their signatures (step 7).

Step 9 evaluates the checked file. Step 10 runs every spec on generated
values.

## Status

| Step | Content | State |
| --- | --- | --- |
| 1 | Signature types and their printer (`lib/scheme.ml`) | done |
| 2 | Lowering to the core form (`lib/lower.ml`, `lib/core.ml`, `lib/builtins.ml`) | done |
| 3 | Inference: types, unification, rows, expressions, structs (`lib/ty.ml`, `lib/unify.ml`, `lib/infer.ml`) | done |
| 4 | Label sets: bounds, polarity, `==`, `case` | done |
| 5a | Rigid variables and rigid rows | done |
| 5b | Usage types: freezing, empty-list defaulting, the section 8 notation (`lib/usage.ml`) | done |
| 5c | Spec elaboration (`lib/spec.ml`) | done |
| 6a | Candidate signatures: paths, joins and completeness (`lib/extract.ml`) | done |
| 6b | Extraction: matching, choice and generic diagnostics (`lib/extract.ml`) | done |
| 6c | Dedicated extraction diagnostics (`lib/extract.ml`, `lib/diagnostic.ml`) | done |
| 7a | `[Check]`: skolemizing copy, checking each field (`lib/path.ml`, `lib/infer.ml`) | done |
| 7b | Checking messages: paths in unification failures, result handlers, label sources | done |
| 7c | Re-typing specs against signatures (`lib/spec.ml`) | done |
| 7d | The pipeline (`Check.file`), the `duetto-check` executable, end-to-end tests | done |
| 8 | The initialization-order check (`lib/init_order.ml`) | done |
| 9 | Shared dependency analysis and the evaluator, with function identity (`lib/dependency.ml`, `lib/eval.ml`) | done |
| 10 | Running specs: generators, reports, the `duetto-test` executable (`lib/run.ml`) | done |
| 11 | Recipe catalogue, law specs, provenance reports and CLI | done |

Each sub-step is implemented, tested and reviewed before the next one starts.

---

## Step 5c: spec elaboration (formal core, section 5) — done

**Goal:** for each spec, type its body and produce one frozen usage type
per occurrence of a field.

### Design

- **Field uses** (`[FieldUse]`, section 5.1). The environment of `Infer`
  gets a *field mode*: in a spec, a `Field` node gets a fresh variable and
  is recorded as a usage (field, position, variable); with signatures (step
  7), it instantiates the field's signature as today. Each occurrence is
  its own usage, including a field used as a value.
- **`some(T)`** (`[Some]`, section 5.2). Lowering already gives `T` as a
  `Scheme` type, with its `?A` and row variables numbered per spec.
  Elaboration copies it with:
  - each `?A` mapped to one rigid variable for the whole spec, named as
    written, with the scope "this spec";
  - each row variable, named or anonymous, mapped to a rigid row. Its lacks
    set is the union of the fields next to it in **every** `some` of the
    spec, computed in a pass over the spec before typing anything;
  - label sets freshened as sources (lower bounds, from the position of
    the `some`), as `instantiate` does with positive polarity.

  This reuses `Infer.instantiate`, with two optional hooks that say what a
  generalization variable and a row variable become.
- **Locals** (`[Let]`). Spec locals are never generalized (decision 3 of
  the step 5 plan): every local is bound up front, to its `some` type or a
  fresh variable, and the entries are typed in source order.
- **`ensure`** (`[Ensure]`). The expression's type must be a label set
  within `'true | 'false`. The upper bound needs its own handler, so that
  an unhandled label reads "...can reach the ensure at 4:3, which needs
  'true or 'false". `Ty.handler` becomes a kind: a case, an ensure, or a
  named signature.
- **Solving** (section 5.3). After the body is typed, each recorded usage
  is frozen with `Usage.freeze`. Rigid variables are already protected by
  unification, so a spec that binds one (R4, R15) has failed by then.
- **Output.** `Spec.elaborate : Core.spec -> usages * warnings`, where a
  usage is the field, the spec, the position and the frozen type.
  Unreachable-branch warnings are collected in specs as in files.

### Also in 5c (decision 5 of the step 5 plan)

- **Function-carrying `some` is outside the core** (section 1). Lowering
  rejects a `some(T)` whose `T` contains a function type, and the lowering
  test that accepts `some(() -> Num)` becomes a "not supported" test.
- **Fix the formal core's section 8 table.** A13, A14 and A15 write the
  rows from projections as rigid (`ρ̂`), but section 5.3, item 4, makes them
  flexible (`ρ`), and section 6.2 joins only rows that are not rigid. A1
  writes `({ | ∅ }) -> Num` where A9 writes `() -> ...`; normalize to `()`.

### Tests (`test/test_spec.ml`)

- The usage column of every row A1 to A15 in section 8.1, pasted from the
  corrected table. Fields get placeholder implementations, since
  elaboration does not look at them.
- R4 and R15, rejected during elaboration with exact messages.
- `ensure 1` and `ensure 'maybe`, with exact messages.
- The lacks pre-pass: `some({ ..?R })` followed by `some({ id: Num, ..R })`
  gives `R` the lacks set `{id}`.
- Two calls of one field in one spec give two usages.

---

## Step 6: extraction (formal core, section 6)

**Goal:** for each field, from its usages in every spec, either a signature
(`Scheme.t`) or a conflict with a useful message.

### What the formal core asks for

The signature is chosen by section 6.4; anti-unification (6.1) only helps
diagnostics.

1. **Candidates.** Every usage `U*` is a candidate. Its **candidate
   signature** `σ(U*)` is `U*` with:
   - rigid variables generalized (`gen`), rigid rows keeping their lacks
     sets;
   - every label position replaced by the set joined over the usages of
     `U*`'s spec (6.3);
   - every positive record position without a rigid row replaced by the
     row joined over the usages of `U*`'s spec (6.2), and closed.
2. **Fully constrained.** `U*` qualifies only if `σ(U*)` has no flexible
   variables, no flexible rows outside joined positions, and no empty label
   set.
3. **Compatibility.** Every usage `U`, in every spec, must match:
   `U ⊑ σ(U*)` (6.4). This is one-sided matching with one consistent
   substitution, with special rules at label positions (inclusion), at
   positive `Never`, and at joined records (inclusion of fields).
4. **Choice.** The first qualifying candidate wins: section 6.4 shows that
   all qualifying candidates give the same signature up to renaming.

### Design

- **Positions are paths.** A position is the path from the root of the
  type: parameter *i*, result, list element, record field *f*. The usages
  of one spec are walked **together**: at each path, the tuple of their
  subterms there, which may be shorter where a usage has a flexible
  variable (a wildcard). This joint walk computes the joins, and its
  polarity, which flips at parameters, decides the label rule:
  - negative: `S = ⋃ L⁻`;
  - positive: `S = ⋃ L⁻ ∪ ⋃ L⁺`, and each `L⁺` present must contain `S`
    (otherwise a case handles too few labels, as in R7).
- **A joined row can bring fields from other usages.** In A15, `U*` has
  only `div`, and `mod` comes from the other usage. So `σ(U*)` is built by
  the joint walk itself, not by editing `U*`: at a joined record, each
  field's type is built from the tuple of usages that have the field, and
  those must agree (R25).
- **Matching** (`U ⊑ σ`) uses a private constraint graph for each
  usage/candidate pair. Signature variables and usage flexible variables
  have separate namespaces, with shared bindings within one comparison.
  Repeated occurrences resolve through those bindings, with occurs checks
  and row lacks constraints. Frozen usages and candidate schemes are only
  read; no matching state survives into another comparison.
- **Signatures** are `Scheme.t`, printed with `Scheme.to_string`.
- **Where `Never` came from.** A signature `Never` that came from
  empty-list defaulting needs a dedicated message in step 7 (R20). The
  extracted signature records the paths where that happened.

### Sub-steps

| Sub-step | Content | Tested by |
| --- | --- | --- |
| 6a (done) | Paths, the joint walk, `σ(U*)` with label and row joins, the fully-constrained test | one-spec cases: A1-A4, A6, A9, A11-A13, A15; R13, R16 and R25 have no constructible candidate |
| 6b (done) | Matching (`U ⊑ σ`) and the choice of `U*`; "no spec uses f" (R8) | A5, A7, A8, A14; R1-R3, R7, R8, R10, R11, R23, R24, R26-R28 rejected with a generic conflict message |
| 6c (done) | Dedicated messages | the exact reasons of section 8.2 for every extraction-stage R case |

### Step 6a: implemented

`Extract.candidate ~usages chosen` builds one fully constrained candidate,
or returns a structured rejection with a path, reason and contributing
usages. The input may contain the whole file: joins are restricted to the
chosen usage's field and spec. `Extract.candidates` builds each candidate
in source order; it does **not** choose a signature. Even within one spec,
matching is still needed: A3 produces both an exact and a generic-row
candidate, and only 6b can select the generic one.

- `Extract.Path` identifies parameters (zero-based), results, list
  elements and record fields. The joint walk carries polarity separately.
- The chosen usage supplies ordinary structure and rigid-variable
  relationships. Its flexible type variables cannot be filled from peers.
  Positive record joins can introduce fields absent from that usage;
  those fields are built recursively from their contributing usages.
- Joined fields are checked for definite concrete conflicts. Generic
  agreement and consistent substitutions over an entire usage are checked
  by 6b's matcher, including inside joined fields (formal core, 6.2).
- A candidate carries its `Scheme.t`, joined-record paths, source usages
  for its parts, and paths where `Never` came from empty-list defaulting.
  Defaulting provenance is read from the frozen variable's existing
  empty-origin link; no change to elaboration is needed.
- Construction only reads frozen usages. `test/test_extract.ml` checks
  signatures and rejection paths, nested joins and polarity, scope,
  rigid identities and lacks sets, provenance, and unchanged usage graphs.

### Step 6b: implemented

- `Extract.compatible candidate usage` returns `Ok ()` or a mismatch with
  both observations, a path, a reason and an earlier binding path when
  available. Each comparison gets its own private type and row bindings.
- Label matching uses bounded sets: a candidate set `S` is fixed with
  both bounds equal to `S`; a negative usage contributes its lower bound;
  a positive usage contributes its lower and upper bounds to the lower
  constraint, and retains its upper constraint. This implements inclusion
  at negative positions and equality with a present upper bound at positive
  positions. Instantiations of generalized types can also solve consistent
  label constraints across occurrences.
- Positive usage `Never` contributes a fresh unconstrained term. Negative
  usage `Never` and signature `Never` remain concrete. Joined closed rows
  match open observations by binding their tails to the unobserved
  remainder; repeated tails must agree and all lacks sets are enforced.
- `Extract.select field usages` tries candidates in source order and
  returns the first matching every usage, including itself. On failure it
  retains each attempt's construction rejection or first mismatch for 6c.
  `Extract.field` renders a generic diagnostic and raises `Diagnostic.Error`.
- `Extract.file core usages` first checks that every public field has a
  usage, then returns selected candidates in declaration order. It reads
  already-elaborated usages; it does not re-type specs or check production.
  The caller retains elaboration warnings.
- `test/test_match.ml` checks substitutions, bounded label sets, polarity,
  `Never`, row remainders, lacks sets, occurs checks and input immutability.
  `test/test_extract.ml` also checks signature selection, all extraction
  rejection cases, source ordering, provenance, generic joined fields and
  generic messages. R14 passes extraction and remains a step 7 re-check.

### Step 6c: implemented

- `Diagnostic.extraction_conflict` has one variant per kind of conflict,
  and `Extraction_conflict` carries one of them instead of a path and a
  list of observations. Position phrases ("the result of 'same'", "field
  'size' of the result", "its result") are built by `Extract.Path`.
- `Extract.explain` picks the most telling of `select`'s failures:
  1. a contradiction inside one spec, found while building its candidate
     (R25, and the one-spec forms of R7, R23, R24);
  2. an unconstrained most general use, when every other candidate failed
     only on it (R13, R16, and a result only seen as an empty list's
     element);
  3. otherwise the first usage a candidate does not cover.
- It then reads the usages at the failing position to say what each spec
  observes there: which handler excludes a label (R7, including an ensure
  or a built-in's signature), whether specs split the labels (R26, R28) or
  the fields (R27), whether a record is whole or observed (R23, R24, R2),
  whether a generic spec's relationship is broken (R10), or each spec is
  generic elsewhere (R11), or no use is generic (R1). Anything else falls
  back to "uses `f` as T, which does not fit U" (R3).
- An unconstrained parameter gets different advice from an unconstrained
  result: "call it with an argument of a known type there".
- `test/test_extract.ml` checks the exact message of every extraction-stage
  R case, the one-spec variants, and the other handler and fallback kinds,
  and that explaining a conflict leaves the frozen usages unchanged.

### Messages (6c)

A generic conflict ("no use of `f` is compatible with all the others: spec
P and spec Q disagree at the result") is enough for 6b. Section 8.2 asks for
more specific messages, which fall into a few kinds:

- **Unconstrained position** (R13, R16): "the most general use of `f`
  (spec P) does not constrain its result; add an `ensure` that does".
- **Split observations** (R26, R27, R28): "spec P observes `'true` and spec
  Q observes `'false` at the result of `same`; one spec must observe both".
- **Relationship broken by a concrete use** (R10) and **partially generic
  uses** (R11): found by anti-unification (6.1), which locates the
  positions where the tuples disagree.
- **Concrete where generic was probably meant** (R1): suggest `some(?A)`.
- **Inclusion failures** (R7, R23): name the label or field and both
  specs.

### Decisions confirmed for 6a

0. **A field passed to another field is unconstrained** (found in 5c).
   In `ensure apply(g, 1) == 1`, `apply` has no signature during
   elaboration, only a usage, so nothing relates its parameter to `g`, and
   `g`'s usage is a bare `α`. Unless another spec uses `g` directly, `g`
   has no fully constrained usage, and extraction reports it. This is what
   sections 5 and 6 specify, and is accepted for the core. Iteratively
   extracting `apply` and re-elaborating to learn about `g` would change
   the inference rules and is deferred to a separate design discussion.
   Passing a field to a built-in, as in `map([1], g)`, does constrain `g`.

1. **Paths and the joint walk**, as above, rather than joining after the
   fact. It is one traversal for joins, polarity and the
   fully-constrained test.
2. **Candidates are tried in source order** (spec order, then occurrence
   order), and the first that qualifies wins.
3. **Messages come in two stages**: generic in 6b, dedicated in 6c, so that
   extraction is right before it is helpful.
4. **The lacks sets of rigid rows are kept** in signatures, as section 9.2
   records for now (option 1 of that open point).

---

## Step 7: production checking and the pipeline (formal core, section 7)

**Goal:** check every field's implementation against its signature,
re-type every spec against all signatures, and run the whole pipeline on a
file.

### What needs to happen

1. **`Γsig`**: the signatures from extraction, by field. They are kept as
   **candidates**, not bare `Scheme.t`, because messages need their
   provenance: `origins` (which spec supplied each part) and `empty_lists`
   (which `Never` came from defaulting).
2. **Re-type every spec in `Γsig`** (7.4, step 4): `Spec.elaborate` in the
   other field mode, where each field use instantiates its signature. This
   catches R14.
3. **Infer locals in `Γsig`**, as `Infer.file` already does.
4. **Check each field** (`[Check]`, 7.2): infer the body, copy the field's
   signature with flipped polarity (fresh⁻), its generalization variables
   made rigid and its rows made rigid rows with their lacks sets, and unify.
   Generalized locals make the checks independent, so they run in
   declaration order. Label sets of locals stay shared, which is what
   produces R18's action at a distance.
5. **Warnings**: unreachable branches, once all checks are done.
6. **`Check.file`** runs the whole pipeline and raises the first error, in
   stage order.

### Design

- **`Path` moves to `lib/path.ml`.** Messages need path phrases ("the
  result of field 'compare' of the result of 'mk'") inside
  `Infer.instantiate` and `Unify`, but `Path` lived in `Extract`, which
  depends on `Infer`. `Extract.Path` stays as an alias, so its tests are
  unchanged.
- **Unification failures carry a path.** `Unify.unify` threads the path of
  the subterms it compares, as `Extract.Match` does, so a failure says
  where in the two types it happened. R22 ("'mk' returns the field 'name'
  at its result") and R20 need it; for R20, the failing path is compared
  with the candidate's `empty_lists`, so the defaulted `Never` is found
  exactly.
- **Skolemizing copy.** `[Check]` uses `Infer.instantiate`'s hooks with
  negative polarity and the scope "the signature of `f`". Skolems take the
  names the signature prints (`X`, `Y`, `R`), so a message such as "X
  stands for any type in the signature of 'identity'" (R5) matches the
  printed signature.
- **Result handlers.** Under fresh⁻, a label set at a positive position of
  the signature gets an upper bound from the field's own signature. Its
  handler names the field, the path, and the specs that supplied the set
  (from `origins`), so that R6, R17 and R21 read "'same' returns 'false
  (from 4:9), which no spec observes or handles at its result; spec 'P'
  (1:30) observes only 'true".
- **Label sources from a field's own signature.** At a negative position,
  a label set gets a lower bound from the signature. Its source names the
  field, the path and the specs, so that a non-exhaustive case reads "The
  case at 3:5 does not handle 'c, which spec 'P' (1:30) passes to
  parameter 1 of 'f'". Today a label's source is only a position.
- **Spec names in messages** come from the candidates' `origins`, recorded
  since 6a, so they are part of 7b rather than a later addition.

### Messages (section 8.2, in substance)

| Case | Message, roughly |
| --- | --- |
| R5 | "...has type Num, but X is expected: X stands for any type in the signature of 'identity'" |
| R6, R17 | "'same' returns 'false (from 4:9), which no spec observes or handles at its result; spec 'P' (1:30) observes only 'true" |
| R21 | the same, at "the result of field 'compare' of its result" |
| R22 | "'mk' returns the field 'name' at its result, which no spec observes; spec 'P' (...) observes only 'compare'" |
| R20 | "'keep' returns Num elements, but its specs only observed an empty list there (spec 'P' at ...); add a spec that observes a non-empty result" |
| R18 | from shared label sets: the label's source in `g`, and the result of `f` |
| R9, R12, R14, R19 | the existing inference messages, already right in substance |

### Sub-steps

| Sub-step | Content | Tested by |
| --- | --- | --- |
| 7a | `lib/path.ml`; the skolemizing fresh⁻ copy with printed names; `Infer.check_fields` (locals, then each field) | specs and implementations through lowering, elaboration and extraction: all A cases accepted, A10 via specs; R5, R9, R12, R19 rejected with existing messages |
| 7b | Paths in `Unify` failures; result handlers and label sources from a field's own signature; spec names from `origins` | R6, R17, R18, R20, R21, R22 and an exhaustiveness case, with exact messages |
| 7c | Re-typing specs (`Spec.elaborate ~mode`), with the warnings policy | R14; spec warnings come from re-typing |
| 7d | `Check.file`, the `duetto-check` executable, end-to-end tests | every A case with its signature; every R case at its stage (elaboration, extraction, checking, re-check); `examples/invoice.duetto` checks, and its signatures match its comments |

### Step 7a: implemented

- `Path` is now `lib/path.ml`; `Extract.Path` is an alias for it.
- `Scheme.names` gives the names printing assigns to a signature's
  variables. `Infer.skolems` makes the rigid variables a field is checked
  with, under those names and the scope "the signature of 'f'".
- `Infer.check ~signatures core` infers the locals in `Γsig`, then checks
  every field in declaration order against its signature, copied with
  flipped polarity and skolems. It returns the locals' types and the
  unreachable-branch warnings.
- **Checking is bidirectional for lambdas** (not in the original plan).
  Inferring a field's body first and unifying at the end reports every
  conflict at the whole body, with whole types. Instead, a lambda checked
  against a function type with as many parameters takes its parameter
  types from the signature, and its body is checked against the result,
  recursively. The constraints are the same as in section 7.2, found in
  another order, so R5 is now reported at `x` in `x + 1`. It also means a
  `case` on a parameter sees the signature's labels from the start, which
  7b builds on.
- `test/test_check.ml` runs specs and implementations through lowering,
  elaboration and extraction, then `Infer.check`: every A case of section
  8.1 is accepted with its signature (A10 via specs), with recursion,
  locals and computed fields; R5, R9, R12, R19 and two other failures are
  rejected with exact messages. `examples/invoice.duetto` also checks in
  full, with the signatures its comments state; 7d makes that a test.

### Step 7b: implemented

- **Failure paths.** `Unify.unify_at_path` raises `Error_at (failure,
  path)`, the path of the innermost subterms being unified; a record's
  row failures are at the record's path. `Unify.unify` keeps its interface
  and its `Error` exception for every other caller.
- **Label sources.** A lower bound's source is now a
  `Diagnostic.label_origin`: a position, as before, or `Passed`, the specs
  that pass the label to a position of the field being checked.
  `Ty.fresh_labels ~lower` still takes positions; `~origins` takes any
  source.
- **Result handlers.** `Diagnostic.handler_kind` has a fourth kind,
  `Result_of`: a position of the field being checked, with the specs that
  observed it. `Unhandled_label` also reports the labels the handler
  accepts.
- **Provenance.** `Infer.provenance` is what a signature owes to its specs:
  the spec uses at each position, with what each observed there, and the
  positions where `Never` came from an empty list. `Extract.provenance`
  builds it from a candidate's `origins` and `empty_lists`;
  `Infer.check ~provenance` takes it per field.
- With it, `Infer.instantiate ~own` gives the field's own signature
  descriptive label sources at its parameters and result handlers at its
  results, and `check_against` tracks the path within the signature, so
  that a failure there becomes `Unobserved_field` (R22) or
  `Empty_list_result` (R20, matched exactly against the candidate's
  `empty_lists`).
- `test/test_check.ml` checks R6, R17, R18, R20, R21, R22 and a
  non-exhaustive case on a parameter with exact messages that name the
  specs; `test/test_unify.ml` checks failure paths. The invoice example
  still checks in full.

### Step 7c: implemented

- `Spec.elaborate ?signatures` and `Spec.file ?signatures` re-type specs
  in `Γsig`: the environment's field mode is `Signatures`, so each use of
  a field instantiates its signature (fresh⁺), and no usages are
  recorded. Everything else, rigid variables from `some` included, is as
  in elaboration.
- The warnings of the re-typed specs are the ones to report (decision 4).
  In practice they equal the first elaboration's: a spec's case on a
  field's result only handles labels that extraction has joined into the
  signature, so re-typing adds no unreachable branch there.
- `test/test_check.ml` re-types the specs of every case between
  extraction and checking, as the pipeline will; R14 is rejected at the
  inner call, and two tests check that re-typing records no usages and
  finds the specs' warnings. The invoice example re-types cleanly.

### Step 7d: implemented

- `lib/check.ml`: `Check.file` runs the pipeline on a lowered file, in the
  order at the top of this file, and returns every field's signature, in
  declaration order, and the warnings: the specs' from re-typing, then
  production code's. The first error is raised. `Check.source` also parses
  and lowers, with lowering's warnings first.
- `bin/check.ml`: `duetto-check`, run as `dune exec duetto-check --
  file.duetto` or on standard input. It prints `name : type` for each
  field, warnings on standard error, or the first error with exit code 1.
- `test/test_check.ml` runs everything through `Check.source`: every A
  case, and every R case at its stage (R4 and R15 at elaboration, R8, the
  extraction cases, the checking cases, and R14 at re-checking).
- **The examples are acceptance tests.** Every file under `examples/` must
  check without warnings, and each comment of the form `#   name : type`,
  with continuation lines indented further, must state exactly the
  signature the checker prints. Making that hold showed that the comment on
  `invoice` was wrong in two ways: signatures expand aliases (`[Item]`,
  `Tier`), and a joined result lists its fields in the order its spec
  observes them (`total` first). The comment now says so, and the example's
  header tells the reader how to print every signature.

**Step 7, and with it the formal core's type checker, is complete.**

### Decisions confirmed for 7a

1. **`Path` moves to `lib/path.ml`**, with `Extract.Path` as an alias.
2. **Unification failures carry a path** within the types compared.
3. **Labels from a field's own signature have descriptive sources**: the
   field, the path, and the specs that supplied them.
4. **Spec warnings come only from re-typing.** With signatures in place,
   re-typing sees the real label sets of field results, so its
   unreachable-branch warnings are the accurate ones.
5. **A separate executable, `bin/check.ml`**, run as `dune exec
   duetto-check < file.duetto`. It prints each signature as `name : type`,
   then the warnings, or the first error with exit code 1. `bin/main.ml`,
   the evaluator, is untouched.
6. **The first error stops the pipeline**, as in every earlier stage.
   Collecting several errors per file is a separate project.

---

## Execution: overall design

Programs run in an **interpreter over the core form**, after type checking.
Compiling is deferred: the hard part of running Duetto is not speed but the
semantics the runtime must keep, and a compiler would need a runtime
library for all of it anyway:

- **function identity** (design draft, section 5.1): closures compare by
  lambda site and captures, which plain host closures do not preserve;
- **types at run time**: `some(T)` generates values from `T`, which the
  core form keeps;
- **determinism and replay** (sections 2 and 7.2), and later shrinking,
  discards, doubles and recipes, all of which will change as the design
  settles.

The workload is small: a few hundred generated cases per spec. If the
recipe catalogue makes it large (section 13.1), the next step is compiling
the core form to OCaml closures. The core form is also the natural input
for any real backend later.

The toy evaluator in `bin/main.ml` runs on the surface syntax tree, untyped
and without name resolution, so it is not extended. Its ideas carry over:
`Num`, structural equality, reporting `ensure`, summoning values for
`some`. Only checked programs run, so features outside the formal core
(doubles, `do`, non-label patterns, struct unions) run once the checker
supports them.

---

## Step 8: the initialization-order check (design draft, section 3.5) — done

**The rule:** for each computed binding `b`, collect the lambda bindings
reachable from its initializer, transitively. Every computed binding those
lambdas mention must be initialized before `b` is evaluated. The formal
core assumes this rule holds (its section 4.2), and function equality
needs it to terminate (design draft, section 5.1).

### Design

- **Nesting.** In `x = { y = f(1), << y }, f = n -> z, z = 1`, `y` reaches
  `f`, which reads `z`, initialized after the file's entry `x` that contains
  `y`. A read binding is compared, in its own struct, with the entry of that
  struct that contains `b`.
- **A lambda's own bindings do not count**: they are initialized during the
  call. Their order is checked within their own struct.
- **File fields count**: in `f = x -> c, a: f(1), c: 2`, the field `a`
  reads `c` too early.
- **`ensure` entries in specs are evaluated in place**, so they are checked
  like computed bindings. Specs see the whole file, which is initialized
  before any spec runs.
- **"Mentions" is conservative**: a lambda passed as a value counts as
  possibly called.
- **The message** gives the chain, as in section 3.5: "'f_res' at 4:3 is
  used before it is initialized: f_res calls f, f calls g, g reads f_res".
- **A standalone core analysis** in `lib/dependency.ml`, extracted from
  `lib/init_order.ml` in step 9a, independent of inference. Its binding
  index and reference graph are shared with capture analysis; validation
  remains in `Init_order`. `Infer.mentions` and its typing components are
  unchanged: they omit file fields and do not carry the scope, execution
  context or reference positions this check needs.
- **Execution boundaries.** Eager nested structs run during their
  containing entry. A lambda body runs later: dependencies outside it
  are checked at its uses, not at its declaration position. Parameters
  and bindings created inside the lambda are not prerequisites of the
  call; initialization inside its body is checked separately.
- **References and witnesses.** Both `Core.Var` and `Core.Field` count.
  All expression forms and case branches are traversed conservatively.
  Direct calls and value mentions retain their positions. A cycle-safe,
  breadth-first search finds a short chain, with source order breaking
  ties; an initialized computed binding need not be expanded again.
- **Diagnostics** are structured `Diagnostic.Error` values naming the
  unavailable binding, the initializer or ensure, and the reference
  chain. Value mentions are described as mentions, not definite calls.
- `Init_order.file : Core.file -> unit`, run by `Check.file` before spec
  elaboration. Lowering's scope errors still come first; initialization
  errors precede typing.

### Sub-steps

Each sub-step is implemented, tested and reviewed before the next starts.

| Sub-step | Content | Tested by |
| --- | --- | --- |
| 8a (done) | File binding index, conservative references, top-level initialization checks and chain diagnostics; no pipeline integration | section 3.5's examples adapted to file level, early and safe calls, recursion, fields, value mentions, shadowing and deterministic chains |
| 8b (done) | Nested scope and containing-entry tracking, lambda execution boundaries, spec locals and `some`, ensures and block results | nested early reads and safe variants; lambda-local initialization; spec entry order and the fully initialized file |
| 8c (done) | `Check.file` integration, pipeline documentation and acceptance checks | error precedence, existing signatures and warnings, and the invoice example |

### Step 8a: implemented

- `Init_order.analyze` (now `Dependency.analyze`, after step 9a) indexes
  file bindings by their resolved ids and source positions, classifies
  syntactic lambdas, and records reference
  occurrences separately from validation. The traversal includes every
  core expression form and distinguishes callee references from value
  mentions.
- `Init_order.file` checks each file-level computed initializer in source
  order. It follows reachable lambdas breadth first, with a visited set
  per initializer, and rejects computed reads at or after the initializer.
  Available computed bindings are not expanded. Parameters and nested
  declarations are distinguished from file bindings by their unique ids.
- `Diagnostic.Initialization_order` retains the unavailable declaration,
  the binding being initialized, and each chain edge's declaration and
  reference positions. Messages distinguish calls, mentions and reads;
  shortest chains win, with occurrence order breaking ties.
- `test/test_init_order.ml` has 35 focused tests, independent of typing:
  the section 3.5 examples at file level, safe and early calls, aliases,
  self and mutual recursion, fields, higher-order mentions, conservative
  traversal, shadowing, chain selection and positions with a filename.
- At this stage the pass covered file initialization only; 8b extends it
  to nested scopes and specs, and 8c integrates it into `Check.file`.

### Step 8b: implemented

- The analysis now indexes bindings in every struct and spec, including
  `some` bindings. Evaluation sites are computed initializers, ensures,
  and block results. Each site retains the current entry of its own scope
  and of every enclosing eager scope, so a captured read is compared with
  the containing entry in the binding's own scope.
- Entering any lambda body starts a fresh execution context. Its external
  dependencies are checked at its uses, while initialization within the
  body is checked separately, even for an unused lambda. References exclude
  parameters and declarations inside the summarized expression: a call does
  not require its own locals to exist beforehand, including on recursion.
- Spec contexts begin after file initialization. Spec locals and `some`
  values remain source-ordered, and each ensure is checked at its entry;
  calls from specs can read all initialized file fields and their captures.
- Diagnostic sources distinguish bindings, ensures and block results.
  Ensures and results carry their source positions, and any same-named
  declarations in a chain are disambiguated by position. The reference
  chain remains deterministic and distinguishes calls, mentions and reads.
- The focused suite now has 89 tests (54 added in 8b), covering nested
  fields and blocks, scopes under every expression form, safe and early
  captures across lambda boundaries, recursive invocations, returned
  closures, spec entry order and file readiness. `dune test` and
  `dune build` pass.
- The complete pass is available as `Init_order.file`; 8c integrates it
  into the pipeline and adds error-precedence acceptance tests.

### Step 8c: implemented

- `Check.file` calls `Init_order.file` before spec elaboration. Both the
  lowered-core entry point and `Check.source` now enforce initialization
  order, and `duetto-check` reports its diagnostics through the existing
  error handler. Parsing and lowering errors still take precedence.
- `test/test_check.ml` adds 14 integration tests: initialization errors
  precede elaboration, missing usages, extraction conflicts, re-typing,
  local inference and implementation checking; nested and spec errors
  retain their chains; valid files retain their signatures. A combined
  warning case verifies that lowering, spec and implementation warnings
  are reported once, in that order.
- The existing example acceptance test now includes initialization order:
  `examples/invoice.duetto` checks without warnings, and all its stated
  signatures still match. The pipeline diagram, README and pipeline
  descriptions now show initialization before typing.
- `dune test` and `dune build` pass. CLI smoke checks confirm initialization
  errors exit with code 1, keep signatures off standard output, and retain
  filenames or `<stdin>` in diagnostics. The invoice produces the same
  signatures without warnings from a file and standard input; a warning
  case retains its standard-error output and successful exit status.

**Step 8 is complete.** The core evaluator (9) is now also complete;
running specs (10) is next.

### Tests

Section 3.5's two examples, the nested case, file fields, an `ensure`, a
lambda passed as a value, and a binding that reads itself through a
lambda; the invoice example passes.

---

## Step 9: shared dependency analysis and the evaluator

**Goal:** interpret a checked `Core.file`, preserving structural equality
and function identity. Spec execution, generators and the test executable
belong to step 10.

### Module boundaries

- **`lib/dependency.ml`**: the binding index, scope information, free
  references and evaluation contexts extracted in 9a from
  `Init_order.analyze` and `Init_order.references`. Both initialization
  checking and capture analysis use this module. It traverses every core expression form,
  including nested lambdas, structs and spec bodies, and retains resolved
  ids, source order, reference positions, calls versus value mentions, and
  lambda execution boundaries. Its records describe the core directly;
  initialization diagnostics are constructed by `Init_order`.
- **`lib/init_order.ml`**: retain initialization validation, witness
  selection and diagnostics, consuming the shared analysis. Its public
  `file` entry point, checking behavior and messages stay the same.
  `Infer.mentions` and inference's typing components are unchanged.
- **`lib/eval.ml`**: values, environments, execution and equality, with a
  `Captures` submodule deriving closure identity metadata from the shared
  analysis. Preparation and evaluation are separate, so metadata is built
  once and reused for all spec cases in step 10.

The shared module is preferred to having the evaluator depend on
initialization-checking internals, even though it requires refactoring
step 8. The existing initialization tests guard that refactoring.

### Values and environments

- **Values**: numbers (`Num.t`), strings, labels (Duetto tags), lists,
  records, closures, primitive functions and opaque generated values.
  `Never` has no runtime value.
- **Primitive functions**: represent `Builtins.t` values explicitly.
  `length`, `map`, `fold`, `filter` and the arithmetic and concatenation
  primitives all use the same application path as closures. Their internal
  identifiers are separate from Duetto tags such as `'true`.
- **Opaque generated values**: represent the abstract values that step 10
  will supply for `some(?A)`, using an explicit namespace and member
  identity. Duetto code can pass, store and compare them; their contents
  are inaccessible. They introduce no source syntax, and the evaluator
  performs no generation or random draws.
- **Environments**: key lexical bindings by `Core.var.id`, with slots
  initialized once. Every struct evaluation and function invocation gets
  fresh slots, so repeated or recursive calls cannot overwrite earlier
  closures' captures. Both `Core.Var` and `Core.Field` read their resolved
  binding's slot.
- **Struct initialization**: allocate all binding slots, install every
  syntactic lambda binding, then evaluate computed bindings in source
  order. A record exposes only its fields; a block evaluates its result
  after its bindings. The file retains its private environment as well as
  producing the exported record.
- **Closures**: retain their parameters, body, lexical environment, lambda
  site and designated identity-capture slots. Captures are read when
  comparing, since a later computed capture may still be uninitialized
  when the closure is installed.

### Capture analysis and equality

- **Sites**: use the lambda's source position, unique within a file, as
  already decided. The core form needs no change. Prepare metadata for
  every lambda, including lambdas in spec bodies.
- **Sibling groups**: in each struct or spec, syntactic lambda bindings
  form one group. For each member, separate references to group members
  from external free references. Follow sibling references transitively
  with a visited set, and collect the external captures of every reachable
  member. Deduplicate captures by resolved id and order them
  deterministically. An unrelated sibling contributes no captures.
- **Anonymous lambdas**: capture their free variables. A referenced lambda
  outside a closure's own sibling group is captured as a function value.
  Parameters and declarations inside the lambda are excluded from its free
  references; nested lambdas' external dependencies are included.
- **Equality**: implement it explicitly. Numbers use `Num.equal`; strings
  and labels compare their values; lists compare positionally; records
  compare their complete field sets and corresponding values, independent
  of order, including fields hidden by an open type. Primitive functions
  compare by `Builtins.t` identity, and opaque values by namespace and
  member identity. Closures compare by site and recursively equal identity
  captures. Compare only designated capture slots, since whole lexical
  environments contain recursive sibling links. Initialization checking
  is the precondition for capture equality terminating (design draft,
  section 5.1).

### Execution and interface

- **Expressions**: implement every `Core.expr_node`, explicitly evaluating
  operands and arguments from left to right. A label `case` evaluates only
  the selected branch. Closure calls extend their lexical environment with
  fresh parameter slots.
- **Unit calls**: normalize no arguments to one empty-record argument,
  matching inference. A zero-parameter lambda accepts that argument, so
  `f()`, `f({})` and passing such a lambda to `map([{}], f)` agree.
- **Primitives**: dispatch arithmetic to the existing `Num` operations,
  including `Num.rem`, and implement string concatenation, `length`,
  left-to-right `fold`, `map` and `filter`. Callbacks use ordinary
  application; map and filter preserve list order.
- **Entry points**: prepare a checked core file, initialize its bindings,
  evaluate an expression in an environment, apply a function, compare
  values and look up bindings. Scope allocation and lambda installation
  are separate from evaluating computed entries, so step 10 can interleave
  spec locals, generated values and ensures without duplicating scope
  handling. File initialization itself does not run specs.
- **Errors**: report `Stack_overflow` through the diagnostic system at
  evaluation entry points, with source context. Reading an uninitialized
  slot or encountering an impossible value shape is an internal invariant
  failure; checked programs have no ordinary runtime type or arithmetic
  errors.

### Sub-steps

Each sub-step is implemented, tested and reviewed before the next starts.

| Sub-step | Content | Tested by |
| --- | --- | --- |
| 9a (done) | Extract `Dependency`, refactor `Init_order` to consume it, and implement capture metadata in `Eval.Captures` | existing step 8 and pipeline tests; direct and transitive captures, self and mutual recursion, unrelated siblings, file fields, shadowing, anonymous and nested lambdas, and spec lambdas |
| 9b (done) | Values, lexical environments, fresh slots, closure creation and struct initialization | hoisting, later computed captures, source order, fields versus private locals, blocks, escaping closures and independent invocations |
| 9c (done) | Expression evaluation, application and every primitive | primitive dispatch and application, string concatenation, unit calls, higher-order calls, list order, empty lists, selected case branches and terminating recursion |
| 9d (done) | Structural and function equality, runtime diagnostics and integration | section 5.1 examples, distinct lambda sites, equality through lists and records, record field order and hidden fields, primitive and opaque value identity, stack exhaustion, and checked invoice field calls |

### Step 9a: implemented

- `Dependency.analyze` and `Dependency.references` now provide the shared
  binding index, free occurrences, scopes and eager evaluation contexts.
  Evaluation sites describe core bindings, ensures and block results;
  `Init_order` constructs their diagnostics and retains validation and
  witness selection. The analysis also indexes every named and anonymous
  lambda, including spec lambdas, with its source site, sibling-group
  membership and free references.
- `Eval.Captures.analyze` follows references within each lambda's own
  sibling group with a visited set, collecting external captures of every
  reachable member. Functions outside the group are captured as values;
  computed bindings are not expanded. Captures are deduplicated and sorted
  by resolved id, and indexed by lambda source position.
- `Eval.prepare` retains the core and its prepared capture metadata.
  `Eval.Captures.find` retrieves a lambda's captures by site. Preparation
  reads no runtime values, executes no specs and leaves the core unchanged.
  Step 9b adds runtime values and scope execution.
- `test/test_eval.ml` adds 49 focused tests for direct and transitive
  captures, cycles, unrelated siblings, file and nested fields, lexical
  boundaries, computed aliases, shadowing by resolved id, discovery under
  every expression form, spec scopes, filenames and source sites, and
  deterministic preparation without core mutation.
- `dune test` and `dune build` pass. All 89 initialization tests and the
  existing pipeline tests pass with their original expected diagnostics,
  witness chains, error precedence, signatures and warnings.

### Step 9b: implemented

- `Eval.value` represents numbers, strings, labels, lists, records,
  closures, primitive functions and opaque values with an explicit
  namespace and member identity. Records use a map of field names.
- `Eval.Env` uses persistent maps of resolved ids to slots initialized
  once. Allocation preserves enclosing environments, and guards reject
  missing bindings, premature reads, duplicate allocation and repeated
  initialization as internal invariant failures. Each invocation and
  struct evaluation allocates its own parameter and local slots.
- Closures retain their defining environment, originating program, source
  site, parameters, body and designated identity-capture slots. Creation
  retrieves slots without reading their values. Retaining the originating
  program also preserves nested lambda metadata when a closure is passed
  to a caller from another program.
- `Eval.enter_scope` allocates all bindings and installs lambdas before
  computed entries run. `Env.allocate`, `Eval.install_lambdas` and
  `Eval.initialize_binding` are also available separately, so step 10 can
  supply generated bindings and evaluate ensures between spec entries.
- `Eval.expr` evaluates literals, variables, primitive function values,
  lists, projections, lambdas, closure applications and structs. Closure
  calls normalize no arguments to `{}`, including accepting an explicit
  empty record for a zero-parameter lambda. Computed bindings run in
  source order; a block evaluates its result afterwards, and a record
  exposes only its fields.
- `Eval.file` returns the initialized private environment and exported
  record without executing specs. `Eval.apply`, `Eval.field` and
  `Env.find` support calls and lookup from the runner. Step 9c completes
  primitive application and label `case`; step 9d adds equality and stack
  diagnostics.
- `test/test_eval.ml` adds 48 tests, for 97 total. Runtime sources pass
  `Check.file` before evaluation. Coverage includes hoisting, computed
  initialization order, later captures, blocks, exported and private
  bindings, lexical shadowing, escaping closures, repeated invocations,
  recursive sibling slots, cross-program callbacks, primitive and opaque
  values, scope staging for specs and initialization guards.
- `dune test` and `dune build` pass; existing initialization and pipeline
  coverage remains unchanged. Arithmetic semantics are not retested.

### Step 9c: implemented

- `Eval.apply` dispatches primitive function values through
  `Eval.primitive`, which handles every `Builtins.t` constructor.
  Arithmetic delegates to the existing `Num` operations, including
  `Num.rem`; concatenation operates on strings, and `length` returns the
  number of list elements as a `Num`.
- `fold` visits elements from left to right and calls its callback with
  the accumulator first, then the element. `map` and `filter` also call
  callbacks from left to right and preserve element order. All callbacks
  use ordinary `Eval.apply`, including primitive callbacks and
  zero-parameter lambdas receiving `{}`. Filter predicates must return
  `'true` or `'false`; any other result is an internal invariant failure.
- Label `case` evaluates its scrutinee and only the matching branch.
  Selected branches use the current lexical environment and can evaluate
  blocks, create closures or make recursive calls. A non-label scrutinee
  or missing branch is an internal invariant failure with the case's
  source position. Step 9d completes expression evaluation with equality
  and adds stack diagnostics.
- `test/test_eval.ml` adds 49 tests, for 146 total. Coverage includes each
  numeric primitive's dispatch, string concatenation, list primitives on
  empty and nonempty lists, accumulator and result types, callback
  captures, first-class primitives, unit callbacks, selected branches,
  escaping closures and self and mutual recursion through label
  transitions. Numeric semantics remain covered by `test_num.ml`.
- Evaluation-order tests deliberately stage checked sources before their
  computed bindings are initialized. The first premature read verifies
  that callees precede arguments, arguments and list elements run from
  left to right, and each list primitive calls callbacks from left to
  right, using the existing initialization guards without adding effects.
- `dune test` and `dune build` pass. Step 9d completes equality, runtime
  diagnostics and invoice integration.

### Step 9d: implemented

- `Eval.equal` compares runtime values explicitly and returns an OCaml
  boolean; a core `==` evaluates its operands from left to right and
  returns the Duetto label `'true` or `'false`. Numbers use `Num.equal`,
  lists compare positionally, and records compare complete field sets and
  values independently of field order, including fields hidden by an open
  row. Primitive functions compare by identifier; opaque values compare
  by namespace and member identity.
- Closures compare by lambda source site and the values in their
  designated identity-capture slots, recursively. All captures contribute,
  including captures reached through siblings and through captured
  functions. Equality reads these slots at comparison time and never
  traverses whole lexical environments or uses allocation identity.
  Recursive sibling groups therefore do not create equality cycles.
- `Diagnostic.Runtime_stack_overflow` reports stack exhaustion through the
  existing diagnostic system. Public expression evaluation, function
  application, equality and binding initialization guard their entry
  points. The recursive interpreter runs beneath those guards, preserving
  tail calls. Source context identifies the requested expression or
  initializer; direct closure application defaults to the lambda's site.
  `Eval.apply` and `Eval.equal` accept `?at` for a caller-supplied position,
  while direct host calls without a source can report exhaustion without
  one. Internal invariant failures retain their existing errors.
- `test/test_eval.ml` adds 49 tests, for 195 total. They cover structural,
  function, primitive and opaque equality; the section 5.1 examples;
  unrelated siblings and uncaptured locals; multiple captures; captures
  of functions with their own captures; equality through lists, records
  and open rows; distinct source sites and allocation independence; and operand
  evaluation order. The pending-operation exception is removed.
- Seven stack tests cover file initialization, expression evaluation,
  closure calls, primitive callbacks, direct equality, optional source
  context, recovery after an overflow and preserved tail recursion.
  Tests temporarily lower the host stack limit and restore it afterwards,
  keeping overflow checks small and bounded.
- The invoice fixture is passed to the evaluator suite by Dune. It is
  parsed, lowered and checked once, without warnings, then initialized and
  exercised through every exported field with concrete inputs, including
  the invoice result, predicate callbacks and recursive overdue payments.
  No specs are executed by this integration test; that remains step 10.
- `dune test`, `dune build` and `git diff --check` pass. The README now
  records the completed core evaluator and the remaining spec runner.

**Step 9 is complete.** Step 10 adds generators, spec execution, reports
and the `duetto-test` executable.

### Tests and completion

- Extend `test/test_eval.ml` as each sub-step completes. Focused capture
  tests inspect prepared metadata; behavioral tests evaluate checked
  sources.
- Preserve the existing initialization diagnostics, chain ordering and
  error precedence through the dependency refactor.
- For arithmetic, test evaluator dispatch and application only. Exactness,
  wheel arithmetic, division by zero and remainder semantics are already
  covered by `test/test_num.ml`; do not duplicate that numeric test suite.
- Reproduce section 5.1's examples: `adder(1) == adder(1)` is `'true`,
  `adder(1) == adder(2)` is `'false`, and `make(1) == make(2)` is `'false`
  through the sibling's capture. A returned `id` must remain equal across
  calls when only an unrelated sibling captures a changing argument.
- Parse and lower `examples/invoice.duetto` once, run `Check.file`, prepare
  and initialize the evaluator, and invoke representative exported fields
  with concrete inputs. Check their results without adding spec execution.
- Run `dune test` and `dune build`. Update this plan with implementation and
  validation results as each sub-step completes. Step 10 retains
  generators, spec execution, reports and `duetto-test`.

---

## Step 10: running specs (`lib/run.ml`, `duetto-test`)

**Step 10 is complete.** Sub-steps 10a to 10d implement the nested-module
architecture, spec preparation, generation, case execution, structured
results, reports, source entry point and command below.

**Goal:** check a file, initialize it once, execute every spec with concrete
generated values, and report a deterministic, replayable result.

### Architectural options

| Option | Consequences |
| --- | --- |
| Add generation and spec execution to `Eval` | Keeps execution together, but makes the interpreter responsible for randomness, case counts and test outcomes. Step 9 deliberately supplies scope operations so this is unnecessary. |
| Add `Run`, with internal `Random`, `Generator` and `Report` modules | Keeps the interpreter reusable and all step 10 policy together. The components can be tested independently through their module interfaces. **Recommended.** |
| Put generation in `lib/generate.ml`, execution in `lib/run.ml`, and reporting in another module | The same separation of responsibilities, with more public modules. Reasonable if their size warrants it; start with the internal modules above. |

`Run` consumes the existing immutable `Core.spec` and expanded `Scheme.ty`
values, and produces `Eval.value`s. It does not generate from extracted field
signatures or mutable inference types. No changes to the core syntax or
evaluation semantics are needed.

### Existing decisions

- **Generators**, driven by `some(T)`'s expanded type:

  | Type | Generated |
  | --- | --- |
  | `Num` | `0`, `1`, a random whole number in 2..100, or `1/2` |
  | `String` | 0 to 5 characters from a small alphabet, `""` included |
  | label union | one of its labels, uniformly |
  | list | 0 to 5 elements |
  | exact record | its fields |
  | `?A` | opaque tokens from a pool of 3 per variable per case, so that equal values occur (section 7.3) |
  | rigid row (`..`, `..?R`) | 0 to 2 extra fields of opaque tokens, with names outside the row's lacks set; a shared `..?R` has the same extra fields at every occurrence in a case |

  Negative numbers, more fractions, infinity and bottom come later
  (design draft, section 13.1).
- **Randomness**: a small splitmix64 generator of our own, so that a seed
  replays the same cases on any OCaml version.
- **Cases**: 100 per spec that uses `some`, and one run for a spec that does
  not. The default seed is fixed, so runs are deterministic (section 2);
  `--seed` varies it.
- **A failure** reports the spec's title, the failing `ensure`'s position,
  the case number and the seed, and every value `some` generated, printed
  in Duetto syntax. Shrinking comes later.
- **`duetto-test file.duetto`** type-checks, evaluates the file, runs every
  spec, prints a line per spec, and exits non-zero if one fails.

### Preparation and generation

- Prepare each spec once: identify its `Some_value` entries, determine
  whether it needs 100 cases or one, and collect its type variables, rows
  and display names. Reuse `Spec.row_lacks` to compute each row's forbidden
  field names across **all** its occurrences, including nested types and
  later `some` entries. Anonymous rows already have distinct IDs after
  lowering; each alias expansion has already happened.
- Implement splitmix64 using `Int64` arithmetic and logical shifts, without
  OCaml's `Random`, native-integer overflow, or `Hashtbl.hash`. Use unbiased
  bounded draws for labels and other finite choices. Fix traversal order:
  spec entries, list elements and type fields in their existing list order;
  generated extra fields in a documented name order. Never draw by iterating
  a hash table.
- Propose `0L` as the fixed default seed. Derive a separate random stream
  from the master seed, zero-based spec index and one-based case number
  using documented splitmix64 mixing. Earlier failures and differing case
  lengths therefore do not change another case's inputs. Replay is for the
  same source and generator rules; reordering specs can change their inputs.
- Give the four numeric alternatives equal probability; draw the whole
  number uniformly from 2 through 100. Construct all numbers through `Num`
  with exact values. Choose string and list lengths uniformly from 0 through
  5; fix and document a small alphabet, for example `abc`.
- Each case has a fresh generation context. A type variable gets its own
  opaque namespace, with each occurrence choosing a member uniformly from
  the same three-token pool. This includes occurrences nested in lists or
  records. Distinct type variables and row-field pools have disjoint
  namespaces, allocated by runner-owned state rather than a process global.
- For a row, choose 0 through 2 extra fields once per case. Use valid Duetto
  identifiers such as `extra_0`, `extra_1`, skipping the complete lacks set.
  Memoize its field names and one opaque-token namespace per field.
  **Share the shape and field types, not the sampled field values:** each
  generated record draws its own tokens from those pools. Named rows share
  this descriptor wherever they occur, including all elements of a list;
  unrelated anonymous rows have independent descriptors. Sharing whole row
  values would miss bugs that copy another record's hidden fields.
- Handle uninhabited types explicitly. `Never` and an empty label set have
  no values; a record is inhabited only if all its required fields are.
  A list is always inhabited: `[Never]` and lists of uninhabited records
  generate only `[]`. A required uninhabited `some`, including one hidden by
  an alias, produces a structured generation error naming the spec, binding,
  `some` position and type path. It must not be reported as a passing or
  silently skipped spec. Propose this as a runner error, keeping the type
  checker's existing treatment of `Never`. A function type reaching the
  generator is an internal invariant failure: lowering already rejects it.

### Executing cases

- Require a checked core file, as `Eval.prepare` already does. Prepare the
  evaluator once and call `Eval.file` once for the whole run. Reuse its
  initialized file environment for every spec and case; purity makes this
  safe. Retain the whole environment, not just the exported record.
- At the start of each case, allocate fresh slots for **every** spec local,
  including `Some_value`s, with `Eval.Env.allocate`. Convert the `Let`
  entries to the bindings expected by `Eval.install_lambdas`, then install
  all syntactic lambda locals before executing any entries. This preserves
  recursive helpers and closures over later generated locals.
- Walk the spec's entries in source order. Initialize a `Some_value` by
  generating its value and filling its slot; retain that binding, source
  position and value in an ordered input log. Initialize an ordinary `Let`
  with `Eval.initialize_binding`, which already skips installed lambdas.
  Evaluate an `Ensure` with `Eval.expr` in the same environment.
- An ensure returning `'true` continues. The first `'false` stops that case
  and that spec, retaining the ensure's own position. No later entries are
  evaluated or generated. Report all inputs generated **up to the failure**;
  do not generate later bindings merely to fill the report. An unexpected
  value shape remains an internal invariant failure after checking.
- Stop a failing spec at its first failing case, then continue with the
  next spec. A spec passes only after its full quota succeeds. Return source
  order and exact attempted/completed case counts, including the failing
  attempt. Empty specs and specs without ensures retain the same case-count
  rule; make their behavior explicit in tests.
- Preserve existing `Diagnostic.Error` runtime errors, especially stack
  exhaustion, with spec/case/seed and the inputs already generated. Stop
  that spec and continue to the next. A failure during file initialization
  is a file-level error, before any specs run. Do not catch arbitrary host
  exceptions as test failures. Execution budgets and detection of divergent
  tail recursion remain outside this step.

### Results, reports and the command

- Keep execution separate from formatting and I/O. `Run` returns structured
  spec results with the title and spec position, case quota and attempted
  count, master seed, and either success or the first problem and its input
  log. Distinguish an ensure failure, a generation error and an existing
  runtime diagnostic. The position disambiguates duplicate spec titles.
- Ordinary test failures belong to `Run`'s result type. Do not add a
  `Diagnostic` variant containing `Eval.value`, which would introduce a
  dependency cycle. Existing parse, lowering, checking and evaluator errors
  continue to use `Diagnostic`.
- `Run.Report` formats one summary line per spec and failure details with
  one-based case number, master seed, source positions and named generated
  bindings. Render numbers exactly, strings with Duetto-supported escaping,
  labels with a quote, and lists and complete records recursively. Record
  fields have a deterministic order, including hidden row fields.
- Opaque tokens have **no Duetto source syntax**. Amend the earlier printing
  promise to use Duetto expressions for concrete values and clearly marked
  diagnostic notation for tokens, for example `<?A:1>`. The same token has
  the same spelling throughout a case; different namespaces are distinct,
  including row-field pools. This introduces no language syntax. The seed
  replays cases containing tokens.
- Expose a checked-core entry point (`Run.file`) and a source entry point
  (`Run.source`). The source path parses and lowers once, calls `Check.file`
  on that retained core, combines lowering/checking warnings once, then runs
  it. `Check.source` currently discards the core, so calling it and parsing
  again is unnecessary. Keep `duetto-check`'s interface unchanged.
- Add `bin/test.ml` and the `duetto-test` stanza in `bin/dune`. Support
  `duetto-test [--seed <signed-64-bit-decimal>] [file.duetto]`, with stdin
  when the path is omitted, matching the checker's input convention. Print
  warnings and file-level errors to stderr; print spec reports to stdout.
  Exit 0 when all specs pass, 1 for a failed/error spec or source/file error,
  and 2 for invalid arguments. Handle file-opening errors without an OCaml
  exception backtrace, close opened files, and print the replay seed even
  when the default was used. A file with no specs reports zero specs.

### Sub-steps

Each sub-step is implemented, tested and reviewed before the next starts.

| Sub-step | Content | Tested by |
| --- | --- | --- |
| **10a — complete** | `Run.Random`, spec preparation and `Run.Generator`, including opaque pools, rows and uninhabited types | fixed random vectors; seed replay; every generator-table row; nested and shared variables/rows; complete lacks sets; `Never` cases |
| **10b — complete** | Case execution and structured results, reusing evaluator scope operations | checked passing/failing specs; one versus 100 cases; source order; helper hoisting and captures; fresh case slots; first-failure stopping; continuation to later specs; generation/runtime errors |
| **10c — complete** | `Run.Report`, exact concrete-value rendering and stable token names | exact passing and failing report text; filename/ensure positions; case and seed; complete generated inputs; strings, fractions, hidden fields and token collisions; reproducible output |
| **10d — complete** | `Run.source`, `duetto-test`, Dune integration and documentation | command output and exit statuses; flags, stdin, missing files and diagnostics; warning order; invoice acceptance; full existing suite |

### Sub-step 10a implementation

- Added `lib/run.ml` and its interface. `Run.prepare_spec` retains each
  checked core spec, its source-ordered `some` bindings, its one/100 case
  quota, and variable/row metadata. Row lacks sets come from `Spec.row_lacks`
  and include nested and later occurrences.
- `Run.Random` implements SplitMix64 with `Int64` arithmetic and unbiased
  rejection draws over 63 bits. With finalizer `M` and increment
  `G = 0x9e3779b97f4a7c15`, spec index `i` and case number `c` start at
  `M(M(seed + G * (i + 1)) + G * c)`, with 64-bit wraparound. The default
  seed is `0L`; streams do not consume a shared master generator.
- `Run.Generator` uses the table above, the string alphabet `abc`, and
  source/type/list traversal order. Record fields are generated in their
  type's order, followed by extra fields in ascending numeric suffix order
  (`extra_0`, `extra_1`, ...), skipping the complete lacks set. The stored
  record uses `Eval.Fields`' deterministic lexical order.
- A run-owned namespace allocator separates all three-member opaque pools
  across variables, row fields, cases and specs. Each fresh case lazily
  memoizes row names and field pools, sampling their values separately for
  each record. Context creation samples nothing.
- Required `Never` and empty label sets return structured errors containing
  the spec, resolved binding, `some` location, expanded type and required
  field path. Lists of uninhabited elements return `[]` without random
  draws; nested inhabited lists still vary. Function types are internal
  invariant failures, including inside lists.
- Added 25 focused tests in `test/test_run.ml`, covering fixed random and
  concrete-generation vectors, rejection sampling, signed seeds and replay,
  quotas, aliases, metadata, complete lacks sets, nested pool/row sharing,
  independent anonymous rows, varying hidden values and uninhabited types.
- Validation: `dune exec test/test_run.exe` passes all 25 tests; `dune test`,
  `dune build` and `git diff --check` pass. Case execution follows in 10b.

### Sub-step 10b implementation

- Added `Run.file` for checked core files. It prepares the evaluator and
  initializes the file exactly once, retaining its complete environment
  across specs and cases. Each spec's scope operations are prepared once;
  each case allocates fresh slots for every local and generated binding,
  then installs every syntactic lambda before executing source entries.
- Execution interleaves `Eval.initialize_binding`, generation and
  `Eval.expr` in source order. The first false ensure, generation error or
  runtime diagnostic stops the spec; the next spec still runs. Later
  entries are neither evaluated nor sampled to fill an input log.
- `Run.result` stores the master seed once, including for files with no
  specs, and returns spec results in source order. Each spec result retains
  its core spec (title, position and variable display names), quota,
  attempted/completed case counts and outcome. Attempted cases include an
  unsuccessful attempt; completed cases are those whose entries all
  succeeded. Failures retain their one-based case number, problem and
  ordered input prefix with resolved variables, types, positions and values.
- Ensure failures retain the ensure keyword's location. Generation errors
  retain their structured metadata. Existing `Diagnostic.Error`s during a
  case become runtime problems without losing their diagnostic or earlier
  inputs; file initialization diagnostics propagate before spec execution.
  Internal invariant failures and other host exceptions propagate.
- Added 25 execution/integration tests, bringing the runner suite to 50.
  They cover case quotas and counts, duplicate titles, failure stopping and
  continuation, helper hoisting and recursion, captures and shadowing,
  deterministic replay, uninhabited types, and bounded-stack diagnostics.
  All 13 invoice specs pass with the expected quotas at seeds `0`, `42`
  and `-1`, through the checked-core entry point.
- Validation: the runner suite passes all 50 tests; `dune test`, `dune build`
  and `git diff --check` pass. Reports and `duetto-test` remain for 10c and
  10d.

### Sub-step 10c implementation

- Added the pure `Run.Report.to_string` formatter, plus `value` and `values`
  for generated data. Reports start with `Seed: <signed-64-bit-decimal>`,
  followed by one `PASS`, `FAIL` or `ERROR` summary per spec in source order.
  Summaries include quoted titles and spec positions; passing specs show
  their case counts, and unsuccessful specs show their one-based case/quota
  and completed count. Files without specs print `0 specs` after the seed.
- Failure details retain the failing ensure's position, an uninhabited
  binding's path and expanded type, or the original runtime diagnostic.
  Each generated input is printed in source order with its binding name,
  complete value and `some` position. An empty input prefix prints
  `inputs: none`. The output is newline-terminated and performs no I/O.
- Concrete values use Duetto expressions. Integers print directly; other
  numbers use exact parenthesized division expressions such as `(1 / 3)`.
  This avoids `Num.to_string`'s display-only overlined decimals, infinity
  and bottom. Strings escape quotes, backslashes, newlines and tabs using
  Duetto's supported escapes, preserving other permitted characters and
  Unicode. Lists and complete records render recursively; record fields,
  including hidden fields, use lexical order.
- Opaque tokens remain diagnostic notation, with one-based pool members.
  Source types name pools as `<?A:1>`, `<?R.extra_0:1>` or, for anonymous
  rows, `<?row1.extra_0:1>`. Names are shared across the failing case's input
  log and reset for the next spec. Standalone `value`/`values` calls use
  generic `<?opaque1:1>` names in first-occurrence order. Distinct pools
  remain distinct even when their member numbers match; raw namespace
  numbers and process-global state never affect the text.
- Added 19 tests, bringing the runner suite to 69. Full snapshots cover
  passing specs, ensure failures, generation/runtime errors and opaque
  inputs. Focused tests cover skipped inputs, signed seeds, quoted titles,
  nested pools, namespace renaming, complete hidden fields and replay.
  Concrete values also round-trip through parsing, checking and evaluation,
  including fractions, large numbers, strings and nested records/lists.
- Validation: the runner suite passes all 69 tests; `dune test`, `dune build`
  and `git diff --check` pass. `Run.source` and `duetto-test` remain for 10d.

### Sub-step 10d implementation

- Added `Run.source`: parse and lower once, retain the core through
  `Check.file`, combine lowering/checking warnings once, then call
  `Run.file`. It returns `{ run; warnings }`. The optional `on_warnings`
  callback receives the ordered warnings after successful checking and
  before file initialization, allowing the command to display them even
  when initialization fails. Source/file diagnostics retain their existing
  exception behavior; the default callback performs no I/O.
- Added `bin/test.ml` and the public `duetto-test` Dune executable. It reads
  a path or stdin, retains filenames in diagnostics and reports, accepts
  one optional signed 64-bit decimal seed, and always prints the effective
  seed with spec reports. Seeds allow an optional sign and reject other
  numeric notations or overflow. Options can precede or follow the path;
  `--` ends option parsing. Duplicate seeds and extra paths are usage errors.
- Reports go to stdout; warnings and source/file errors go to stderr.
  Exit codes are 0 for all passing specs (including zero specs), 1 for
  unsuccessful specs or source/file errors, and 2 for invalid arguments.
  Opened files close on success or error; file I/O errors produce ordinary
  diagnostics without an OCaml exception backtrace.
- Added four source-pipeline tests, bringing the runner suite to 73, and
  15 subprocess tests in `test/test_run_cli.ml`. Coverage includes reports
  and exit codes, seed boundaries and invalid syntax, replay, stdin and
  file paths, warning order, source diagnostics, generation/runtime errors,
  file initialization errors, missing files and no specs. The library's
  invoice test now uses `Run.source` at seeds `0`, `42` and `-1`, checking
  all 13 specs and their one/100 case quotas. The command suite also checks
  every invoice spec at the default seed.
- Updated the README with command usage, report behavior, exit codes and
  deferred work. Validation: `dune test`, `dune build`, `git diff --check`
  and `dune exec duetto-test -- examples/invoice.duetto` pass. All 13 invoice
  specs pass from the command. Step 10 is complete; shrinking, recipes,
  function generation, `every`, preconditions/discards and broader numeric
  domains remain deferred.

### Tests and completion

- Add `test/test_run.ml`, passing behavioral sources through `Check.file`
  before execution, as the evaluator suite does. Test random vectors and
  generator contracts directly; use fixed seeds to exercise empty/nonempty
  lists, token equality/inequality and rows with 0, 1 and 2 extra fields,
  without probabilistic assertions that can occasionally fail.
- Test row sharing both between separate `some`s and within lists/nested
  records. Include a later occurrence that enlarges a shared row's lacks
  set, independent anonymous rows, separate namespaces for distinct type
  variables, and hidden field values that vary despite a shared row shape.
- Cover failures before any generation, after several generated inputs,
  and before a later unexecuted `some`. Verify that replay reproduces the
  same failure and input log, and that stopping an earlier spec does not
  change a later spec's random inputs. Test source shadowing by resolved ID.
- Cover `some(Never)`, a required record field of `Never`, `[Never]`, lists
  of uninhabited records and nested inhabited lists. Generation errors count
  as unsuccessful runs. Cover stack diagnostics using the evaluator suite's
  bounded-stack approach, without hanging tests on divergent programs.
- Add command-level tests for success, ensure failure, invalid seed/usage,
  parse/lowering/checking errors, warnings, runtime/generation errors, stdin,
  no specs and missing files. Keep a small number of full-output snapshots
  and focused assertions for the rest.
- Parse, lower and check `examples/invoice.duetto`, initialize it once,
  then run **every** spec at the fixed default seed. Verify every result
  passes and the expected one/100 case counts. Repeat selected explicit
  seeds in the library tests to cover replay and generated row variation.
- Keep arithmetic semantics in `test_num.ml`; runner tests concern generated
  domains and integration. Run `dune test`, `dune build`, `git diff --check`
  and `dune exec duetto-test -- examples/invoice.duetto` for completion.
  Update the README and this plan with implementation and validation results
  as each sub-step completes. Shrinking, recipes, function generation,
  `every`, preconditions/discards and broader numeric domains remain later
  work.


---

### Decisions confirmed for steps 8 to 10

1. **The initialization-order check runs right after lowering**, with the
   chain message of section 3.5, and covers spec bodies too.
2. **A lambda's identity is its source position.**
3. **The generator table above**, including 0 to 2 extra token fields for
   open rows.
4. **Determinism**: our own splitmix64, a fixed default seed, and
   `--seed`.
5. **Case counts**: 100 for a spec with `some`, one run otherwise.
6. **A separate `duetto-test` executable**; `duetto-check` is unchanged.
7. **Shrinking is deferred.**
8. **Dependency analysis is shared** in `lib/dependency.ml`, with step 8
   refactored to consume it before the evaluator uses it for captures.
9. **Numeric semantics remain tested in `test_num.ml`.** Evaluator tests
   cover primitive dispatch and application rather than repeating them.

---

## Step 11: recipe catalogue and law specs

**Implemented through 11f.** Value-plus-provenance storage, deduplication by concrete
type and value equality, admission per successful instantiation, and minimum
depth across successful origins are confirmed, as are snapshot rounds and
batch commits. Recipe enumeration, case quotas and the inconclusive outcome
for incompatible law subjects are also confirmed. The architecture and CLI
policies below are confirmed and implemented. The
language contract comes from `doc/SPEC.md`, sections 7.3 to 7.6 and 10;
this plan must not silently change those rules.

**Goal:** passing specs contribute production implementations to a catalogue;
other specs draw those implementations; generic laws automatically exercise
every admitted implementation to which they apply. Reports connect each
failure to its inputs, producer and recipe dependencies, and distinguish a
completed passing run from one that could not exercise all its obligations.

### Confirmed catalogue decisions

- A recipe stores an immutable `Eval.value`, its concrete type, and
  construction provenance. Draws reuse that value. Purity makes this
  equivalent to reconstruction from the same inputs, while avoiding a
  second interpreter for construction recipes.
- Provenance identifies the producer spec and binding, concrete
  instantiation, case, generated inputs and recipe dependencies. The run
  retains its seed. A full replay reconstructs the values through their
  producers; drawing an admitted value does not rerun its producer.
- Closures retain the evaluator's lambda-site and capture identity. Recipe
  storage does not introduce a new equality for Duetto functions.
- Deduplicate by concrete structural type and Duetto value equality,
  retaining multiple successful construction origins on one entry. Alias
  names do not distinguish types; different compatible concrete types
  remain separate typed entries. Distinct lambda sites remain distinct
  even when the functions happen to compute the same result.
- Construction paths are tested by producer specs. Consumers and laws
  exercise the resulting distinct typed values; an additional origin does
  not multiply their instantiations or obligations. Drawing and rebinding
  the same typed value can add an origin without adding a catalogue entry.
  Implement canonical type comparison and stable recipe IDs consistently
  with this rule; printed values and host pointer identity are insufficient.
- A producer instantiation is one spec with one compatible assignment of
  recipe inputs and anchored types. Stage its candidate values and origins
  until all its cases pass, then admit eligible candidates within the depth
  limit. A failure or error discards the whole staged batch, including
  candidates from earlier passing cases. A different instantiation may
  still pass and contribute recipes. Failed instantiations fail the overall
  run without retracting earlier admissions; admission does not wait for
  all possible future instantiations of the source spec.
- Catalogue depth is the minimum depth across successful construction
  origins. Keep each origin's actual dependencies. A construction has
  depth zero if its case drew no recipes, otherwise one plus the deepest
  input recipe. Drawing and rebinding the same typed value through a
  deeper path cannot increase its catalogue depth. A shallower origin can
  enable further admissions within the limit, so fixed-point detection
  must account for depth improvements as well as new entries. Neither a
  new origin nor a depth improvement changes the entry's identity or
  creates additional law obligations for it.
- Each round reads a fixed catalogue snapshot. Run one case batch for
  each previously unexecuted compatible instantiation, in deterministic
  order, then commit successful batches at the round's end. Newly admitted
  recipes become available to draws in the next round. Completed
  instantiations retain their results; new recipes enable new combinations,
  while another origin for an existing typed value only adds provenance.
- An instantiation's random stream is determined by the run seed and its
  identity. Discovering additional combinations does not change its inputs.
  No shared generator is consumed by earlier instantiations.
- Enumerate all compatible recipe entries and combinations, holding the
  chosen recipe inputs fixed throughout their instantiation's batch. After
  anchored substitution, use a quota of 100 cases if any `some` synthesizes
  values (including opaque tokens); otherwise run one case. Stop the batch
  at its first failure or error. This preserves recipe-free step 10 quotas.
- For `some(Ordering(?A))`, 100 distinct entries at each of `Num`, `String`
  and `MyType` mean 300 instantiations, not three or a sample of 100. Without
  synthesized inputs these execute 300 cases; with `n = some(Num)` they
  execute up to 30,000 cases. `every` enumerates law subjects in the same
  way. Type arguments within a recipe request do not generate values.
- Retain every distinct eligible typed value from a successful producer
  batch, subject to the depth limit. The case quota does not impose a cap
  on catalogue entries. Reconstructing retained values to save memory is a
  possible transparent optimization, not part of this step's semantics.
- A law with candidates for each marked interface but no compatible
  subject combination is inconclusive, not vacuous. For example,
  `Ordering(Num)` and `Eq(String)` cannot exercise a law relating
  `Ordering(A)` and `Eq(A)`. The report must identify the law, available
  concrete subject types and unmatched shared type argument. Such a law
  prevents an overall pass; an actual failure elsewhere still takes
  precedence over inconclusive in the run outcome.

### Existing requirements

- Only named spec bindings with a concrete function-carrying type are
  candidates. Their reachable behavior must come entirely from production
  code. A spec-built container of production functions is eligible; a
  production closure capturing a spec-written function is a fixture.
  Opaque values anywhere in the reachable value exclude admission.
- Function-carrying `some(T)` draws a whole catalogued value. It never
  synthesizes data fields independently of the function fields. Variables
  anchored by recipe draws become concrete throughout the instantiation;
  unanchored variables keep their existing opaque-token behavior. Static
  extraction still treats both kinds as rigid.
- Recipe compatibility and law applicability use structural typing,
  including label-set and `Never` compatibility. Alias spelling and exact
  type equality are not sufficient matching rules.
- Law-title marks resolve to aliases, and each has exactly one matching
  `every` subject. Multiple subjects exercise compatible combinations.
  Laws do not gate admission, and consumer caps cannot limit law coverage.
- Admission proceeds in rounds, bounded by recipe depth. A final law pass
  admits nothing. Missing consumer executions or outstanding non-vacuous
  law obligations prevent a passing outcome; vacuous user laws warn.
- Struct unions, compilation, modules, doubles, handlers, second-class
  values, shrinking and preconditions are separate work. The first example
  must use the currently implemented production language.

### Proposed architecture

Keep the evaluator responsible for evaluating values. **11a is implemented:**
`Check.result.specs` retains immutable binding types from re-checking against
the selected signatures, expanded requests, law subjects and anchored
type/row IDs. `Spec_type` preserves unresolved variables, label bounds and
row lacks constraints without retaining inference cells. Do not infer
function types by inspecting runtime closures.

Lowering now preserves resolved law marks alongside the display title and
validates alias/subject correspondence. Function-carrying `some` and `every`
are accepted for checking. The temporary execution gate introduced in 11a
was removed in 11f after complete catalogue scheduling and coverage landed.

**11b is implemented in a dedicated `Recipe` module.** It stores immutable
values with canonical concrete types, stable catalogue IDs and structured
construction origins. Eligibility traverses containers and designated
closure captures, rejecting spec lambdas and opaque values. `Eval.prepare`
records production lambda sites without changing function equality.

A batch records complete passing cases; only a batch that meets its entire
quota can be committed. Failure discards all staged candidates. Commits
return persistent catalogue snapshots, deduplicate by concrete type and
`Eval.equal`, and retain distinct origins without replacing stored values.
Recommitting the same origins is idempotent. Origin metadata includes the
producer, binding, concrete type/row assignments, case, generated inputs
and recipe dependencies, including a draw that rebinds an existing entry.

The storage API takes instantiated types from its caller. Converting checked
types and finding compatible substitutions belongs to 11c; it does not
guess types from runtime values. Matching and admission live in `Recipe`;
scheduling, case execution and reporting stay in `Run`. Complete source
execution is available through `Run.source`; 11f promotes the catalogue
runner to the primary API and removes the separate recipe-free runner.

**11c is implemented (confirmed design below).** Matching and concrete
instantiation live in `Recipe`. Its temporary source gate was removed in 11f.

1. **Compatibility.** An entry of concrete type E serves a request of type
   T when their structures agree, with records exact unless T has a row
   variable. At a concrete label set of T, a positive position requires
   E ⊆ T and a negative one T ⊆ E. `Never` in E at a positive position, or
   in T at a negative one, matches anything. Variables and rows bind
   **exactly**: `A` binds to E's subterm, `R` to E's leftover fields, which
   must avoid `R`'s lacks set; every occurrence in the combination must
   agree. This is the consistency rule of extraction's `U ⊑ σ`. So
   `('a|'b) -> 'a` does not serve `(A) -> A`.
2. **Binding types.** A checked binding type is instantiated
   polarity-aware: a label variable denotes its lower bound at positive
   positions and its upper bound at negative ones (the lower bound when the
   upper is unbounded). Empty-list variables become `Never`, as in usage
   freezing. Opaque variables and rows, and other unresolved variables and
   rows, stay variables, so the binding is not concrete.
3. **Draws created by substitution.** A request is drawn whenever its
   type, under the substitution so far, carries a function. A plain
   `some(A)` with `A := (Num) -> Num` is therefore drawn, and any variable
   it binds is anchored by that draw. Every variable of a drawn request must
   end up bound.
4. **Nothing to generate.** A combination whose substitution makes a
   generated `some` uninhabited (`A := Never`, an empty label set, or one
   in a required field) is incompatible, not a generation error. A `some`
   that is uninhabited in the source keeps its step 10 generation error.
5. **Enumeration.** Draws are made in source order of the requests that
   need one, entries in catalogue ID order, lexicographically, pruning a
   partial substitution as soon as it conflicts. Requests range
   independently, so one entry can fill two requests.

`Recipe.plan` returns every compatible combination with its
instantiation, the substituted types of the generated `some`s and its case
quota; or, if there is none, whether a request has no candidate on its own
or every request has candidates but no combination is compatible. In the
latter case it lists the obstacles that rejected combinations met, beyond
conflicts between entries: a draw created by substitution that no entry
fills (a missing recipe), a generated `some` left uninhabited, or an entry
that does not determine its request's variables.
`Recipe.binding_type` instantiates a checked binding type for
`pass_case`. `begin_batch` validates its instantiation with the same
matcher. Grounding, which relates producer types that still contain rigid
variables to requests, is the separate conservative relation in 11d.

**11d is implemented (conservative grounding selected).**

- `Recipe.Grounding.analyze` builds a finite graph of potential named
  constructions and recipe requirements. Structural compatibility respects
  label/`Never` polarity and row lacks, but deliberately forgets repeated
  variable equalities and correlations between a producer's inputs and
  outputs. A least fixed point finds potentially reachable specs; blocked
  requirements retain their producer links, and ungrounded strongly
  connected components identify cycles without a base case. Direct draw
  bindings are not construction roots. Unanchored/unresolved binding types
  cannot seed concrete entries; possible anchoring through requests that
  become draws is included.
- Potential reachability is not proof of an executable instantiation or
  an eligible value. For example, a base `(Num) -> Num` and a transformer
  `(A) -> A` to `([A]) -> [A]` may leave a consumer of
  `([String]) -> [String]` statically unresolved. Concrete matching and
  runtime outcomes handle this. Grounding never uses the depth limit or
  bounded execution as an impossibility proof. Its structured facts retain
  law subjects; 11e's complete runner applies preparation diagnostics and
  runtime law outcomes to these facts.
- `Recipe.admit` commits successful candidates within an explicit depth
  limit, computes minimum depths across origins and propagates decreases
  through admitted dependencies. It returns deferred candidates for later
  reconsideration. An additional origin of an existing typed value is kept
  even if that origin exceeds the limit; it creates no new entry. Actual
  dependencies, including self-references after deduplication, remain intact.
  Old snapshots remain unchanged. `commit` retains its convenience API for
  admission without a practical depth bound.
- `Run.Rounds.file` is the scheduling kernel over a checked core file and
  its final metadata. It initializes the file once, runs laws first and
  otherwise uses source/plan order, holds one snapshot for the whole round,
  and remembers completed instantiations, including failures. Each batch
  holds its draws fixed and uses the one/100 quota after substitution. A
  failure discards the whole batch; independent successes still contribute.
  Deferred successful candidates are reconsidered without running their
  cases again. Admission stops when neither entries nor lower depths change.
- Streams use the master seed, spec index, canonical concrete type/row
  assignments, binding/recipe IDs and case number, via a tagged,
  length-delimited traversal and the existing deterministic mixer. Round
  numbers and queue ranks do not enter the key. IDs belong to one catalogue
  lineage; replay of the same source, seed and limit reconstructs that
  lineage. Empty instantiations preserve step 10's streams exactly.
- The kernel returns catalogue snapshots, executions, admission changes,
  deferred candidates and grounding facts, **not an overall passing test
  result**. The kernel requires a nonnegative `max_depth`; the complete
  runner and CLI added in 11f default it to 3.

Validation: 27 new tests cover grounding gaps/cycles and conservative
polymorphism, rows, snapshots, complete combinations, failed batches,
eligibility, depth boundaries/decreases/deferred admission, law priority,
substitution-created draws, opaque inputs and replay. Existing runner streams
and reports are checked for compatibility. `dune test`, `dune build`,
`git diff --check` and the invoice CLI example pass.

**11e is implemented (vacuity rule confirmed).**

- A law is **vacuous only when all its marked subject sets are empty**.
  It warns that it checked nothing and does not prevent a pass. If any
  subject exists, missing partners or auxiliary recipes make its unfinished
  obligations inconclusive. This includes `Ordering(Num)` with no `Eq`,
  as well as `Ordering(Num)` with only `Eq(String)`. A successful compatible
  subset cannot hide other subjects that remain unchecked. This decision is
  recorded here without rewriting `doc/SPEC.md` in this sub-step.
- `Recipe.candidates` finds individually applicable subjects using the
  existing matcher. `subject_combinations` enumerates compatible tuples of
  marked subjects independently of auxiliaries. Variables skipped by a
  positive `Never` are retained for later anchoring. `Recipe.plan ~fixed`
  then finds all complete instantiations of each tuple, or retains why none
  exists. Source-order matching and the 11c compatibility rules are unchanged.
- Complete structured execution, originally `Run.Catalogue.file` and
  `.source`, is now the primary `Run.file` / `Run.source` API (11f).
  They run admission rounds, finish outstanding laws against the final
  snapshot without staging or admitting values, then assess coverage.
  Successful and failed completed instantiations are never repeated.
  The initialized evaluator and namespace allocator are reused throughout.
  The `final_pass` kernel also supports an existing initialized context.
- Each law retains its candidate sets, subject tuples, complete plans and
  executions, unmatched subjects and vacuity status. A tuple without usable
  auxiliaries remains an obligation. Aliases do not distinguish applicability;
  narrower label results are included. Nested interface values are not
  discovered by projection. Additional origins and depth-blocked candidates
  create no additional obligations.
- Spec and run outcomes are `Pass`, `Fail` or `Inconclusive`. An actual
  execution failure takes precedence over coverage gaps; the gaps remain
  available in the result. Unexecuted ordinary specs prevent a pass.
  Consumers retain links to drawn entries whose laws remain unchecked,
  while keeping their own execution outcome separate. Law failures never
  retract recipes or independent successful batches.
- The complete runner raises `Ungrounded_recipe` for proven grounding gaps
  in **ordinary specs**, before file initialization. Law grounding gaps stay
  in the structured admission data and are assessed from actual subjects
  after admission, including missing auxiliary recipes. This keeps such laws
  inconclusive or vacuous under the confirmed rule, rather than rejecting
  them before those subject sets exist. Conservative uncertainty still goes
  to runtime; `Check.file` remains the type/initialization-order checker.
- `Diagnostic.Vacuous_law` supplies the runtime warning. The new source API
  returns lowering/checking warnings followed by vacuity warnings. Depth
  was explicit in 11e; 11f adds the shared default, reports and CLI statuses.

Validation: 30 new catalogue execution tests and one additional matching
test cover full and partial coverage, missing partners and auxiliaries,
vacuity, aliases, label subtyping, generation gaps, precedence, consumer
assumptions, preparation errors, depth boundaries, final-pass non-admission
and replay. `dune test`, `dune build`, `git diff --check` and the invoice CLI
example pass.

**11f is implemented (API and CLI policies confirmed).**

- `Run.file` and `Run.source` use complete catalogue execution. The separate
  recipe-free runner and the `Run.Catalogue` wrapper are removed; batch
  results are `Run.batch_result`, distinct from complete spec/run outcomes.
  `Run.file` takes the core and its final `Check.file` spec metadata;
  `Run.source` parses, lowers and checks once. There is no compatibility API.
- `Run.Report` consumes the structured result. Failed laws precede
  consumers; each recipe groups its producer bindings, cases, construction
  inputs, concrete assignments, dependency IDs and consuming executions.
  Shared failing values and mixed pass/fail instantiations are identified.
  Graph edges are printed as IDs, so self-rebinding origins cannot recurse.
  Origins sharing a producer/binding/instantiation are summarized with the
  first case's inputs and the number of additional cases; every origin
  remains in the catalogue independently of formatting.
- Incomplete reports retain subject types, shared type/row arguments,
  unmatched subjects, unavailable auxiliaries, substitution-created draws,
  uninhabited inputs and unchecked-consumer assumptions. Vacuous laws say
  they checked nothing. Failed batches, ineligible fixtures/opaque captures
  and depth-deferred constructions are reported separately. Rounds retain
  the first exclusion per function-carrying binding and reason, with its
  case and type; `Recipe.constructions` exposes deferred origins for reports.
- The CLI and complete library runner default `max_depth` to **3**, with
  `--max-depth` accepting a nonnegative decimal integer. Exit codes are
  **0** pass, **1** failure/error, **2** invalid arguments and **3**
  inconclusive. Failure retains precedence over coverage gaps. Each flag
  may appear once; invalid arguments are rejected before opening input.
- Reports print the seed and, for recipe runs, depth and replay flags.
  Replay requires the same source, seed and depth; IDs belong to that
  catalogue lineage. Recipe-free reports, generator vectors and invoice
  quotas are unchanged. Checking warnings are delivered before initialization;
  runtime warnings follow once after execution.
- `examples/ordering.duetto` is the complete acceptance example. Two
  production implementations pass their construction examples, but one
  violates a generic reflexivity law and a consumer check. Reports link
  both failures to its producer case. Changing its marked branch makes the
  run pass. Tests also distinguish absent/failed producers, ungrounded
  cycles, fixtures, incomplete coverage and vacuous laws.

Validation: 17 report tests and expanded CLI tests cover provenance,
replay, all outcomes, depth configuration, warning delivery and the complete
acceptance example. The full suite, `dune build`, `git diff --check` and
invoice execution pass. Building a UI or event-stream API remains separate
work; provenance is retained independently of the text report.

### Confirmed CLI policy (11f)

Depth defaults to 3 and is configurable with `--max-depth`. Inconclusive
runs exit 3; invalid arguments remain exit 2. Consumer caps remain deferred;
any later cap must preserve complete law obligations.

### Scheduling implementation details (implemented in 11d)

- Track completed instantiations explicitly. Depth bounds alone do not
  prevent repeatedly executing the same work. Use deterministic execution
  and commit ordering, with laws scheduled early as in section 10.8.
- Define stable instantiation keys and their seed derivation, keeping
  recipe-free step 10 streams unchanged. Neither round number nor a
  mutable position in the pending-work queue should select a stream.
- Specify how retained results of successful batches allow reconsidering
  depth-blocked candidates when an input's depth improves, without rerunning
  completed instantiations. Preserve actual construction dependencies even
  if value deduplication creates self-references between catalogue IDs.

### Proposed sub-steps

These are implementation boundaries for review, not permission to enable
partial source semantics or report incomplete law coverage as a pass.

| Sub-step | Content | Tested by |
| --- | --- | --- |
| 11a — done | Checked spec metadata: final binding types, resolved law marks and subjects, recipe requests and anchored variables | binding types after signature re-checking; immutable snapshots and shared IDs; alias/mark validation; static rigidity; execution gate; existing checker behavior |
| 11b — done | Catalogue values, production eligibility, typed identity, provenance and staged admission | production/spec closures and transitive captures; nested containers; opaque exclusion; canonical types; duplicate origins; 100 distinct values; failed/incomplete batches; persistent snapshots and rebinding |
| 11c — done | Structural recipe compatibility and concrete instantiation | label and `Never` inclusion; variance; shared type/row substitutions and lacks constraints; whole-value draws; all recipe entries and compatible combinations; opaque versus anchored inputs; one/100 case quotas after substitution |
| 11d — done | Conservative grounding and deterministic snapshot rounds with batch commits and depth limits | missing producers; grounded and ungrounded cycles; snapshot isolation; new recipes of an existing type; no duplicate work; minimum depth across origins; shallower origins unlock admissions; depth-boundary behavior; stable streams and replay |
| 11e — done | Complete law obligations and structured pass/fail/inconclusive results | all subjects and compatible combinations; incompatible subject combinations are inconclusive; structural aliases; narrower result types; failed laws do not revoke recipes; vacuity only with no subjects at all; final pass admits nothing |
| 11f — done | Provenance-aware reports, CLI integration, examples and documentation | producer-to-consumer failure links; replay information; outcome exit codes; complete acceptance example; existing invoice and full suite |

### First complete acceptance example

Use an interface supported by the existing core, such as an `Ordering` over
a small label set. Bind two implementations made entirely from production
functions in passing producer specs; observe all declared result labels as
required by signature extraction. A consumer draws from the catalogue, and
a generic law uses `every` with anchored inputs.

One implementation should pass its construction examples but violate a law.
The run must fail that law, identify its producer and case, and retain links
to consumers that used it. Correcting the implementation must make the run
pass. Additional cases must distinguish an absent producer, a producer
that failed, an ungrounded cycle, an ineligible fixture and a vacuous law.
Existing recipe-free examples and deterministic generation must keep their
current results.
