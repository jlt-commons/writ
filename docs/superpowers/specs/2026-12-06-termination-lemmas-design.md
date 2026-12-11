# Termination lemmas through proof namespaces

## Intent

`ann :decreases` currently proves recursive termination with certified linear
integer arithmetic. That is useful but cannot express measures such as a
collection's length or a nonlinear expression whose decrease needs an ordinary
inductive proof. This change adds `decreases-via`: the spec keeps the measure,
while its proof namespace supplies the lemmas and search hints needed to prove
each recursive call's termination obligation.

The intended user is an agent or person writing a human-readable contract first.
An unsupported arithmetic expression must no longer be an automatic dead end,
but deferring arithmetic must never turn termination into a test-only or
optional check.

## Scope chosen with the user

The first increment covers self-calls and a tail `recur` that rebinds the
function's own parameters. `loop-spec` obligations are not included; combining
`decreases-via` with a `loop-spec` on the same function is rejected with a clear
message. Mutual recursion and named local functions remain unsupported, as they
are for explicit measures today.

## Goals

- Allow measures outside the linear solver fragment, including nonlinear and
  collection expressions that the ordinary law prover understands.
- Generate one explicit proposition for every self-call or function-tail
  `recur`, under that call's path conditions and the caller's `:requires`.
- Prove every generated proposition with the ordinary prover and lemmas/hints
  from the proof namespace.
- Preserve the lexicographic meaning of `:decreases`, including nonnegativity
  of the decreasing component.
- Keep next-entry `:requires` and `Nat` preservation mandatory, so neither a
  false callee precondition nor a negative `Nat` argument can make termination
  vacuous.
- Use ordinary replayable law traces in caches and bundles; no new trusted
  certificate kind is needed.
- Fail with the function, call, measure, and unproved obligation when no proof
  is found. `:prove false`, `:require :tested`, runtime tests, or a missing
  proof namespace cannot downgrade this requirement.
- Leave existing linear `:decreases` and structural descent unchanged when no
  `decreases-via` declaration is present.

## Non-goals and anti-goals

- No `loop-spec` deferral, mutual recursion, local-function measures, or new
  annotations in implementation namespaces.
- No runtime sampling as termination evidence.
- No accepting a declaration whose generated obligations disappeared or whose
  proposition no longer matches the call site.
- No assumption that a named lemma is true merely because it appears in
  `decreases-via`; proof-namespace lemmas retain their existing requirement to
  be proved before they are cited.
- No silent fallback to structural descent or the linear solver after a
  `decreases-via` proof fails.

## Approaches

### Generated obligations plus proof-namespace hints (chosen)

Generate per-call laws and attach proof hints from the proof namespace. This
preserves the contract/proof split, avoids duplicating guards in handwritten
propositions, and uses the existing law evidence and bundle machinery. The
cost is a trusted AST-to-proposition path and a later proof stage for static
termination.

### A universal handwritten lemma for every call

Authors would write the complete proposition for each call path and writ would
match it to the code. This is straightforward to prove but duplicates branch
conditions and call arguments, making routine source changes brittle. Rejected.

### Proof scripts in `ann`

Keeping proof instructions beside the measure avoids a new proof-namespace
form, but mixes evidence into the public contract and makes lemma reuse and
reporting less uniform. Rejected.

## Spec and proof surface

The contract remains unchanged:

```clojure
(ann walk [Nat -> Nat]
  {:requires (fn [n] (<= 0 n))
   :decreases [(remaining n)]})
```

The proof namespace declares how its generated laws are proved:

```clojure
(proof-of my.walk-spec)

(lemma remaining-step
  (forall [n Nat]
    (=> (< 1 n)
        (and (<= 0 (remaining (step n)))
             (< (remaining (step n)) (remaining n))))))

(decreases-via walk {:use [remaining-step] :induct n})
```

`decreases-via` takes a simple target function name and a hint map with the
same keys and validation as `hint`: `:use`, `:induct`, `:vary`, `:strategy`,
and `:fuel`. Every key is optional; an empty map requests an unaided proof.
The declaration is registered in `writ.spec/proofs` with the proof namespace's
lemmas and hints.

A declaration without `ann :decreases`, a declaration for an unknown function,
a duplicate declaration, or a function with no generated self-call obligation
is an error. A function with a declaration but no proof namespace entry is also
an error. Existing measures without a declaration keep the current certified
linear solver path.

## Generated obligations

For function `f`, generate laws named `f:decreases:1`, `f:decreases:2`, and so
on in deterministic lowered-AST walk order. Each law record includes the
function, ordinal, original call or `recur`, measure, and an explanation for
diagnostics. The ordinal is evidence identity, not a source-location claim;
adding or reordering calls changes the evidence and its content hash.

For a call with actual arguments `a...`, parameter vector `x...`, measures
`m...`, and path predicates `p...`, the proposition is universally quantified
over `f`'s parameters and has this meaning:

```clojure
(forall [x T ...]
  (=> (and p... (requires x...))
      (or
        (and (<= 0 m0[a.../x...])
             (< m0[a.../x...] m0))
        (and (= m0[a.../x...] m0)
             (<= 0 m1[a.../x...])
             (< m1[a.../x...] m1))
        ...)))
```

A single-component measure omits the `or`; an empty path and no `:requires`
omit the implication. The actual argument substitution is simultaneous and
uses fresh symbols, not predictable temporary names. Positional contract names
are handled as they are for `:requires` and `:ensures`.

Lowered references retain lexical identity until the proposition is qualified
for the spec and target. A small trusted AST-to-form renderer supports the
nodes needed by measures, actual arguments, and arithmetic path predicates:
literals, refs, calls, `if`, `let`, `do`, collections, `case`, and function
calls. Unsupported nodes fail with the exact node and function rather than
being omitted. Every collected obligation participates in the later proof;
none is dropped because arithmetic translation fails.

### Required companion checks

Next-entry `:requires` and `Nat` preservation remain independent obligations.
Where their existing linear solver translation applies, it runs and replays
certificates as today. If a companion obligation itself needs the ordinary
prover, generate a sibling proof-required law with the same path and call
identity; never skip it merely because the measure is deferred.

These checks are conjunctive requirements, not alternative evidence: every
companion and every lexicographic decrease law must pass before the function is
accepted.

## Checking and proof flow

1. `proof-entry` loads and validates `decreases-via` declarations before static
   checking.
2. `annotate-defn` carries the measure and declaration mode into
   `writ.check/check-defn` as checker-internal metadata.
3. The termination walker collects each self-call/function-tail `recur`
   obligation and its exact path instead of calling `measure/check!` for the
   measure decrease. It still performs arity, tail-position, ordering, type,
   and other static checks.
4. `static-check` returns the obligations as structured data. A function is
   not finally accepted at this point; the base report records that its
   termination is deferred to required laws.
5. `check*` appends those laws before runtime testing and `prove-laws`, marks
   them `:guard-law true` so they need not call the target behaviorally, marks
   them `:require :proved`, and excludes them from impostor adequacy. Their
   proof hints come from the function's `decreases-via` declaration.
6. Runtime law tests still evaluate generated propositions where possible as
   an additional consistency check, but only an ordinary replayable proof can
   discharge them. Failed tests remain failures even if the prover disagrees.
   Generated termination laws are exempt from the ordinary
   hypothesis-witness requirement: an unreachable recursive branch is still
   terminating, and a rare path does not invalidate a general proof. This
   exemption does not tolerate a concrete test counterexample.
7. `require-evidence` marks every unproved generated law `:unproved`, causing
   the report to fail even with `{:prove false}` or a global
   `{:require :tested}` setting.

No special bundle format is needed. Generated laws enter `::proof-evidence`
with the same propositions, definitions, proof traces, and assumption closure
as other laws. Bundle replay re-runs only those traces in replay-only mode.
The generated law set is derived from the same target source hashes recorded
in the report, so stale or missing termination evidence invalidates the record
rather than passing silently.

## Diagnostics

An unproved law report names the function, call, original and substituted
measure, and failed proof obligation, followed by the ordinary prover's stuck
or counterexample detail. Representative text:

```text
law `walk:decreases:1` is unproved: recursive call (walk (step n))
  must decrease [(remaining n)] to [(remaining (step n))]
  under (< 1 n) and (<= 0 n)
  add or prove a termination lemma, then name it in `decreases-via walk`
```

Malformed declarations identify the unknown option, function, or missing
measure. Unsupported AST rendering identifies the exact form. Combining
`decreases-via` with `loop-spec` names both features and says that loop
termination lemmas are not supported in this increment. Proof failure never
falls back to a weaker checker or a warning.

## Verification

Add focused tests for:

- a nonlinear measure proved by a proof-namespace lemma;
- a collection measure proved by induction;
- multiple self-calls receiving distinct stable law identities and every one
  being required;
- lexicographic later-component decrease and nonnegativity;
- function-tail `recur` as well as named self-calls;
- path polarity in both branches and caller `:requires` appearing in the law;
- a false next-entry `:requires` and a negative next `Nat` argument rejected;
- a false or unproved named lemma, and an unknown lemma name, rejected;
- no proof namespace, `{:prove false}`, and global `{:require :tested}` never
  weakening a generated obligation;
- malformed declarations, unknown functions, absent measures, functions with
  no self-calls, and `loop-spec` combinations;
- unsupported measure syntax no longer failing when a valid ordinary proof
  exists, while unsupported AST nodes still fail closed;
- proof-cache replay, bundle replay, tampered traces, and assumptions-used
  closure for generated laws;
- existing linear measure and structural-descent suites unchanged.

Use the persistent Jolt nREPL for focused development. Run the loop,
measure, proof, bundle, trusted-base, and full project suites, cold-load every
changed namespace, and run `git diff --check`. Preserve the known unrelated
`.toUpperCase` scan-diagnostic baseline failure.

Request an independent review of substitution capture, path completeness,
proof downgrade paths, evidence replay, and whether every collected call is
required. Merge locally only after review and user acceptance; do not push
without separate authority.

## Builder decisions

- Ordinary law propositions and traces are the evidence format; no new solver
  or external proof engine is introduced.
- Generated termination laws are proof-required regardless of the spec's
  default evidence level.
- Proof-namespace hints steer search only; they never bypass proof replay.
  `:use` remains a whitelist: a listed lemma need not be used by every
  generated law, or by any successful proof, because different call sites can
  legitimately need different subsets.
- Generated termination implications do not require hypothesis witnesses;
  unreachable recursive paths are permitted, but concrete counterexamples are
  still rejected.
- The initial implementation may use a deliberately small AST renderer, but it
  must reject unsupported nodes explicitly and cover every node it accepts in
  tests.

## Revision (2026-12-06): `decreases-via` is optional

A measure outside the linear fragment now becomes proof-required
`f:decreases:N` laws whenever a spec checks the fn; `decreases-via` is no
longer what selects deferral. It only supplies a hint to all of a fn's
generated laws, and an ordinary `hint` on one generated name takes
precedence. Measures like `(count xs)` often prove with no proof namespace at
all. An unproved termination law's report names the stuck goal and both ways
to cite a lemma; it never suggests `:require :tested`, which cannot apply.
Outside `writ.spec` (plain `writ.check`), unsupported measures are still
rejected, since nothing would prove the deferred laws.

## Revision (2026-12-10): `loop-spec` measures

The `loop-spec` combination is no longer rejected. A `loop-spec` `:decreases`
outside the linear fragment, or any measure of a fn named by `decreases-via`,
is no longer certified by the solver; it becomes one proof-required law
`f:loop-decreases:1`, the same kind of guard law as `f:decreases:N`. It
quantifies the fn's parameters and the loop bindings it reads and has the
shape `(=> (and requires invariant guard) lexicographic-decrease)`, the
measures rebound to the `recur` arguments. Entry, preservation, Nat
preservation and exit keep their certificates, and the invariant they prove
is what lets the law assume it. A binding is quantified over its initial
value's type only when every trip keeps that type (integer arithmetic on an
integer binding, `rest`/`next` on a list, or unchanged); otherwise the law is
refused. The completed loop contract records `:deferred-termination`, and a
bundle whose loop evidence says so must also hold the law. A loop guard the
solver cannot read is dropped from the certificates' hypotheses. Generated
termination laws are tested before any law that runs the target, and when one
fails on a value those laws are not run, since a loop that does not stop
would hang the trials.
