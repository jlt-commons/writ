# Lightweight `recommends` for spec helpers

## Intent

Spec helpers can be called on inputs that make their result meaningless, such as
`drop-last` on an empty list or a datatype accessor on the wrong constructor.
Verus calls these conditions `recommends`: they flag likely spec misuse without
turning the helper into a partial function or strengthening a target contract.
Writ should provide the same lightweight diagnostic for helpers defined in a
spec namespace.

## Scope chosen with the user

This increment is execution-triggered only. It adds no symbolic proof
obligations and does not change prover semantics. It uses an external
`(recommends helper [args] predicate)` declaration, not helper metadata or a new
`ann` option.

## Goals

- Register a recommendation for a helper defined in the same spec namespace.
- Check only calls actually reached by `check`, `check!`, `instrument`, or `vet`.
- Report the helper, actual arguments, predicate, and caller law/example when a
  recommendation fails.
- Keep ordinary helper behavior unchanged outside writ's instrumentation.
- Leave target `:requires`, proofs, law evidence levels, and impostor checks
  unchanged.
- Make recommendations visible in `plan`.

## Non-goals

- No symbolic proof that every helper call satisfies its recommendation.
- No recommendations on target functions; those already have `ann :requires`.
- No automatic datatype-accessor recommendations in this increment.
- No new law status, runtime sampling of unused helpers, or global requirement
  that every input satisfy the predicate.
- No change to helper behavior when the spec is used as ordinary Clojure.

## Approaches

### External declaration (chosen)

`(recommends helper [x] predicate)` is explicit and consistent with writ's spec
forms. Registration plus check-time wrapping is small and preserves the normal
helper implementation outside writ.

### Helper metadata

Attaching `^{:recommends ...}` to `defn` co-locates the predicate but introduces
a second annotation style and more metadata-reading code. Rejected.

### `ann :recommends`

This would require helper signatures and conflate a lightweight recommendation
with a formal target `:requires` contract. Rejected.

## Spec surface

```clojure
(defn drop-last* [xs]
  (if (seq xs) (vec (butlast xs)) nil))

(recommends drop-last* [xs]
  (seq xs))
```

The helper name must be a simple symbol. Binders must be distinct simple
symbols and match the helper's arity. Registration rejects duplicate
recommendations for a helper. At check time the named var must exist in the
spec namespace, be a function, and accept the declared number of arguments.
The predicate uses the same spec namespace and helper environment as laws.

`plan` prints `recommends drop-last* [xs] (seq xs)` with the spec.

## Execution and diagnostics

`wrap!` gains recommended helpers alongside signed target and assumed fns. The
wrapper stores/restores the original var root through the existing `originals`
mechanism, so nested checks and caller instrumentation remain balanced.

For each helper call:

1. Call the original helper with the original arguments.
2. Evaluate the predicate with those arguments in the spec namespace.
3. If the predicate returns false/nil, throw an ex-info identifying
   `recommends`, the helper, arguments, and predicate.
4. If the predicate itself throws, report that error with the helper and
   arguments. Do not convert it to success.
5. Otherwise return the original result. Exceptions from the helper itself pass
   through unchanged.

`check`, `check!`, and `instrument` use this wrapping. `vet` also wraps helpers
while it checks examples and laws against unwritten code, catching invalid
helper inputs before an implementation exists. `unstrument` and all check
`finally` paths restore every wrapped helper.

Existing law error reporting displays the failed call and predicate with the
law/example that reached it. A helper that is never called has no obligation
and no effect. Proof search does not treat the predicate as a hypothesis or a
lemma.

## Verification

Add focused tests for:

- registration, duplicate helpers, malformed binders, unknown helpers, and
  arity mismatches;
- a valid call returning the original result;
- an invalid call failing with helper, arguments, predicate, and law name;
- predicate exceptions remaining failures;
- nested recommendations and multiple calls restoring original vars correctly;
- `instrument`/`unstrument` checking and restoring spec helpers;
- `vet` rejecting an invalid helper call in an example;
- unused helpers having no effect, and target `:requires`/proof behavior being
  unchanged;
- `plan` displaying the recommendation;
- the full suite showing no new failure beyond the known unrelated
  `.toUpperCase` scan diagnostic.

Use the persistent nREPL for focused development, then run fresh-process
focused and full suites. Request a small independent review of wrapper
restoration, nested checks, error behavior, and proof-semantics compatibility.
Merge locally only after user approval; do not push.
