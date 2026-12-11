# Loop invariants and termination measures

## Intent

Verify iterative loops inductively, as Verus does, rather than only checking a
restricted structural `recur` shape. The implementation remains plain Clojure;
an external spec identifies the function and its single `loop` and supplies the
invariant, termination measure, and any postcondition to prove at loop exit.

## Goals

- Prove a loop invariant at initial entry and after every `recur`.
- Prove a lexicographic integer termination measure decreases and stays
  nonnegative at every `recur`.
- Use the invariant plus the negated loop condition to prove the function's
  `:ensures` postcondition.
- Report which obligation failed: initial entry, preservation, termination,
  or exit, with the guard, values, and the next thing to fix.
- Preserve existing structural checking when no `loop-spec` is present.

## Non-goals for the first increment

- Multiple or nested `loop` forms in one function, local `fn` forms, mutually
  recursive functions, and loops that return before their normal condition.
- Collection measures, nonlinear arithmetic, uninterpreted functions, or custom
  termination lemmas.
- A new loop syntax in implementation namespaces.
- Changing existing `ann :decreases` behavior or loop structural defaults.

## Approaches

### 1. Source-line loop identification

Attach specs to a loop's line number. This handles several loops but is brittle
under unrelated edits and produces poor authoring and error messages. Rejected
for the first increment.

### 2. One loop per function (chosen)

`loop-spec` names the target function. Exactly one `loop` is allowed in that
function; more than one is a spec error. This is explicit, stable, and covers
ordinary accumulator loops without introducing source-location fragility.

### 3. Inline loop annotations

Write measures and invariants beside the loop in implementation code. This is
simpler to locate but violates writ's separation between plain implementation
and contract. Rejected.

## Spec surface

```clojure
(ann count-to [Nat -> Nat]
  {:ensures (fn [n r] (= r n))})

(loop-spec count-to [i sum]
  {:invariant (fn [i sum]
                (and (<= 0 i n) (= sum i)))
   :decreases [(- n i)]})
```

The binding vector `[i sum]` is positional: it names the loop's variables, not
necessarily the implementation's names. The `:invariant` function takes those
bindings in order and may also close over the function parameters, here `n`.
The measure uses those bindings and parameters. This example stays within the
linear solver fragment; nonlinear loop invariants are a later increment.

The implementation can be:

```clojure
(defn count-to [n]
  (loop [i 0 sum 0]
    (if (< i n)
      (recur (inc i) (inc sum))
      sum)))
```

The loop must be the function's tail expression. Its body must be one `if`,
with every `recur` in the branch that continues iteration and the other branch
as the normal exit expression. Later increments may handle more complex control
flow; the first does not infer it.

`loop-spec` is registered with the spec's other forms and shown by `plan`.
The function's `ann` supplies parameter and result types. `:ensures` is
optional: termination and invariants are still checked without it.

## Verification model

### Initial entry

Lower the loop's initial bindings and prove the invariant on them under the
function's `:requires` and parameter types. A failure reads
`loop invariant fails on entry`, shows the initial values and broken clause,
and says which conjunct to strengthen or which initial binding to change.

### Preservation and termination

At every `recur`, use the current path conditions and invariant to prove:

1. the invariant on the recurred values;
2. each lexicographic case of the measure, including nonnegativity of the
   decreasing component;
3. preservation of every declared `Nat` binding, so Nat facts remain justified
   by induction rather than being inferred from initializers.

Path conditions include the current loop condition and any arithmetic `if`
conditions on that path. Unsupported path predicates are omitted conservatively.
Unsupported invariants or measures are rejected, never sampled.

### Exit

When the loop returns normally, the current invariant and the negated loop
condition must imply the `ann` `:ensures`. Substitute the loop's return
expression for the result. A failure reads `loop exit does not satisfy :ensures`
and shows the exit test, failing postcondition, and counterexample. The report
asks the author to inspect the guard, invariant, return expression, and
postcondition; it does not pretend one of them is uniquely to blame.

A valid exit certificate becomes the replayed proof evidence for the generated
`count-to:ensures` law, while its runtime tests and impostor checks still run.
The certificate is included in bundles like other proof evidence. A loop proof
is not used as a behavioral law on its own; the explicit postcondition and laws
remain necessary.

## Implementation approach

- `writ.spec` validates and registers `loop-spec`, including unique binding
  names and exactly one loop in the target function.
- `writ.check` locates the loop and its initializers, condition, `recur` sites,
  and return expression in the lowered AST. Function-level `recur` remains
  distinct from loop `recur`.
- `writ.measure` generalizes its arithmetic translation and certified solver
  calls to loop environments, including positional loop bindings and type
  information.
- Reports distinguish entry, preservation, termination, and exit failures.
  Invalid solver models are decoded to function/loop values where possible.
- No proof is accepted from search alone; every successful termination or
  invariant formula must have a replaying solver certificate.

## Verification

- The example above passes entry, preservation, termination, and exit checks.
- Wrong initial accumulator fails entry.
- Accumulator updated to the wrong value fails preservation.
- A `recur` that keeps or increases the measure fails termination.
- A negative next measure fails termination.
- An incorrect final sum or exit guard fails `:ensures` and identifies the
  weak invariant or bad condition.
- Positional spec binders differing from implementation names work.
- Same-round and cross-round guard combinations are covered.
- Default reports have no new output; `{:profile true}` includes loop solver
  diagnostics where applicable.
- Existing structural loop tests and the full suite show no new failures,
  apart from the known unrelated `.toUpperCase` scan diagnostic.

## Later increments

Nested/multiple loops, early exits, collection measures, custom termination
lemmas, and broader arithmetic can use the same obligation model after the
single-loop proof path is established.

## Revision (2026-12-06): inferred measures and optional keys

- `loop-spec`'s `:invariant` (default `true`) and `:decreases` are each
  optional; at least one must be given. An omitted measure is read off the
  loop's `if` tests (`(< i n)` gives `(- n i)`, plus a few variants) and kept
  only when its termination certificate checks. The completed contract,
  including the inferred measure, is what bundles store and replay.
- A signed fn whose tail loop fits the supported shape and has no
  `loop-spec` has its termination certified the same way (invariant `true`,
  guard-read measure, Nat preservation, and literal-initialised bindings typed
  `Int`). When that succeeds, the structural check is skipped for that loop.
- Recursive fns get the same guard-read inference in `writ.check` when
  structural descent fails on integer parameters. One measure must certify
  at every self-call.
- The defn's docstring and attribute map are skipped when locating params
  and the loop body, and the shape check now also rejects a `recur` in the
  loop test or inside `recur` arguments.
- Soundness fixes from the independent review of the above:
  - Loop obligations are built in the target namespace (`writ.loop/*target*`),
    so required macros expand.
  - Branches are decided on the expanded AST, requiring exactly one `recur`
    to this loop frame forming the whole continue branch. Before this, a
    `doseq` in the exit branch could swap the branches, and a macro-written
    `recur` could escape the obligations.
  - Binding types come only from integer literals, integer parameters, and
    unshadowed core integer arithmetic.
  - Mutants whose termination rests on deferred laws are dropped, rather
    than run without a proof that they stop.
  - Fn-level inferred measures prove Nat arguments at self-calls themselves.

## Revision (2026-12-10): several `recur`s

- The loop body is no longer one `if` with a single `recur`. After
  macroexpansion it is read as a tree of `if`, `case`, `let` and `do` (so
  `cond`, `when`, `if-let` and the like too) whose leaves are tail `recur`s
  to the loop and exit expressions. Each leaf carries its path: the tests
  on the way to it, a `case` arm's as `(= scrutinee constant)` (any of a
  list's constants) and the default's as the negation of every arm's.
  `let` binders are uniquified and inlined into the tests, `recur`
  arguments and exits below them. Every `recur` to the loop must be a leaf,
  and there must be at least one `recur` and one exit; otherwise the loop
  shape error says how many `recur`s were found and how many are in tail
  position. A `case` with no default throws when nothing matches, so that
  path has no exit obligation.
- Entry is unchanged. Preservation, Nat preservation and termination are
  proved at every `recur` under its path, and exit at every exit under
  its path. Path tests the solver cannot read are left out, as the guard
  was before; this now includes tests on bindings that are not integers,
  such as `(= state :idle)`, which used to fail the loop.
- With one `recur` and one exit the obligations, and so the bundle
  evidence, are exactly as before. With several, each stage's obligations
  are a vector in leaf order. A failure then names the leaf and its path:
  `at recur 1 of 2, (recur i (inc k)) when (pos? i) and (>= i 2)`.
- A deferred measure becomes one law per `recur`, `f:loop-decreases:1` to
  `f:loop-decreases:N` in leaf order, consistent with `f:decreases:N` for
  self-calls. Each assumes that `recur`'s path tests; a test on a binding
  the law cannot quantify is left out. A binding is quantified over its
  type only when every `recur` keeps it. Bundle verification regenerates
  the laws from the loop's source and requires each to be in the bundle
  stating the same proposition; before, only the name `f:loop-decreases:1`
  was checked, so another law's proof filed under that name passed.
- A loop with no `loop-spec` uses the same reading, so `writ.loop/
  terminates?` accepts a multi-`recur` loop whose guard-read measure
  certifies at every `recur`. Structural descent and the behaviour routing's
  `loop-bound` already handled several `recur`s.
