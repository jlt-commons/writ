# Verus-style termination measures for writ

## Intent

writ currently accepts recursion when an argument is a guarded structural
projection of the parameter in the same position. That already gives a useful
implicit lexicographic order over parameters, but it cannot express a measure
computed from several arguments or an order different from parameter order.
Verus's `decreases` clauses make that reasoning explicit. This change brings a
small, sound version of that idea to writ without putting annotations in the
implementation.

The intended user is an agent writing a spec before or beside plain Clojure.
The clause should state why recursion terminates, and every recursive call
should either be proved to decrease it or rejected with the exact measure and
call that could not be proved.

## Goals

- Allow `(ann f [Nat Nat -> Nat] {:decreases [n m]})` and computed integer
  measures such as `{:decreases [(- n i)]}`.
- Compare the measures lexicographically: earlier components must be equal,
  one component must strictly decrease, and later components are unconstrained.
- Prove that the callee's selected component is nonnegative as well as smaller,
  so a decreasing sequence cannot continue below zero.
- Include the call site's branch conditions and the caller's `:requires` as
  hypotheses of each termination proof, and separately prove that the
  recursive arguments satisfy the callee's `:requires`. This prevents a false
  precondition at the next entry from making termination proof vacuous.
- Verify every successful solver certificate; solver search alone is not
  evidence.
- Keep the existing structural descent rule as the default when `:decreases`
  is absent.
- Show the measure in `plan` and document the syntax, supported fragment, and
  failure reports.
- Have Samizdat independently author and exercise a spec that uses the new
  feature, including both accepted and rejected implementations.

## Non-goals

- Mutual recursion; writ's definition-order rule still rejects it.
- New syntax in implementation namespaces.
- Structural measures in `:decreases`; existing structural recursion remains
  available without the option.
- Loop-local measures. Explicit measures apply to self-calls and a tail
  `recur` that rebinds the function parameters. A nested `loop`/`recur` keeps
  the existing structural rule.
- Uninterpreted functions, collection measures, nonlinear arithmetic, and
  user-supplied termination lemmas in this increment.
- Claiming that a valid termination measure makes behavioral laws proved;
  those still go through writ's ordinary testing and proof stages.

## Constraints

- The implementation remains plain Clojure and does not load writ.
- A malformed or unsupported measure must be rejected, never silently ignored.
- Unsupported or budget-exhausted proof goals fail closed with an actionable
  message.
- Existing specs and standalone `writ.defn` behavior must remain unchanged when
  no measure is declared.
- `docs/trusted-base.edn` must be updated in the same change if the termination
  checker is listed there, after reviewing the semantic effect.

## Approaches considered

### 1. Reorder-only parameter measures

Permit only parameter names in `:decreases`. This is a small extension of the
existing column checker and is straightforward to trust, but it adds little
over the implicit parameter order and cannot express `n - i`, the common case
in Verus's own examples. Rejected as too weak.

### 2. Test measures at runtime

Evaluate the old and new measures on generated recursive calls. This would be
easy to demonstrate but could accept nonterminating code that happened to pass
the samples, violating writ's static termination guarantee. Rejected.

### 3. Certified linear-integer termination obligations (chosen)

Compile each declared measure and each self-call into writ's existing solver
fragment, ask for a counterexample to lexicographic decrease, and accept only a
`:valid` result whose certificate replays. This supports useful computed
measures while keeping the trusted step small and using the same
search-is-not-trusted policy as the behavioral prover. Its deliberate limit is
the supported arithmetic fragment; anything outside it gets a clear rejection.

## Design

### Spec surface

`ann` accepts `:decreases` beside `:requires` and `:ensures`:

```clojure
(ann countdown [Nat Nat -> Nat]
  {:requires (fn [n i] (<= i n))
   :decreases [(- n i)]})
```

The value is a nonempty vector of integer expressions. Expressions may use
function parameters, nonnegative integer literals, `let`-bound aliases, `+`,
binary and unary `-`, `inc`, `dec`, multiplication by an integer literal, and
`quot`, `rem`, or `mod` by a nonzero integer literal. Names shadowed by local
bindings or outside that fragment are rejected with their source form.

`:requires` continues to take the arguments in signature order. Its predicate
is an assumption of every termination obligation for that function. It is not
replaced or weakened by `:decreases`.

The measure is stored with the function's contract. `plan` prints it directly
below the signature. Existing runtime instrumentation ignores it.

### Static checking

`static-check` attaches the declared measure to the annotated `defn` as
checker-internal metadata. `writ.check/check-defn` passes it to termination
checking.

Without `:decreases`, the existing `check-descent!` path is unchanged. With
`:decreases`:

1. Lower and validate the measure in the function's parameter environment.
2. At each self-call, substitute the call's actual arguments for the measure's
   parameters. For a function-level `recur`, do the same with the recurred
   values.
3. For each possible first-differing component `k`, construct the obligation
   that preceding components are equal, component `k` of the callee is at
   least zero, and it is strictly smaller than the caller's component. Their
   disjunction is the required lexicographic decrease.
4. Conjoin the path conditions from enclosing `if` branches and the caller's
   declared `:requires`, translate the resulting obligation to `writ.solve`'s
   formula data, and call `valid?`.
5. At the same call, prove that the substituted arguments satisfy the callee's
   `:requires`, using the same caller hypotheses. For example, a call from
   `n = 1` to `n = 0` must not become vacuously acceptable merely because the
   callee declares `:requires (= n 1)`.
6. Accept only `:valid` after `solve/verify` successfully replays its
   certificate. `:invalid` reports the counterexample when it can be decoded;
   `:unknown`, translation failure, or certificate rejection fails the static
   check.

Nested loops still call the existing structural checker. A named local `fn`
also retains the existing rule because an `ann` measure belongs to the target
`defn`, not to an unrelated local function.

### Diagnostics

A rejected call names the function, call or `recur`, original and substituted
measure, and the missing fact. Representative messages:

```text
recursive call to `countdown` does not decrease [(- n i)] at (countdown n i)
  could not prove 0 <= (- n i) and (- n i) < (- n i) under the call's guards
```

```text
`ann countdown` :decreases must be a nonempty vector of integer expressions
  unsupported measure form: (f n); use parameters and linear integer arithmetic
```

An invalid solver model is evaluated back to parameter values when possible
and included as a replayable counterexample. No invalid result is promoted to
a proof.

### Verification

Focused checker and spec tests cover:

- a direct parameter measure and reordered lexicographic parameters;
- Ackermann-style calls where a later argument may grow after an earlier one
  decreases;
- a computed `(- n i)` measure accepted under `i < n`, `i <= n`, and the
  recursive increment;
- equal, increasing, and negative-next measures rejected;
- a recursive call that decreases the measure but violates the callee's
  `:requires` rejected, closing the vacuous-next-entry loophole;
- an unguarded computed measure rejected;
- an invalid solver result and unsupported measure rejected;
- malformed options, unknown names, shadowing, and non-integer measures;
- nested loops still requiring structural descent;
- `plan` displaying the measure;
- the existing structural recursion examples passing unchanged.

Run the focused tests, the full `jolt test` suite, and a cold load of every
changed namespace. Review the diff and trusted-base manifest.

### Samizdat evaluation

After the focused implementation tests pass, give Samizdat the public syntax,
a fresh example project inside this repository's ignored scratch area or an
existing demo layout, and the requirement to write the spec before reading the
implementation of the new checker. Ask it to specify a small function whose
termination needs a computed measure, add behavioral laws, and run writ against
one correct and at least one deliberately wrong implementation. Record what it
could express, which diagnostics helped or misled it, and whether the spec
passed for the intended reason. Its output is an evaluation of the feature, not
a substitute for the deterministic tests above.

## Builder decisions

- The first increment uses the existing certifying solver rather than adding a
  second termination-specific arithmetic prover.
- The clause lives in `ann`, not in target metadata, to preserve writ's split
  between implementation and contract.
- A solver timeout is a rejection with a precise unsupported/unproved message,
  not a warning.
- Structural recursion remains the concise default; explicit measures are
  opt-in for code that needs them.

## As built: conditional measures (writ-6yd.7)

`ann`'s `:decreases` also takes a conditional measure, `(cond test [m ...]
... :else [m ...])`: the vector of the first clause whose test holds of the
arguments, the last clause `:else`, so it gives a measure whatever they are
(writ.measure/shape-error refuses any other shape as the ann loads, and
validate! again where a defn carries it). It differs from `:requires`: a
test says which measure applies, not which arguments are allowed, and an
argument outside every test but `:else` takes the `:else` measure.

Soundness is unchanged in kind: a conditional measure is one function of
the arguments, so it is a well-founded measure as a vector is.
writ.measure/elements pads the clauses with 0 to one length and makes
each element an `if` over the tests; measure.clj reads an `if` term as the
solver's `[:ite p t u]`, which the solver decides exactly and its
certificate covers. Each self-call is held, as before, to the measure at
the call's arguments being lexicographically below the measure at the
caller's, under the path and `:requires`: the clause at each end is the
one its arguments select, so a call that passes from one clause to
another is held to both. A failure names the clause at the caller and at
the call in the counterexample (clause-at reads the tests in the solver's
model). A measure outside the linear fragment becomes `f:decreases:N`
laws over the elements (termination/defer! normalizes it the same way).
`loop-spec`'s `:decreases` stays a vector.

`writ.spec-demo.measured-bounce` walks `i` to `n` from either side; no one
linear measure decreases at both calls, and `(cond (< i n) [(- n i)] :else
[(- i n)])` does. With `:else [i]` (measured-bounce-wrong-spec) the call
that climbs to `n` is refused, counterexample `{n 1, i 0}`.
