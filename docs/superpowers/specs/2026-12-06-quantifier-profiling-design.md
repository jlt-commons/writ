# Quantifier profiling and matching-loop diagnostics

## Intent

Make unproved or slow symbolic laws diagnosable from their instantiation history.
Verus's profiler identifies expensive quantifiers and matching loops; writ
already records enough symbolic state to provide a small, semantics-preserving
version.

## Goals

- Record, per quantified view/test: its source shape, generation, instantiated
  keys, count, and a few example keys.
- Record total instances, instantiation rounds, and whether the existing round
  or instance cap stopped work with instances pending.
- Detect conservative warning signs of a numeric matching loop: repeated
  instantiation at successive integer indexes. Describe these as warning signs,
  never as proof of an infinite loop; writ's existing generation cap already
  bounds nesting.
- Attach the profile to a law's report when `check` is called with
  `{:profile true}`. Include compact text for the most instantiated tests and
  any saturation/warning. Ordinary reports remain unchanged when profiling is
  off.
- Keep formulas, certificates, test outcomes, and proof outcomes identical.

## Non-goals

- No explicit trigger DSL or new instantiation strategy in this increment.
- No Z3-style global cost model; per-test counts and warning signs are enough
  for the first useful report.
- No claim that repeated integer keys alone prove a matching loop.
- No semantic changes to proof search, cached proof evidence, or bundle format.

## Current seam

`writ.prove.symbolic/for-all!` registers each quantified test with its view,
function, and generation. `instantiate!` records instances by test index and
key, and `formula` returns the state atom with the formula. This permits
instrumentation in `instantiate!` and `prove-under` without changing the
formula or solver.

## Design

Add an internal profile record to the symbolic state:

- `:instance-rounds`: test index -> sequence of `{:round n :key k}`.
- `:instantiation-rounds`: rounds run.
- `:pending-instances`: work remaining when the loop stopped.

For each registered quantified test, retain a compact printable view/function
signature using the existing `view-sig` and `fn-sig` where available. Keep a
small raw-form fallback so the report never becomes blank.

After symbolic evaluation, attach a profile summary to the symbolic result and
then to the law result when profiling is requested:

```clojure
{:total 37
 :rounds 3
 :saturated false
 :quantifiers
 [{:view [...] :fn [...] :count 21 :generation 0
   :examples [0 1 2]
   :numeric-loop-warning true}
  ...]}
```

Sort display entries by count descending and show at most five. Examples are
bounded and printed with `pr-str`. A saturation note names the existing cap;
a numeric-loop note asks the author to review the test's instantiation shape.
These are diagnostics, never a changed verdict.

`check` accepts `:profile true`. The profile travels only in the in-memory law
and text report, not in proof caches or bundles. It does not affect cache keys.

## Verification

- Direct symbolic fixtures assert identical formula/result behavior with and
  without profiling.
- A quantified map/vector law records per-test counts and example keys.
- Nested quantified tests preserve generation information.
- A successive-index fixture produces the warning text without claiming an
  actual infinite loop.
- Saturation is reported only when work remains at a cap.
- `check` with `{:profile true}` includes the profile; default reports do not.
- Focused symbolic/spec tests and the full suite show no new failures, apart
  from the known unrelated `.toUpperCase` scan diagnostic.

## Later decisions

Explicit trigger annotations and alternative instantiation heuristics should
be evaluated from real profiles, not added speculatively.

## Revision (2026-12-06)

Explicit syntactic triggers were dropped from this line of work. Instantiation
keys are solver terms, so compound patterns could never match, and a bare
index pattern selects every key, the same as no trigger. The engine already
takes its instantiation keys from the reads in the formula. Profiling and its
matching-loop warning remain the tool for diagnosing instantiation blow-ups.
