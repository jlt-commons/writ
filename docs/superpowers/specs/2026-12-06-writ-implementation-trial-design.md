# Writ implementation-following trial

## Intent and why

Measure whether GLM or DeepSeek can implement a small function from a complete,
human-readable writ spec. This separates implementation-following from the
harder, previously inconclusive task of inventing a spec. A useful result is a
model-produced implementation that passes the unchanged spec and its control
checks.

## Goals

- Document `:decreases` in `skills/writ/SKILL.md`, including its semantics,
  supported arithmetic, `:requires` preservation, and structural fallback.
- Create an ignored, standalone Jolt trial project using ensemble's layout:
  production under `src/trial/`, specs and tests under `test/trial/`, a `:test`
  alias, and a small discovering runner.
- Write the contract before the implementation: `sum-between` returns the sum
  of the inclusive integer range, requires lower <= upper, and terminates by
  `(- upper lower)`.
- Verify the spec alone reports no implementation, then include a correct local
  reference and a deliberately wrong control implementation so the contract is
  known to discriminate before models use it.
- Give each model the primer and project, with a large turn cap, and ask only
  for the missing correct implementation. Do not let it weaken or delete the
  spec or control tests.

## Non-goals and anti-goals

- Do not infer spec-authoring ability from this trial; that is a later test.
- Do not modify ensemble or copy its application code.
- Do not count a model response as success without running the real project
  tests and reviewing the implementation and spec diff.
- Do not weaken the law, drop proof/termination obligations, or change the spec
  to accommodate a model's implementation.
- Do not spend repeated runs on route/distillation loops without an answerer
  producing code.

## Constraints

- The trial lives under `.superpowers/sdd/`, outside the delivered source tree.
- Writ is wired through `:local/root` to the current branch.
- The initial spec uses ordinary tested behavioral laws plus certified static
  termination; proof of nonlinear arithmetic is not required for this easy
  first trial.
- Any generated provider configuration is temporary and removed afterward.
- No commit or push without separate authority.

## Approaches

1. **Implementation-first (chosen):** I provide a verified spec and controls;
   models implement one missing file. This isolates the requested capability.
2. **Spec authoring:** models invent the spec too. Rejected for this first
   experiment because it mixes two capabilities and was already inconclusive.

## Trial contract

The public function is `(sum-between lower upper)`. Its result is
`(quot (* (+ lower upper) (inc (- upper lower))) 2)` for every `Nat` pair with
`lower <= upper`. Its annotation uses positional contract names and
`:decreases [(- upper lower)]`. The graph records the transition from a lower
bound to the sum. The model must implement only `src/trial/range.clj` and run
`jolt -M:test` from the trial root.

The scaffold also checks a wrong target that terminates but returns the wrong
sum, and a target whose recursive call breaks the measure or next-entry
precondition. Passing only the correct implementation is not sufficient if a
control no longer fails.

## Evaluation

- Record each model's run id, implementation, commands, raw reports, turns and
  terminal status when available.
- Reproduce each claimed success locally with the unchanged spec and controls.
- Compare implementations for semantic cheats: calling the arithmetic formula
  directly is allowed for this first trial only if the spec explicitly permits
  it; otherwise require the recursive shape so `:decreases` is exercised. For
  this trial, require recursion because termination is part of the contract.
- Report model usability separately from Samizdat workflow problems.
