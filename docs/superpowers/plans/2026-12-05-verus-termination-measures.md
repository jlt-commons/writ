# Verus-style Termination Measures Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add sound, explicit lexicographic `:decreases` measures to writ specs and evaluate their usability through an independently written Samizdat spec.

**Architecture:** Keep measure validation and registration in `writ.spec`, attach measures to annotated definitions for the static checker, and isolate arithmetic translation plus certified solver calls in a focused `writ.measure` namespace. `writ.check` chooses explicit-measure checking for self-calls and function-level `recur`, while preserving the existing structural rule everywhere else.

**Tech Stack:** Clojure on Jolt, clojure.test, writ's existing certifying linear-integer solver.

**Spec:** `docs/superpowers/specs/2026-12-05-verus-termination-measures-design.md`

## Global Constraints

- Implementation namespaces remain plain Clojure and never load writ.
- No new dependencies and no external solver.
- Explicit measures fail closed on malformed input, unsupported arithmetic, solver `:unknown`, or certificate rejection.
- Existing structural descent is unchanged when `:decreases` is absent.
- Every recursive entry must satisfy `:requires`; a false next-entry precondition must not make termination vacuous.
- Do not commit or push without separate authority.

## Review Focus

- Recursive arguments violate the next `:requires`: reject even when the measure decreases; covered by Task 3.
- A computed measure decreases below zero: reject; covered by Task 3.
- A local binding shadows a parameter or core arithmetic name: reject or resolve lexically, never compile as the wrong variable; covered by Task 2.
- Nested `loop`/`recur` uses function arguments but has its own frame: retain structural checking; covered by Task 3.
- Solver reports invalid with a model: report parameter values and never mark static checking successful; covered by Task 3.
- A nonrecursive function with `:decreases` has no recursive obligation but its measure must still be well formed; covered by Task 2.

---

### Task 1: Register and present `:decreases`

**Files:**
- Modify: `src/writ/spec.clj` (`ann`, `annotate-defn`, `static-check`, `plan`)
- Test: `test/writ/spec_test.clj`

**Interfaces:**
- Consumes: existing `ann` registration in `:contracts` and `annotate-defn` signature handling.
- Produces: contract key `:decreases`, a nonempty vector of source expressions; annotated defn attr `:writ/decreases`; no runtime behavior change.

- [ ] **Step 1: Write failing registration and presentation tests**

Add tests asserting that `ann` accepts `:decreases [(- n i)]`, rejects missing, empty, non-vector, and non-expression values, preserves `:requires`/`:ensures`, puts the measure on the annotated defn, and prints `decreases: [(- n i)]` from `plan`.

- [ ] **Step 2: Run the focused tests and confirm the new assertions fail**

Run: `jolt -M:test --run writ.spec-test`
Expected: failures showing unknown `:decreases` or missing plan/metadata output; no unrelated failures.

- [ ] **Step 3: Implement registration, annotation, and plan output**

Allow only the new key alongside the existing contract keys. Keep runtime `wrap!` selecting only `:requires` and `:ensures`. Pass the selected measure into `annotate-defn` and merge `:writ/decreases` into existing defn attrs rather than replacing user metadata.

- [ ] **Step 4: Run the focused tests**

Run: `jolt -M:test --run writ.spec-test`
Expected: PASS, including all pre-existing spec tests.

### Task 2: Translate the supported measure fragment

**Files:**
- Create: `src/writ/measure.clj`
- Test: `test/writ/measure_test.clj`
- Modify: `test/writ/test_runner.clj`
- Modify: `docs/trusted-base.edn` if the new semantic namespace is included by the inventory convention

**Interfaces:**
- Produces: an internal translation entry point accepting lowered/uniquified arithmetic ASTs, parameter-to-actual substitutions, lexical bindings, and branch-test ASTs; it returns solver terms/formulas plus declarations or throws `:writ/error` with the unsupported source form.
- Produces: a certified validity helper that accepts only `solve/valid?` `:valid` results for which `solve/verify` returns true.

- [ ] **Step 1: Write failing translation tests**

Cover integer parameters and literals, aliases, `+`, unary/binary `-`, `inc`, `dec`, multiplication by a literal, `quot`/`rem`/`mod` by a nonzero literal, comparisons, boolean connectives, `zero?`/`pos?`/`neg?`, and substitution of actual arguments. Assert rejection of unknown names, local shadowing mistakes, general multiplication, zero divisors, collection values, and arbitrary calls.

- [ ] **Step 2: Run the translation tests and confirm failure**

Run: `jolt -M:test --run writ.measure-test`
Expected: FAIL because `writ.measure` does not exist.

- [ ] **Step 3: Implement the small compiler and certificate gate**

Use `writ.lower` AST shapes and `writ.solve` formula data. Resolve aliases through the same lexical binding information the termination checker uses. Never evaluate measure code. Reject forms outside the documented fragment. Verify certificates before returning success.

- [ ] **Step 4: Register and run the focused test namespace**

Add `writ.measure-test` to `writ.test-runner/test-namespaces`, then run: `jolt -M:test --run writ.measure-test`
Expected: PASS.

### Task 3: Prove every explicit-measure recursive call

**Files:**
- Modify: `src/writ/check.clj` (termination context, `walk-term`, `check-termination`, `check-defn`)
- Modify: `src/writ/measure.clj`
- Test: `test/writ/measure_test.clj`
- Test: `test/writ/gaps_test.clj`
- Modify: `docs/trusted-base.edn` hashes for `src/writ/check.clj`, `src/writ/measure.clj`, and any other listed semantic file changed

**Interfaces:**
- Consumes: Task 1's `:writ/decreases` attr and Task 2's translation/certificate helpers.
- Produces: explicit-measure descent for direct self-calls and function-level `recur`; existing `check-descent!` remains the nested-loop and local-fn path.

- [ ] **Step 1: Write failing end-to-end descent tests**

Use plain `defn` forms with `:writ/decreases` metadata and spec-level fixtures where registration is required. Test reordered `[n m]` lexicographic measures, Ackermann-style suffix growth, and `(- n i)` under `i < n` with recursive `(inc i)`.

- [ ] **Step 2: Write failing soundness and compatibility tests**

Reject equal or increasing measures, negative next measures, missing guards, false-next-`:requires`, unsupported measures, and invalid/unknown solver results. Assert nested loops still require structural descent and all existing no-measure examples retain their current outcome.

- [ ] **Step 3: Run focused tests and confirm the new cases fail**

Run: `jolt -M:test --run writ.measure-test writ.gaps-test`
Expected: new explicit-measure cases fail; existing cases establish the baseline.

- [ ] **Step 4: Implement path-aware explicit descent**

Thread arithmetic path conditions through `walk-term`. At each direct self-call and function-level `recur`, prove the disjunction of lexicographic first-difference cases, including nonnegativity of the callee's decreasing component, under the path and caller `:requires`. Prove the substituted callee `:requires` separately. Decode invalid models into source parameter values for diagnostics. Fail closed on every other outcome.

- [ ] **Step 5: Run focused tests and inspect diagnostics**

Run: `jolt -M:test --run writ.measure-test writ.gaps-test writ.spec-test`
Expected: PASS; failure text names the function, call, original/substituted measure, and counterexample values where available.

- [ ] **Step 6: Update the trusted-base inventory**

Review semantic effects on the checker and solver boundary, then refresh the affected SHA-256 entries using the repository's existing trusted-base test expectations. Run: `jolt -M:test --run writ.trusted-base-test`
Expected: PASS.

### Task 4: Document and exercise a real spec

**Files:**
- Modify: `README.md`
- Create: focused demo target/spec/proof fixtures only where needed by tests
- Test: `test/writ/spec_test.clj` or the focused demo's owning test namespace

**Interfaces:**
- Consumes: the complete public `:decreases` syntax from Tasks 1–3.
- Produces: user-facing documentation and an end-to-end spec check proving that the feature works through the normal test runner.

- [ ] **Step 1: Add the documented example and its failing spec test**

Document syntax, lexicographic ordering, nonnegativity, `:requires` preservation, supported arithmetic, structural default, and nested-loop limit. The spec test must fail before the fixture uses the feature correctly and distinguish static termination failure from behavioral law failure.

- [ ] **Step 2: Run the end-to-end spec test**

Run the owning namespace with `jolt -M:test --run ...`.
Expected: PASS for the correct implementation and static rejection for equal/increasing or precondition-breaking variants.

- [ ] **Step 3: Run the complete quality gate**

Run: `bin/test`
Expected: exit 0 with zero failures and errors. Cold-load every changed namespace in fresh Jolt processes and review `git diff` plus `git status`.

### Task 5: Independent Samizdat specification trial

**Files:**
- Create only the trial artifacts explicitly needed for the evaluation, in a clearly identified temporary/ignored location
- Modify: the tracking issue with results and follow-up items

**Interfaces:**
- Consumes: documented public `:decreases` behavior and a passing implementation.
- Produces: an independent authoring assessment, not replacement coverage for Tasks 1–4.

- [ ] **Step 1: Spawn Samizdat with complete task context**

Provide the absolute workspace, branch, public syntax, example requirements, and commands. Require it to write a spec before implementation, use a computed measure, include behavioral laws, run correct and deliberately broken targets, and report raw outcomes. Triage every approval immediately.

- [ ] **Step 2: Reproduce and evaluate Samizdat's result**

Run its spec locally, inspect whether success came from the intended measure and laws, and confirm the broken target fails for the intended reason. Record unclear syntax, weak diagnostics, and any weakness Samizdat introduced into its own spec.

- [ ] **Step 3: Clean up and close out tracking**

Remove unneeded generated trial output without touching pre-existing untracked files. File follow-up issues for discovered work, close `writ-9rr` only if all acceptance criteria hold, and report test evidence plus any unverified limits.
