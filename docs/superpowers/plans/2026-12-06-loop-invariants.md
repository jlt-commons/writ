# Loop Invariants and Measures Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Prove entry, preservation, termination, and exit contracts for a canonical single loop using certified arithmetic reasoning.

**Architecture:** Register external `loop-spec` contracts, recognize the canonical loop AST, reuse certified measure solving for entry/preservation/termination, and turn a valid exit proof into replayed `:ensures` evidence. Keep structural checking as the default.

**Tech Stack:** Jolt/Clojure, writ.check/measure/spec/prove, clojure.test.

**Spec:** `docs/superpowers/specs/2026-12-06-loop-invariants-design.md`

## Global Constraints

- One tail loop with one `if`, all `recur` in one branch, and a normal exit expression in the other.
- Linear integer measures and invariants only; no local fns, nested loops, early exits, or nonlinear obligations.
- Every successful formula needs a replaying certificate; unknown results fail closed.
- Do not alter default structural checking or cache/bundle semantics.
- Preserve the known unrelated `.toUpperCase` baseline failure.

## Review Focus

- Wrong initial values fail entry rather than preservation.
- Wrong recurred values fail preservation, not just behavior tests.
- Negative or equal next measures fail termination.
- Positional loop binders and outer parameters remain distinct.
- Exit certificates replay in bundles; they are not just a static message.
- Missing profiles are not confused with genuine zero quantifier profiles.

---

### Task 1: Register and validate `loop-spec`

**Files:**
- Modify: `src/writ/spec.clj`
- Test: `test/writ/spec_test.clj`

**Interfaces:**
- Produces: registered loop contracts with function, positional bindings, invariant, and measure; canonical shape errors and `plan` output.

- [ ] **Step 1: Write failing registration tests**

Cover accepted `loop-spec`, unknown options, malformed bindings/invariants/measures, multiple loops, missing loops, and plan text.

- [ ] **Step 2: Implement registration and canonical validation**

Add `loop-spec` registration, source-shape checks, and plan output. Do not run proof obligations yet.

- [ ] **Step 3: Run focused tests**

Run `jolt -M:test --run writ.spec-test` and confirm new cases pass with only the known unrelated baseline failure.

### Task 2: Prove entry, preservation, and termination

**Files:**
- Modify: `src/writ/check.clj`
- Modify: `src/writ/measure.clj`
- Test: new focused loop test namespace and demo targets
- Modify: `docs/trusted-base.edn`

**Interfaces:**
- Consumes: Task 1 loop contracts and existing measure translation.
- Produces: certified entry, preservation, and termination results with stage-specific diagnostics.

- [ ] **Step 1: Write failing loop obligation tests**

Use the linear `count-to` example and variants for wrong initial values, wrong recurred values, equal/increasing/negative measures, positional binders, and malformed shapes.

- [ ] **Step 2: Run focused tests and confirm failure**

Run the loop namespace and watch the expected failures.

- [ ] **Step 3: Implement loop environments and certified obligations**

Locate the canonical AST. Prove invariant on entry, invariant on recurred values, lexicographic measure decrease, and Nat preservation. Keep lazy guard handling and formula semantics separate from diagnostics.

- [ ] **Step 4: Run focused tests and refresh trusted hashes**

Run the loop tests and trusted-base tests. Review messages for what failed, where, and what to fix.

### Task 3: Prove exit and integrate evidence

**Files:**
- Modify: `src/writ/spec.clj`
- Modify: `src/writ/bundle.clj` only if evidence replay needs an explicit kind
- Test: loop and bundle tests
- Modify: `docs/trusted-base.edn`

**Interfaces:**
- Consumes: valid entry/preservation/termination proofs and `ann :ensures`.
- Produces: replayable `f:ensures` proof evidence with runtime tests and impostor checks intact.

- [ ] **Step 1: Write failing exit tests**

Reject an invariant that is too weak at exit, a bad exit guard, and a wrong return expression. Assert the generated ensures law is proved, not merely reported as an extra static gate.

- [ ] **Step 2: Implement exit implication and evidence attachment**

Prove invariant ∧ ¬condition ⇒ ensures with the return expression substituted for result. Attach the replayable certificate to the ensures law and bundle evidence without skipping runtime checks.

- [ ] **Step 3: Verify bundle replay and full tests**

Run loop, bundle, trusted-base, and full suites. Cold-load changed namespaces and review `git diff --check`.

### Task 4: Document, review, and merge decision

**Files:**
- Modify: `README.md`
- Modify: `skills/writ/SKILL.md`
- Modify: tracking issues and local branch state

- [ ] **Step 1: Document the contract and diagnostics**

Explain canonical shape, entry/preservation/termination/exit failures, and that exit blame is counterexample-based rather than uniquely assigned.

- [ ] **Step 2: Request fresh whole-change review**

Check induction soundness, Nat preservation, lazy formulas, exit evidence, diagnostics, and compatibility. Fix Critical/Important findings through failing-first regressions.

- [ ] **Step 3: Close and merge if accepted**

Close `writ-6yd.1` only after green evidence and merge into local main if the user accepts. Do not push without separate authority.
