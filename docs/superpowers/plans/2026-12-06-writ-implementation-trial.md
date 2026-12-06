# Writ Implementation-Following Trial Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Measure whether GLM and DeepSeek can implement a recursive function from a complete writ spec, with the unchanged spec and controls as the gate.

**Architecture:** Update the project primer, create a small standalone Jolt project modeled on ensemble's dependency and test-runner layout, and verify the contract locally before delegating one implementation file. Model runs are evaluation artifacts; local reproduction decides success.

**Tech Stack:** Jolt/Clojure, writ, clojure.test, Samizdat with a large turn cap.

**Spec:** `docs/superpowers/specs/2026-12-06-writ-implementation-trial-design.md`

## Global Constraints

- Trial files live under `.superpowers/sdd/`; ensemble is not modified.
- The spec and control tests cannot be weakened to accommodate a model.
- The model's implementation must recurse so `:decreases` is exercised.
- No commit or push without separate authority.

## Review Focus

- Empty or singleton ranges must produce the exact hand-computed sum.
- Contract names differ from implementation names and remain positional.
- A terminating wrong answer must fail laws, not static termination.
- A recursive call breaking the measure or next `:requires` must fail statically.
- A model response counts only after its unchanged project passes locally.

---

### Task 1: Update the writ primer

**Files:**
- Modify: `skills/writ/SKILL.md`
- Modify: `README.md` only if cross-referencing is needed

**Interfaces:**
- Produces: public authoring guidance for `:decreases` consistent with the implementation and README.

- [ ] **Step 1: Add the termination-measure section**

Document nonempty lexicographic measures, nonnegativity, caller/callee `:requires`, Nat preservation, supported arithmetic, certificate replay, structural defaults, and nested-loop/local-fn limits. Point to the public parity example.

- [ ] **Step 2: Check primer consistency**

Compare the new section with the README and measure tests. Ensure no stale advice contradicts positional binders or the arithmetic fragment.

### Task 2: Build and verify the trial project

**Files:**
- Create: `.superpowers/sdd/2026-12-06-writ-implementation-trial/project/deps.edn`
- Create: `.superpowers/sdd/2026-12-06-writ-implementation-trial/project/README.md`
- Create: `.superpowers/sdd/2026-12-06-writ-implementation-trial/project/test/trial/range_spec.clj`
- Create: `.superpowers/sdd/2026-12-06-writ-implementation-trial/project/test/trial/range_test.clj`
- Create: `.superpowers/sdd/2026-12-06-writ-implementation-trial/project/test/trial/range_wrong.clj`
- Create: `.superpowers/sdd/2026-12-06-writ-implementation-trial/project/test/trial/range_nontermination.clj`
- Create: `.superpowers/sdd/2026-12-06-writ-implementation-trial/project/test/trial/runner.clj`
- Create the reference implementation only temporarily during verification, then move it aside so models see an unwritten target

**Interfaces:**
- Produces: `(sum-between lower upper)` contract and `jolt -M:test` project gate.

- [ ] **Step 1: Write the spec before the implementation**

Specify `(sum-between lower upper)` as `(quot (* (+ lower upper) (inc (- upper lower))) 2)` for Nat arguments where lower <= upper. Use positional contract names and `:decreases [(- upper lower)]`. Include a graph and a wrong-answer-rejecting law.

- [ ] **Step 2: Verify the unwritten-spec behavior**

Run `jolt -M:test` from the project. Confirm the report says no implementation and is not `:ok`.

- [ ] **Step 3: Verify the correct reference and both controls**

Temporarily provide the recursive reference implementation. Run the full project tests: reference passes; wrong answer fails behaviorally; nontermination/precondition violation fails statically. Move the reference out of `src/trial/` before model runs.

### Task 3: Run implementation-only model trials

**Files:**
- Create per-model artifacts only under `.superpowers/sdd/2026-12-06-writ-implementation-trial/`
- Modify: tracking issue with evidence

**Interfaces:**
- Consumes: unchanged Task 2 project and updated primer.
- Produces: a judgment about implementation-following, not spec authoring.

- [ ] **Step 1: Start each Samizdat run with a large turn cap**

Give GLM and DeepSeek the primer, exact project path, and only the missing implementation task. Require recursion, no spec edits, and `jolt -M:test`. Use a large turn cap and stop runs that repeat route/distillation without producing code.

- [ ] **Step 2: Reproduce each result locally**

Review each implementation for semantic compliance and run the unchanged project tests plus both controls. Record commands, reports, turns, and workflow failures separately from model errors.

- [ ] **Step 3: Clean up and report**

Stop servers, remove temporary provider configuration and generated files created by the trials, and report which models produced correct implementations and which could not be evaluated. Do not close the tracking issue while any requested acceptance remains unmet.
