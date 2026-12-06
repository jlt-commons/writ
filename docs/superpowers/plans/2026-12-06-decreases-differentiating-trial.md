# Differentiating `:decreases` Trial and Merge Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Prove that GLM and DeepSeek can implement recursion that requires explicit termination measures, then merge the feature into local main if all feature checks pass.

**Architecture:** Add a second spec to the existing standalone trial project. Validate the old-checker rejection and new-checker acceptance before delegating one implementation file. Reproduce every model result with unchanged controls.

**Tech Stack:** Jolt/Clojure, writ, direct model calls for capability isolation, local git merge.

**Spec:** `docs/superpowers/specs/2026-12-06-decreases-differentiating-trial-design.md`

## Global Constraints

- The implementation must recurse by two; the closed formula belongs only to the spec.
- Removing `:decreases` must reject the reference implementation statically.
- Do not weaken the spec or controls to accommodate a model.
- Merge only after both models pass and the full suite has no new failures; do not push.

## Review Focus

- Singleton and boundary ranges must return the correct last included term.
- Contract names remain positional.
- Wrong answers fail behaviorally rather than statically.
- Equal-measure recursion fails statically.
- Model claims count only after local reproduction with the unchanged spec.

---

### Task 1: Verify the differentiating spec

**Files:**
- Create: `project/test/trial/twos_spec.clj`
- Create: `project/test/trial/twos_test.clj`
- Create: `project/test/trial/twos_wrong.clj`
- Create: `project/test/trial/twos_nontermination.clj`
- Temporarily create and then move aside: `project/src/trial/twos.clj`

- [ ] **Step 1: Write the spec and controls**

Specify `(sum-by-two lower upper)` as the arithmetic series with `:requires` and `:decreases [(- upper (* 2 lower))]`. Add exact examples and both failure controls.

- [ ] **Step 2: Verify the contrast**

Check no implementation, then the recursive reference. With `:decreases`, all project tests pass. Removing only `:decreases` rejects the same reference statically. Move the reference aside.

### Task 2: Run both model implementations

**Files:**
- Create per-model artifacts under the trial workspace only

- [ ] **Step 1: Give both models the same implementation-only task**

Provide the updated primer and spec. Require recursive `src/trial/twos.clj`, no closed-form shortcut, and `jolt -M:test` with a large output/turn budget.

- [ ] **Step 2: Reproduce and compare results**

Run each implementation unchanged with the spec and both controls. Record repairs separately from model failures and harness problems.

### Task 3: Merge after verification

**Files:**
- Modify: tracking issues and local git branch state only after success

- [ ] **Step 1: Run final quality gates**

Run `bin/test`, cold-load changed namespaces, inspect `git diff --check` and status. Confirm no new failures and preserve the known unrelated scan failure.

- [ ] **Step 2: Merge into local main**

Commit the approved feature and evaluation changes as appropriate, switch to local `main`, merge `verus-decreases`, and verify the merged suite. Do not push or include pre-existing untracked `blog.md` or `.beads.gate.lock`.
