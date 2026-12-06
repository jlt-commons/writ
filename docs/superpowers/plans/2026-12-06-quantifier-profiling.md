# Quantifier Profiling Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add opt-in per-quantifier instantiation profiles and bounded matching-loop warnings without changing proof outcomes.

**Architecture:** Instrument the existing symbolic state during `instantiate!`, summarize it after symbolic evaluation, and propagate an opt-in `:profile` value into law and text reports. Do not alter generated formulas or certificates.

**Tech Stack:** Jolt/Clojure, writ symbolic evaluator and clojure.test.

**Spec:** `docs/superpowers/specs/2026-12-06-quantifier-profiling-design.md`

## Global Constraints

- Profiling is opt-in with `{:profile true}`; default reports are unchanged.
- No changes to proof semantics, cache keys, or bundle encoding.
- Numeric-loop output is a warning sign, never a claim of actual nontermination.
- Preserve the known unrelated `.toUpperCase` baseline failure.

## Review Focus

- Profiling on/off must produce identical formulas and solver results.
- Nested quantified tests retain generation.
- Saturation requires pending work at a cap, not merely reaching it.
- Display is bounded even with many quantified tests and keys.
- Default reports contain no profile payload or text.

---

### Task 1: Record instantiation profiles

**Files:**
- Modify: `src/writ/prove/symbolic.clj`
- Test: `test/writ/symbolic_test.clj`
- Modify: `docs/trusted-base.edn` after semantic review

**Interfaces:**
- Produces: profile data on symbolic evaluation results without changing `:formula` or `:decls`.

- [ ] **Step 1: Write failing profile tests**

Use real quantified map/vector fixtures to assert per-test counts, bounded example keys, generation, saturation, and successive-index warnings. Assert the formula/decls are identical with profiling enabled and disabled.

- [ ] **Step 2: Run focused tests and confirm failure**

Run `jolt -M:test --run writ.symbolic-test` and confirm the new profile assertions fail.

- [ ] **Step 3: Instrument symbolic state**

Record instance rounds and pending work in `instantiate!`. Summarize counts, bounded examples, generation, saturation, and conservative successive-index warnings without changing generated formulas.

- [ ] **Step 4: Run focused tests and refresh trusted hashes**

Run the focused tests, review the semantic boundary, update affected trusted-base hashes, and run `writ.trusted-base-test`.

### Task 2: Expose opt-in reports

**Files:**
- Modify: `src/writ/spec.clj`
- Modify: `README.md`
- Test: `test/writ/spec_test.clj` or symbolic integration tests
- Modify: `docs/trusted-base.edn`

**Interfaces:**
- Consumes: Task 1 profile data.
- Produces: `check` option `{:profile true}` and bounded per-law text output.

- [ ] **Step 1: Write failing report tests**

Assert `{:profile true}` includes per-law profiles and top-count text, while default report maps and messages have no profile payload or text.

- [ ] **Step 2: Implement propagation and formatting**

Attach profiles to law results only when requested. Show at most five quantifiers by count, plus saturation and warning notes. Exclude profiles from cache keys and bundles.

- [ ] **Step 3: Document and verify**

Document the option and warning semantics. Run focused tests, the full suite, cold loads, and `git diff --check`; record the known unrelated baseline failure.

### Task 3: Independent review and merge decision

**Files:**
- Modify: tracking issues and local branch state

- [ ] **Step 1: Request a fresh whole-change review**

Review correctness, no-semantic-change evidence, diagnostics, and report compatibility. Fix Critical/Important findings through failing-first regressions.

- [ ] **Step 2: Close tracking and merge if accepted**

Close the profiling issue only after evidence is green, then merge into local main if the user accepts the result. Do not push without separate authority.
