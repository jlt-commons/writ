# Lightweight `recommends` Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add execution-triggered `recommends` checks for spec helpers with precise invalid-call diagnostics and no proof-semantics changes.

**Architecture:** Register recommendations with the spec, validate helper shape before checks, and wrap recommended helpers through the existing var-restoration mechanism. Reuse current law/example error reporting and `plan` output rather than adding a new evidence path.

**Tech Stack:** Jolt/Clojure, writ.spec, clojure.test, persistent Jolt nREPL.

**Spec:** `docs/superpowers/specs/2026-12-06-recommends-design.md`

## Global Constraints

- Execution-triggered checks only; no symbolic recommendation obligations or new law status.
- Check only helper calls reached by `check`, `check!`, `instrument`, or `vet`.
- Target `:requires`, proofs, evidence levels, and impostor checks remain unchanged.
- Restore every wrapped var on success and failure, including nested checks and `unstrument`.
- Preserve the known unrelated `.toUpperCase` scan-diagnostic baseline failure.
- Develop in the persistent nREPL and merge locally only with user approval; do not push.

## Review Focus

- A helper or predicate that throws must remain a failure and still restore the original var: Task 2 tests both.
- Nested checks and pre-existing caller instrumentation must not double-wrap or lose the original helper: Task 2 exercises nesting and `instrument`/`unstrument`.
- An unused recommendation must not reject an otherwise valid spec: Task 2 includes an unused helper.
- An invalid helper call in unwritten-code vetting must fail before implementation: Task 2 checks `vet` directly.
- A false predicate must identify the helper, actual arguments, predicate, and caller law: Task 2 asserts the complete message.

---

### Task 1: Register and display recommendations

**Files:**
- Modify: `src/writ/spec.clj:114-137,450-472,3960-3980`
- Modify: `docs/trusted-base.edn`
- Test: `test/writ/spec_test.clj`
- Test: `test/writ/spec_demo/recommend_shapes_spec.clj`

**Interfaces:**
- Consumes: existing spec registration and `plan`.
- Produces: `(recommends helper [args] predicate)` and registry `:recommends {helper {:params [args] :test predicate}}`.

- [ ] **Step 1: Write failing registration tests**

Register `(recommends drop-last* [xs] (seq xs))` and assert the exact registry entry and `plan` text. Assert non-simple helper names, duplicate declarations, non-vector/duplicate/non-simple binders, and malformed declarations throw messages naming `recommends` and the offending value.

- [ ] **Step 2: Run tests and confirm failure**

Run the new vars in nREPL. Expected: `recommends` does not resolve and no registry entry exists.

- [ ] **Step 3: Implement registration and `plan` output**

Add the macro and `:recommends` registration, rejecting duplicate helper declarations. Print each recommendation as `recommends helper [args] predicate`. Do not add runtime behavior in this task.

- [ ] **Step 4: Run focused tests and refresh trusted hashes**

Expected: registration and plan tests pass. Refresh `src/writ/spec.clj` and run `writ.trusted-base-test`.

- [ ] **Step 5: Commit**

```bash
git add src/writ/spec.clj test/writ/spec_test.clj test/writ/spec_demo/recommend_shapes_spec.clj docs/trusted-base.edn docs/superpowers/specs/2026-12-06-recommends-design.md docs/superpowers/plans/2026-12-06-recommends.md
git commit -m "Register helper recommendations"
```

### Task 2: Check reached helper calls and restore instrumentation

**Files:**
- Modify: `src/writ/spec.clj:4623-4835,6556-6696`
- Modify: `docs/trusted-base.edn`
- Test: `test/writ/spec_test.clj`
- Test: `test/writ/vet_test.clj`
- Test: `test/writ/spec_demo/recommend_drop_spec.clj`
- Test: `test/writ/spec_demo/recommend_vet_spec.clj`

**Interfaces:**
- Consumes: registry `:recommends`, spec `::ns`, existing `originals`, `wrap!`, `unwrap!`, and `vet`.
- Produces: check-time validation of helper existence/arity and wrapper functions that return the original result or throw recommendation ex-info.

- [ ] **Step 1: Write failing valid/invalid call tests**

Use `(recommends drop-last* [xs] (seq xs))` in a spec with one valid and one invalid law. Assert valid results are unchanged and the invalid law fails with `drop-last*`, `[]`, `(seq xs)`, and its law name. Add a predicate that throws and assert failure, not success. Include an unused recommendation and assert no effect.

- [ ] **Step 2: Write failing helper validation and restoration tests**

Assert unknown helpers and arity mismatches produce actionable errors. Nest a spec check inside an existing instrumented helper, then assert success/failure paths restore the exact original var root. Assert `instrument` applies recommendations and `unstrument` restores them. Add `vet` coverage showing an invalid helper call in an example is rejected before implementation.

- [ ] **Step 3: Run tests and confirm failure**

Expected: invalid helper calls currently succeed or produce unrelated errors, and `vet` does not enforce the recommendation.

- [ ] **Step 4: Implement validation and helper wrapping**

Before running checks, resolve each helper in the spec namespace and validate function existence and declared arity. Extend `wrap!` to store the helper var root and install a wrapper that evaluates the original helper and predicate, preserving original exceptions and reporting predicate exceptions with arguments. Use `unwrap!` unchanged for restoration and apply the same wrapping inside `vet` with `finally`.

- [ ] **Step 5: Run focused tests and refresh trusted hashes**

Expected: all new spec/vet tests pass, existing instrumentation and proof tests remain green, and the trusted manifest matches.

- [ ] **Step 6: Commit**

```bash
git add src/writ/spec.clj test/writ/spec_test.clj test/writ/vet_test.clj test/writ/spec_demo/recommend_*.clj docs/trusted-base.edn
git commit -m "Check helper recommendations during evaluation"
```

### Task 3: Document, review, and merge decision

**Files:**
- Modify: `README.md`
- Modify: `skills/writ/SKILL.md`
- Modify: `docs/trusted-base.md` if the trust explanation needs helper instrumentation named
- Modify: tracking issue `writ-6yd.3`

**Interfaces:**
- Consumes: the completed runtime behavior and diagnostics.
- Produces: public documentation, independent review, and local merge decision.

- [ ] **Step 1: Document the declaration and scope**

Add a complete helper example, the invalid-call message, and explicit statements that unused helpers are unchecked, no proof obligations are generated, target `:requires` is unchanged, and `instrument`/`vet` participate.

- [ ] **Step 2: Run final verification**

```bash
jolt -M:test --run writ.spec-test:0/2 writ.spec-test:1/2 writ.vet-test writ.proof-test writ.trusted-base-test
bin/test
git diff --check
```

Expected: only the known `.toUpperCase` scan failure remains. Cold-load `writ.spec` and refresh trusted hashes before the trusted-base run.

- [ ] **Step 3: Request independent review**

Check wrapper restoration, nested checks, predicate exceptions, helper validation, `vet`, and unchanged proof semantics. Fix Critical/Important findings through failing-first regressions and rerun the full gate; record deferred minors explicitly.

- [ ] **Step 4: Close and merge if accepted**

Update and close `writ-6yd.3` only after clean review, merge into local `main` with user approval, and do not push.
