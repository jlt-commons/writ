# Explicit Syntactic Triggers Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add validated single/multi-key syntactic triggers to collection quantifiers with path-specific tuples, coverage errors, and profiles.

**Architecture:** Preserve a tagged `trigger` call into symbolic evaluation, match normalized key shapes in a focused matcher, and integrate path-specific family selection into `writ.prove.symbolic`. Keep runtime results and untriggered behavior unchanged.

**Tech Stack:** Jolt/Clojure, writ.spec/prove.symbolic, clojure.test, persistent Jolt nREPL.

**Spec:** `docs/superpowers/specs/2026-12-06-explicit-triggers-design.md`

## Global Constraints

- Collection views only; no top-level law triggers or expression inversion.
- Keys, not predicate elements; normalized syntactic matching only.
- Direct whole-body tags only; one identical tag per path-specific family.
- Repeated variables require solver-proved equality; undecided equality is rejected.
- Malformed patterns fail immediately; no-match is unproved after fixed point, caps report saturation first.
- Runtime bodies and untriggered instantiation remain unchanged; no proof bypass.
- Use the persistent nREPL and merge locally only with approval; do not push.

## Review Focus

- Compound patterns must not be evaluated or inverted: Task 2 uses a key whose function throws if called.
- Repeated variables and captured values must not create unchecked equality assumptions: Task 2 tests proved, different, and undecided equality.
- Inner tuples must stay with the outer instance that created them: Task 3 uses two outer keys with different captured environments and forbids cross-pairing.
- Malformed patterns must not fall through to other proof strategies: Task 3 asserts a dedicated failure with rewriting stubbed to succeed if called.
- No-match and cap verdicts must remain distinct in reports and cached results: Task 3 checks both and replays them.

---

### Task 1: Preserve and validate inline trigger tags

**Files:**
- Modify: `src/writ/spec.clj` and `docs/trusted-base.edn`
- Modify: `src/writ/prove/symbolic.clj` and `docs/trusted-base.edn`
- Create: `test/writ/trigger_test.clj`
- Modify: `test/writ/test_runner.clj`

**Interfaces:**
- Consumes: existing spec macros and symbolic `core*` evaluation.
- Produces: `(trigger patterns body)` and runtime `(-trigger patterns body)`; symbolic values may carry `:trigger` with quoted pattern vectors.

- [ ] **Step 1: Write failing surface tests**

Assert `(trigger [[x]] (f x))` evaluates to `(f x)`, preserves the quoted pattern in symbolic evaluation, and rejects empty alternatives, non-vector patterns, and empty pattern vectors. Assert a tag nested in `if`, `let`, or a called helper is rejected when a quantified predicate is built.

- [ ] **Step 2: Run tests and confirm failure**

Run `jolt -M:test --run writ.trigger-test`; expected namespace/vars missing. Continue subsequent iterations in nREPL.

- [ ] **Step 3: Implement the tagged surface**

Add `trigger` and `-trigger` with runtime identity behavior and symbolic annotation. Validate direct whole-body placement when the predicate is constructed; do not implement matching yet. Refresh trusted hashes and add the test namespace to the runner.

- [ ] **Step 4: Run focused tests and commit**

Expected: surface tests and trusted-base pass.

```bash
git add src/writ/spec.clj src/writ/prove/symbolic.clj test/writ/trigger_test.clj test/writ/test_runner.clj docs/trusted-base.edn docs/superpowers/specs/2026-12-06-explicit-triggers-design.md docs/superpowers/plans/2026-12-06-explicit-triggers.md
git commit -m "Add trigger annotation surface"
```

### Task 2: Implement pure syntactic key matching

**Files:**
- Create: `src/writ/trigger.clj`
- Modify: `docs/trusted-base.edn`
- Modify: `test/writ/trigger_test.clj`

**Interfaces:**
- Consumes: normalized symbolic keys and captured environments.
- Produces:
  - `(match-term pattern key env)` -> binding map or nil;
  - `(match-pattern terms keys env)` -> consistent binding map or nil;
  - `(covered? patterns levels)` -> boolean, with unknown-name/effect errors carrying `:trigger/error`.

- [ ] **Step 1: Write failing matcher tests**

Cover constants, variables, compound shapes, alternatives, repeated indices, captured values, and missing levels. Use a compound function value that throws if invoked and assert matching never calls it. Require repeated-variable equality to return only consistent bindings and undecided equality to reject rather than assume.

- [ ] **Step 2: Run tests and confirm failure**

Expected: `writ.trigger` does not exist.

- [ ] **Step 3: Implement the matcher**

Match folded key syntax recursively without invoking functions. Bind indices consistently, compare captured values using the supplied symbolic equality result, and validate coverage and pure known names. Keep matching independent of the evaluator so all edge cases are exercised directly.

- [ ] **Step 4: Run focused tests and commit**

Expected: matcher tests and trusted-base pass.

```bash
git add src/writ/trigger.clj test/writ/trigger_test.clj docs/trusted-base.edn
git commit -m "Match syntactic trigger patterns"
```

### Task 3: Instantiate path-specific families and report verdicts

**Files:**
- Modify: `src/writ/prove/symbolic.clj:1128-1153,1322-1403`
- Modify: `src/writ/spec.clj` for verdict text and cache identity
- Modify: `docs/trusted-base.edn`
- Modify: `test/writ/trigger_test.clj`
- Modify: `test/writ/symbolic_test.clj`

**Interfaces:**
- Consumes: symbolic `:trigger` values and `(match-term ...)`, `(match-pattern ...)`, `(covered? ...)`.
- Produces: path-specific family metadata on quantified tests, filtered tuple instantiation, dedicated malformed/no-match outcomes, and trigger profile entries.

- [ ] **Step 1: Write failing selection and family tests**

Show single-key selection and alternative unions, multi-key tuples, and two outer instances whose inner quantifiers must never cross-pair. Assert sibling quantifiers do not merge and different tags in one family fail. Include repeated indices with proved and undecided equality.

- [ ] **Step 2: Write failing verdict/profile tests**

Assert malformed patterns fail immediately even with rewriting stubbed to succeed. Assert a valid no-match reaches dedicated `:unproved` after fixed point, while caps report saturation. Assert profiles contain trigger alternatives, selected counts, and loop warnings, and cached results preserve the verdict.

- [ ] **Step 3: Run tests and confirm failure**

Expected: every ground key is instantiated and no trigger metadata/verdict exists.

- [ ] **Step 4: Implement family construction and filtered instantiation**

Discover tags before selecting instances, attach each inner quantifier to its creating outer instance and captured environment, validate identical tags and coverage, and match only co-occurring tuples. Exclude totality probes/unrelated witnesses from candidates. Preserve existing behavior without a tag.

- [ ] **Step 5: Implement verdicts and profiles**

Distinguish malformed, no-match, and saturation outcomes without fallback to untriggered strategies. Include trigger shape and selected examples in profiles and cache identity. Refresh trusted hashes.

- [ ] **Step 6: Run focused and regression suites and commit**

Expected: trigger/symbolic/proof/bundle/trusted-base suites pass, with no change to ordinary quantifier tests.

```bash
git add src/writ/prove/symbolic.clj src/writ/spec.clj test/writ/trigger_test.clj test/writ/symbolic_test.clj docs/trusted-base.edn
git commit -m "Instantiate explicit trigger patterns"
```

### Task 4: Document, review, and merge decision

**Files:**
- Modify: `README.md`
- Modify: `skills/writ/SKILL.md`
- Modify: `docs/trusted-base.md`
- Modify: tracking issue `writ-6yd.4`

**Interfaces:**
- Consumes: completed public syntax, matching, and verdict behavior.
- Produces: documentation, independent review, and local merge decision.

- [ ] **Step 1: Document syntax and restrictions**

Show single, alternative, and multi-key examples. Explain key syntax, no inversion, direct-body tags, path-specific families, repeated equality, no-match versus saturation, and profiles.

- [ ] **Step 2: Run final verification**

```bash
jolt -M:test --run writ.trigger-test writ.symbolic-test writ.proof-test writ.bundle-test writ.trusted-base-test
bin/test
git diff --check
```

Expected: no new failure beyond the known `.toUpperCase` scan diagnostic. Cold-load changed namespaces.

- [ ] **Step 3: Request independent review**

Check family construction, captured environments, matching/equality, no inversion, verdict/cache semantics, and compatibility. Fix Critical/Important findings through failing-first regressions and rerun the full gate; record deferred minors.

- [ ] **Step 4: Close and merge if accepted**

Update and close `writ-6yd.4` after clean review, merge into local `main` with user approval, and do not push.
