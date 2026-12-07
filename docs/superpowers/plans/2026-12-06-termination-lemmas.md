# Termination Lemmas Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Prove nonlinear and collection termination measures for self-calls and function-tail `recur` using generated, proof-required laws and proof-namespace hints.

**Architecture:** Keep `ann :decreases` as the contract and register `decreases-via` hints in proof namespaces. Collect exact call obligations in `writ.check`, render them through a focused `writ.termination` namespace, and discharge them through the ordinary law/proof/cache/bundle pipeline in `writ.spec`.

**Tech Stack:** Jolt/Clojure, writ.check/measure/spec/prove, clojure.test, persistent Jolt nREPL.

**Spec:** `docs/superpowers/specs/2026-12-06-termination-lemmas-design.md`

## Global Constraints

- Self-calls and function-tail `recur` only; reject `loop-spec` combinations and leave mutual/local recursion unsupported.
- Generated laws always require proof, even with `{:prove false}` or `{:require :tested}`.
- Next-entry `:requires` and `Nat` preservation remain mandatory.
- Runtime counterexamples fail; unreachable generated-law hypotheses do not require witnesses.
- Fresh simultaneous substitution; every collected call receives a deterministic `f:decreases:N` identity.
- Use ordinary law traces and bundles, not a new evidence kind or external solver.
- Preserve existing linear measures, structural descent, and the known unrelated `.toUpperCase` baseline failure.
- Develop focused changes in the persistent nREPL; finish with fresh-process project gates. Do not push.

## Review Focus

- An unsupported companion obligation must be deferred, while an invalid one must fail immediately: Task 3 tests both cases.
- A function with several self-calls must not lose obligations when one call is unsupported or proved: Task 3 asserts complete ordered identities and Task 4 requires every law.
- A generated law with an unreachable guard must prove, while a reachable false measure must fail at runtime and proof: Task 4 covers both.
- Cached proofs and aliases must not bypass the proof-required flag or omit assumptions used by termination lemmas: Task 4 checks cache replay, bundles, and assumption closure.
- Lexical names matching temporary patterns and nested `let` binders must not capture during substitution: Task 2 tests generated propositions directly and Task 3 checks them through static collection.

---

### Task 1: Register and validate `decreases-via`

**Files:**
- Modify: `src/writ/spec.clj:102-111,727-759,4624-4635`
- Test: `test/writ/spec_test.clj`
- Test: `test/writ/spec_demo/termination_hint_spec.clj`
- Test: `test/writ/spec_demo/termination_hint_proof.clj`
- Modify: `docs/trusted-base.edn`
- Add: `docs/superpowers/specs/2026-12-06-termination-lemmas-design.md`
- Add: `docs/superpowers/plans/2026-12-06-termination-lemmas.md`

**Interfaces:**
- Consumes: existing `proof-of`, `lemma`, and `hint` registration.
- Produces: proof entry `:decreases-via {f hint-map}` and macro `(decreases-via f opts)`, where `opts` accepts only `:use :induct :vary :strategy :fuel` with the same validation as `hint`.

- [ ] **Step 1: Write failing registration and validation tests**

Add a spec with `(ann walk [Nat -> Nat] {:decreases [(* n n)]})` and a proof namespace containing `(decreases-via walk {:use [square-step] :induct n})`. Assert registration returns exactly `{:use '[square-step] :induct 'n}`. Assert unknown options, a non-simple function name, a duplicate declaration, and invalid hint values throw messages naming `decreases-via` and the offending value.

- [ ] **Step 2: Run the focused tests and confirm failure**

Run in nREPL: `nrepl_test` with the new test vars. Expected: `decreases-via` does not resolve and the proof entry has no `:decreases-via` map.

- [ ] **Step 3: Implement registration**

Add `decreases-via` beside `hint`, register it under `:decreases-via` with `-register-proof!`, and initialize/reset that map from `proof-of`. Reuse the existing hint-option validator rather than maintaining a second key/type table.

- [ ] **Step 4: Run focused tests and refresh the trusted hash**

Expected: all new registration and validation assertions pass; existing `hint` tests remain green. Refresh the `src/writ/spec.clj` SHA-256 and run `writ.trusted-base-test`.

- [ ] **Step 5: Commit**

```bash
git add src/writ/spec.clj test/writ/spec_test.clj test/writ/spec_demo/termination_hint_spec.clj test/writ/spec_demo/termination_hint_proof.clj docs/trusted-base.edn docs/superpowers/specs/2026-12-06-termination-lemmas-design.md docs/superpowers/plans/2026-12-06-termination-lemmas.md
git commit -m "Register decreases-via proof hints"
```

### Task 2: Render exact termination propositions

**Files:**
- Create: `src/writ/termination.clj`
- Create: `test/writ/termination_test.clj`
- Modify: `test/writ/test_runner.clj`
- Modify: `docs/trusted-base.edn`

**Interfaces:**
- Consumes: lowered AST from `writ.lower` and raw measure/contract forms.
- Produces:
  - `(form ast)` -> Clojure data for a supported lowered node, or an ex-info with `:termination/unsupported-node`.
  - `(law obligation sig)` -> `{:name :prop :explain :guard-law true :termination true :opts {:require :proved}}`.
  - Obligation shape: `{:fn f :kind :decreases|:requires|:nat :ordinal n :params [x ...] :args [ast ...] :path [[ast positive?] ...] :measures [form ...] :requires form :nat-index i}`.

- [ ] **Step 1: Write failing renderer tests**

Cover literals, refs, qualified core calls, collections, `if`, `let`, `do`, and `case`. Assert an unsupported anonymous-function node throws ex-data `:termination/unsupported-node` containing the actual `:op`.

- [ ] **Step 2: Write failing proposition tests**

For parameters `[n m]`, measures `[(* n n) (count m)]`, and actuals `[(dec n) m]`, assert `f:decreases:1` has nested `forall` binders with the signature types, the caller path and `:requires` as hypotheses, fresh simultaneous substitution, and both lexicographic cases. Include a user name `termination-temp-0` to prove no capture. Assert `:requires` and `:nat` laws use the same path and call identity.

- [ ] **Step 3: Run tests and confirm failure**

Run `jolt -M:test --run writ.termination-test` once to establish the missing-namespace baseline, then use nREPL for subsequent iterations. Expected: namespace not found.

- [ ] **Step 4: Implement `writ.termination`**

Implement the small renderer and proposition builder. Use gensymmed temporary names for simultaneous substitutions. Keep source names and path polarity intact. Construct `f:decreases:N`, `f:requires:N`, and `f:nat:N` deterministically and include the call and substituted measure in `:explain`.

- [ ] **Step 5: Run focused tests and trusted-base checks**

Expected: renderer/proposition tests pass and `writ.trusted-base-test` recognizes the new trusted namespace with its current SHA-256.

- [ ] **Step 6: Commit**

```bash
git add src/writ/termination.clj test/writ/termination_test.clj test/writ/test_runner.clj docs/trusted-base.edn
git commit -m "Render deferred termination obligations"
```

### Task 3: Collect every deferred self-call and companion obligation

**Files:**
- Modify: `src/writ/check.clj:42-52,843-944,1457-1534`
- Modify: `src/writ/measure.clj:185-252`
- Modify: `src/writ/spec.clj:2442-2472,2508-2566`
- Test: `test/writ/termination_test.clj`
- Test: `test/writ/measure_test.clj`
- Test: new deferred termination fixtures under `test/writ/spec_demo/`
- Modify: `docs/trusted-base.edn`

**Interfaces:**
- Consumes: `decreases-via` from `::proof` and `termination/law`-compatible obligation records.
- Produces:
  - dynamic `ck/*decreases-via*` (a set of function names) and `ck/*decreases-obligations*` (an atom of vectors);
  - static result `:decreases-obligations [{:fn f :ordinal n ...}]` in walk order;
  - `measure/check-companions!` with the existing next-`:requires` and `Nat` behavior, and ex-data `:measure/unsupported` only for translation-unsupported forms.

- [ ] **Step 1: Write failing collection tests**

Use one function with two named self-calls and one function-tail `recur`. Assert static checking returns three obligations in source walk order with ordinals 1, 2, 3, exact branch polarity, actual arguments, and `(* n n)` intact. Include nested `let` and a temporary-looking user name. Assert a `loop-spec` combination names both features in its error.

- [ ] **Step 2: Write failing companion tests**

Assert a false next-entry `:requires` and a negative next `Nat` argument fail immediately. Assert an unsupported companion expression produces a deferred `:requires` or `:nat` obligation rather than disappearing or downgrading an invalid proof result. Assert existing linear `measure/check!` callers retain their results.

- [ ] **Step 3: Run tests and confirm failure**

Expected: no obligations are returned and `loop-spec`/`decreases-via` is not yet rejected as a combination.

- [ ] **Step 4: Implement companion separation and unsupported classification**

Extract the companion portion of `measure/check!` without changing its public behavior. Mark only unsupported translation failures with `:measure/unsupported`; do not catch or reinterpret solver-invalid, unknown, certificate, unknown-name, or type errors.

- [ ] **Step 5: Implement collection in `writ.check` and `static-check`**

Skip linear measure validation only for functions in `*decreases-via*`. At each named self-call or function-tail `recur`, collect the decrease obligation. Run companion checks; if and only if unsupported translation is thrown, collect the companion obligation(s) for the ordinary prover. Return the atom's ordered contents from `static-check`. Validate declarations against measures, target functions, `loop-spec`, and the presence of at least one self-call.

- [ ] **Step 6: Run focused tests and refresh trusted hashes**

Expected: all collection, companion, existing measure, and existing loop tests pass. Refresh changed trusted SHA-256 values and run `writ.trusted-base-test`.

- [ ] **Step 7: Commit**

```bash
git add src/writ/check.clj src/writ/measure.clj src/writ/spec.clj test/writ/termination_test.clj test/writ/measure_test.clj test/writ/spec_demo/termination_* docs/trusted-base.edn
git commit -m "Collect deferred recursive termination obligations"
```

### Task 4: Require proofs, replay evidence, and handle unreachable paths

**Files:**
- Modify: `src/writ/spec.clj:1875-1960,2508-2566,5480-5906,7154-7500`
- Test: `test/writ/termination_test.clj`
- Test: `test/writ/bundle_test.clj`
- Test: `test/writ/spec_demo/termination_square.clj`
- Test: `test/writ/spec_demo/termination_square_spec.clj`
- Test: `test/writ/spec_demo/termination_square_proof.clj`
- Test: `test/writ/spec_demo/termination_count.clj`
- Test: `test/writ/spec_demo/termination_count_spec.clj`
- Test: `test/writ/spec_demo/termination_count_proof.clj`
- Modify: `docs/trusted-base.edn`

**Interfaces:**
- Consumes: static `:decreases-obligations`, proof-entry `:decreases-via`, and `(termination/law obligation sig)`.
- Produces: generated laws in the ordinary `laws` vector, with their hint maps merged by generated law name; report/evidence records retain `:termination true` and `:require :proved`.

- [ ] **Step 1: Add failing nonlinear and collection end-to-end specs**

For `walk`, use measure `(* n n)` and a call to `walk 0` under `pos?`; prove the zero-square decrease with a proof-namespace lemma. For `walk-list`, use `(count xs)` and `rest` under `seq`; prove decrease with the collection lemma. Assert each report is `:ok`, every generated law is `:proved`, and the report names all expected `f:decreases:N` laws.

- [ ] **Step 2: Add failing downgrade and unreachable-path tests**

Assert a missing lemma, an unproved lemma, a wrong implementation, `{:prove false}`, and global `{:require :tested}` leave the generated obligation `:unproved` or `:failed` and the report not `:ok`. Add a function with an unreachable recursive branch: its generated law must prove despite zero runtime hypotheses. Add a reachable false measure: a concrete runtime counterexample remains a failure even if proof search is stubbed to return success.

- [ ] **Step 3: Run tests and confirm failure**

Expected: nonlinear/collection measures fail static arithmetic translation, no generated laws run, and unreachable hypotheses are treated as ordinary starvation.

- [ ] **Step 4: Integrate generated laws and hints**

After static checking, append `(termination/law ...)` records before runtime testing. Qualify them like other laws, bypass target-call vacuity only through `:guard-law`, and exclude `:termination` laws from impostor adequacy. Merge each function's `decreases-via` hint map into `::hints` under every generated law name. Preserve `:require :proved` even when proof is disabled globally.

- [ ] **Step 5: Preserve unreachable-path semantics**

When `test-law` returns `:no-hypothesis` for a `:termination` law, convert only that outcome to a tested result with zero held trials and a diagnostic marker such as `:unreachable-path true`. Do not alter concrete counterexamples or non-termination laws. Ensure proof finalization does not demand a hypothesis witness for that marker.

- [ ] **Step 6: Verify cache, bundle, and assumptions**

Run a spec twice with cache enabled and assert the second law proofs replay. Export its bundle, assert every generated law replays, tamper one trace and assert rejection. Include a proof-namespace assumption and assert its `assumptions-used` closure survives report and bundle replay.

- [ ] **Step 7: Run focused and regression suites**

Expected: termination, measure, loop, ensures, proof, record, reuse, and bundle suites pass. No non-termination law gains the unreachable-hypothesis exemption. Refresh the `src/writ/spec.clj` trusted hash and run `writ.trusted-base-test`.

- [ ] **Step 8: Commit**

```bash
git add src/writ/spec.clj test/writ/termination_test.clj test/writ/bundle_test.clj test/writ/spec_demo/termination_* docs/trusted-base.edn
git commit -m "Prove deferred termination obligations"
```

### Task 5: Document, review, and merge decision

**Files:**
- Modify: `README.md`
- Modify: `skills/writ/SKILL.md`
- Modify: `docs/trusted-base.md`
- Modify: `docs/trusted-base.edn`
- Modify: tracking issue `writ-6yd.2`

**Interfaces:**
- Consumes: the completed public syntax and proof/report behavior.
- Produces: user documentation, a clean independent review, and a local merge decision.

- [ ] **Step 1: Document syntax and failure modes**

Add a complete nonlinear/collection example showing `ann`, `proof-of`, `lemma`, and `decreases-via`. Explain generated law names, proof-required behavior, unreachable paths, companion checks, and the explicit `loop-spec` limitation. Update the trusted-base explanation for obligation rendering and collection.

- [ ] **Step 2: Run final verification**

Use nREPL for the focused namespace, then run cold loads and:

```bash
jolt -M:test --run writ.termination-test writ.measure-test writ.loop-test writ.bundle-test writ.trusted-base-test
bin/test
git diff --check
```

Expected: all focused tests pass. The full suite has no new failures beyond the known `.toUpperCase` scan diagnostic. Refresh all changed trusted hashes and rerun `writ.trusted-base-test`.

- [ ] **Step 3: Request independent whole-change review**

Review substitution capture, complete call collection, branch polarity, unsupported-vs-invalid companion handling, proof downgrade paths, unreachable hypotheses, cache/bundle replay, and compatibility. Fix every Critical/Important finding through a failing-first regression and rerun affected gates.

- [ ] **Step 4: Close and merge if accepted**

Update `writ-6yd.2` with evidence. Close it only after a clean review, and merge into local `main` only with user approval. Do not push.
