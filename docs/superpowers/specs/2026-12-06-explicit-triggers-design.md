# Explicit syntactic triggers for collection quantifiers

## Intent

Writ's symbolic evaluator instantiates collection quantifiers at every key the
surrounding formula reads. Explicit triggers should let a spec select useful
key shapes without changing runtime predicates or creating a general
pattern-inversion solver. This increment adds validated single- and multi-key
syntactic triggers to the existing collection-view engine.

The scope is `every?`, `some?`, `filter`, mapped/filtered views, and their
negations. Top-level law/lemma quantifiers are outside this increment.

## Semantic choices made with the user

- Pattern variables denote **keys**, not the elements passed to predicates.
- Patterns match normalized key syntax; the engine never evaluates or inverts a
  compound pattern to discover keys.
- `trigger` wraps the whole predicate body directly, not a helper or branch.
- Nested families are path-specific, not a global Cartesian product of all
  dynamically discovered quantifiers.
- Repeated variables require solver-proved key equality; undecided equality is
  not accepted.
- Malformed patterns fail immediately. A well-formed trigger with no match is a
  dedicated unproved result after a fixed point, unless an instance cap is hit
  first.

## Goals

- Single-key patterns, multi-key tuple patterns, and alternative patterns.
- Consistent repeated-variable bindings and solver-proved equality.
- Validated index coverage, lexical names, and legal key-tuple sites.
- Path-specific nested tuples that preserve each outer instance's environment.
- Optional profiles showing trigger shapes, selected tuples, and loop warnings.
- Untriggered behavior, runtime semantics, checked traces, and evidence levels
  remain unchanged.

## Non-goals

- No evaluated or inverted patterns, top-level law triggers, external solver,
  or arbitrary new keys introduced by a trigger.
- No tags inside called helpers, `if`/`let` branches, or view filter/map code.
- No global family merging across unrelated dynamic instances, and no union of
  different tags in one family.
- No treating a matching-loop warning as a proof or a certain bug.

## Approaches

### Inline tagged syntactic trigger (chosen)

```clojure
(every? (fn [x]
          (trigger [[(index-of x)] [(composite-key x)]]
            (valid? x)))
  xs)
```

The macro emits a tagged helper call with quoted patterns. Runtime returns the
body unchanged. Symbolic evaluation retains the patterns.

### Law-level hints

Hints cannot identify anonymous or nested uses reliably. Rejected.

### Evaluated/inverted patterns

This would require a different solver and unclear nested-family semantics.
Rejected.

## Spec surface

`trigger` takes a nonempty vector of alternative pattern vectors and a body:

```clojure
(trigger [pattern-1 pattern-2 ...] body)
```

A one-term vector is a single-key trigger. Several terms form a tuple trigger;
several vectors are alternatives. `trigger` must be the predicate's entire
body, and one family must have exactly one tag shared by all its evaluations.

Patterns may use quantified indices and names in lexical scope. Every
alternative must mention at least one index and cover every level of its
family. A compound term such as `(f x)` matches only a key with the same
normalized function and argument shapes; it does not call `f` or solve for an
inverse. Constants match themselves. Unknown names and effectful forms are
rejected.

Examples of malformed patterns:

```clojure
(trigger [] body)                  ; no alternatives
(trigger [[(f x)]] [])             ; no quantified index
(trigger [[(f x) (g x)]] body)     ; missing a family level
(trigger [[x] [y]] body)           ; different tags in one family
```

## Families and tuple construction

A family is a path-specific chain of collection quantifiers created while
instantiating an outer predicate. Each inner quantifier belongs to the dynamic
instance that created it and captures that instance's environment. Nesting
through a direct predicate body counts; unrelated quantifiers at the same
depth, sibling branches, and helper/view pipelines do not merge into one
family.

Every family member and its trigger tag is discovered before instantiation.
Different tags in one family are rejected rather than unioned. A tag discovered
late cannot retroactively constrain an earlier level.

For each alternative, candidates come only from key tuples co-occurring on the
same dynamic path. They are not the Cartesian product of all keys seen anywhere.
Each pattern term is matched against the normalized key at its level:

- A quantified index binds to that key and must have the same binding on every
  repetition.
- Constants and compound shapes match recursively using the engine's normal
  folded representation.
- Lexical names use their captured symbolic values.
- Repeated indices require solver-proved key equality. An undecided equality is
  not a match and is never converted into an unchecked assumption.

Only matching tuples instantiate the test. The current witness for a genuinely
negated occurrence participates as it does today; totality probes and unrelated
fresh witnesses do not create new trigger candidates. Round and instance caps
still apply.

With no tag, the current instantiate-at-every-key behavior is unchanged.

## Verdicts and diagnostics

Malformed patterns fail the relevant law immediately with a dedicated error and
do not fall through to rewriting, induction, or untriggered instantiation:

- `trigger has no alternatives`
- `trigger has no quantified index`
- `trigger pattern has 2 term(s), but this family has 3 levels`
- `trigger alternative does not cover index y`
- `trigger pattern names unknown value k`
- `different trigger tags in one quantifier family`

A well-formed trigger with no legal tuple is a dedicated `:unproved` result
after the engine reaches a fixed point. It shows the alternatives and available
key shape and does not claim a runtime counterexample. Reaching an instance or
round cap first instead reports saturation with the trigger shape. Replay and
cache behavior preserve these distinctions; a malformed cached failure is not
silently bypassed.

Profiles include each trigger alternative, selected-tuple count, generation,
and a few example tuples. Successive integer keys retain the matching-loop
warning, which remains review guidance rather than a verdict.

## Verification

Add focused tests for:

- runtime body results and pattern preservation;
- single-key selection, alternative unions, and compound syntactic shapes;
- no evaluation or inversion of compound patterns;
- multi-key tuple selection and repeated-index equality, including an
  undecided equality being rejected rather than assumed;
- path-specific nested tuples with different captured outer environments;
- sibling quantifiers not merging, and different tags in one family failing;
- missing indices, unknown names, malformed vectors, and effectful terms;
- no-match versus saturation verdicts and cache replay;
- untriggered behavior and existing profiles remaining unchanged;
- profile trigger shapes, selected counts, and loop warnings;
- the full suite having no new failure beyond the known `.toUpperCase` scan
  diagnostic.

Use the persistent nREPL, then fresh-process focused/full suites and an
independent review of family construction, capture, syntactic matching,
equality, coverage verdicts, and compatibility. Merge locally only with user
approval; do not push.
