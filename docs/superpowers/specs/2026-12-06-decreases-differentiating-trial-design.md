# Differentiating `:decreases` trial and merge gate

## Intent

Prove that models can implement a function whose termination genuinely needs
writ's new explicit-measure feature, rather than recursion accepted by the old
structural checker. A successful trial, with the rest of the feature evidence,
is the user's condition for merging `verus-decreases` into local `main`.

## Contract

Implement `(sum-by-two lower upper)`, summing `lower, lower+2, lower+4, ...`
through `upper`, for `Nat` inputs with `<= lower upper`.

The annotation has positional `:requires` names and
`:decreases [(- upper lower)]`. The implementation must recurse by
`(+ lower 2)`, which the structural checker cannot accept. The exact behavioral
law compares the result with this closed-form model, where `n` is the number of
terms:

```clojure
(let [n (inc (quot (- upper lower) 2))]
  (* n (+ lower (dec n))))
```

The graph uses one Nat data-flow state. Examples include 0->0, 1->1, 1->3,
1->9, and 2->4.

## Verification and controls

- The spec alone reports no implementation.
- A recursive reference passes with `:decreases`.
- Removing only `:decreases` makes the same implementation fail statically.
- A terminating wrong-answer control fails the behavioral law.
- An equal-measure recursive control fails statically.
- GLM and DeepSeek receive the updated primer and unchanged project, implement
  only the missing recursive target, and their results are reproduced locally.

## Scope and merge

The trial remains in the ignored existing project. The spec and controls may
not be weakened to accommodate a model. Model code must recurse; the closed
formula may appear only in the spec's model.

If both models pass and the full writ suite has no new failures, merge the
feature branch into local `main` as the user authorized. Do not push without a
separate explicit request. Preserve and report the pre-existing unrelated
`.toUpperCase` scan-diagnostic failure rather than fixing it in this feature.
