(ns writ.lean.tactic.bool-reasoning-test
  "Boolean-returning functions must be provable.

   They were not. A Clojure `defn` returning `Bool` — the natural shape for a predicate —
   could not be reasoned about at all, for three compounding reasons, one per layer:

     surface  Clojure's `and`/`or` are MACROS. They expand to `(let [x c] (if x x d))`,
              which elaborates to a `Bool.rec` tree with the discriminant duplicated into a
              branch. Lean's `&&`/`||` are the FUNCTIONS `Bool.and`/`Bool.or`, and every
              Boolean simp lemma is stated about those applications — none of them can match
              a raw `Bool.rec` tree, so simp structurally unfolded it instead, and nesting
              multiplied the unfolding.

     store    the bundled Init tier carried `Bool.and_eq_true` and nothing from the `or`
              half. `(a && b) = true` split into a conjunction; `(a || b) = true` did not
              split at all. `writ.lean.attrs` drops names absent from the store without a word,
              so this was invisible.

     tactic   a Bool goal `e = false` (or `e₁ = e₂`) has no propositional structure, and the
              entire Boolean simp set is stated about `_ = true`. Nothing could get a handle
              on the goal — the same content stated as a Prop proved in milliseconds.

   The two theorems in the first deftest are the motivating case: `lexgt` is a lexicographic
   height/round/step comparison, and the two properties are what make a consensus validator
   non-slashable — at most one prevote and one precommit per height/round.

  Ported from Ansatz's test/ansatz/tactic/bool_reasoning_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.lean.test-env]
            [writ.lean.core :as a]
            [writ.lean.core-support :as fixtures]))

(clojure.test/use-fixtures :once fixtures/isolated-session)

(defn- fresh-init! []
  (binding [a/*verbose* false] (a/init! @writ.lean.test-env/env)))

(deftest and-or-elaborate-to-the-lean-functions
  (fresh-init!)
  (testing "(and)/(or) with 0 and 1 argument keep Clojure's meaning"
    (a/defn nullary-and [] Bool (and))
    (a/defn nullary-or [] Bool (or))
    (a/defn unary-or [p Bool] Bool (or p))
    (a/theorem nullary-and-true [] (= Bool (nullary-and) true) (rfl))
    (a/theorem nullary-or-false [] (= Bool (nullary-or) false) (rfl))
    (a/theorem unary-or-id [p :- Bool] (= Bool (unary-or p) p) (rfl))
    (is (a/has-constant? "nullary-and-true"))
    (is (a/has-constant? "nullary-or-false"))
    (is (a/has-constant? "unary-or-id"))))

;; Left out, since they prove by grind, which is not ported: boolean-predicates-are-provable, bool-atoms-and-combinators, decidable-equality-propagates-both-directions.
