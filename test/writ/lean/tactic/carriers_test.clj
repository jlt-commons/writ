(ns writ.lean.tactic.carriers-test
  "The arithmetic tactics on carriers other than Nat.

   - `decide` synthesizes against Lean's @[instance] registry, not name-guessing, so
     `Nat.decLe` is found for `(2 : Nat) ≤ 3`.
   - `omega` handles Nat and Int.

   Ansatz runs this file against its Mathlib store; writ has Init only, so the norm_num,
   positivity and Real cases (Mathlib's carriers and tactics) are left out.

  Ported from Ansatz's test/ansatz/tactic/carriers_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.core-support :as fixtures]
            [writ.lean.test-env]))

(use-fixtures :once fixtures/isolated-session
  (fn [f] (binding [a/*verbose* false] (a/init! @writ.lean.test-env/env) (f))))

(deftest decidable-relations-resolve-through-the-registry
  (a/theorem nat-le-decide [] (<= Nat 2 3) (decide))
  (is (a/has-constant? "nat-le-decide")))

(deftest omega-handles-nat-and-int
  (a/theorem omega-nat [n :- Nat] (<= Nat n (+ n 1)) (omega))
  (a/theorem omega-int [a :- Int] (<= Int a (+ a 1)) (omega))
  (is (a/has-constant? "omega-int")))
