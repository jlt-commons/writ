(ns writ.lean.tactic.sorry-test
  "`sorry` and `admit`, as in Lean v4.33.1; reference: test/lean/sorry.lean.

  Ported from Ansatz's test/ansatz/tactic/sorry_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.string :as str]
            [writ.lean.core :as a]
            [writ.lean.core-support :as fixtures]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.test-env]))

(use-fixtures :once fixtures/isolated-session
  (fn [f] (binding [*ns* (the-ns 'writ.lean.tactic.sorry-test) a/*verbose* false]
            (a/init! @writ.lean.test-env/env) (f))))

(defn- prove
  "Prove a theorem; return the warnings it printed."
  [nm params goal tactics]
  (let [err (java.io.StringWriter.)]
    (binding [*err* err] (a/prove-theorem nm params goal tactics))
    (str err)))

(defn- value [nm] (:value (env/lookup (a/env) (name/from-string (str nm)))))

(deftest sorry-closes-the-goal-and-warns
  (testing "the tactic"
    (is (str/includes? (prove 'sorry-closes '[] '(= Nat 1 2) '[(sorry)])
                       "declaration uses `sorry`: sorry-closes"))
    (is (e/uses-const? (value 'sorry-closes) (name/from-string "sorryAx"))))
  (testing "admit is a synonym"
    (is (str/includes? (prove 'admit-closes '[] '(= Nat 1 2) '[(admit)])
                       "declaration uses `sorry`")))
  (testing "the term, at the goal's type"
    (is (str/includes? (prove 'term-sorry '[n :- Nat] '(= Nat (+ n 0) n) '[(exact sorry)])
                       "declaration uses `sorry`")))
  (testing "a proof without sorry does not warn"
    (is (= "" (prove 'no-sorry '[n :- Nat] '(= Nat n n) '[(rfl)])))))

(deftest each-sorry-is-unique
  (testing "Lean's unique sorry: two are not definitionally equal"
    (is (str/includes? (prove 'sorry-statement '[] '(= Nat sorry sorry) '[(sorry)]) "uses `sorry`")
        "the statement elaborates")
    (is (thrown-with-msg? Exception #"not definitionally equal"
                          (binding [*err* (java.io.StringWriter.)]
                            (a/prove-theorem 'unique-sorries '[] '(= Nat sorry sorry) '[(rfl)])))))
  (testing "it is applied to a fresh tag of type Lean.Name"
    (prove 'tagged-sorry '[] '(= Nat 3 4) '[(sorry)])
    (is (e/uses-const? (value 'tagged-sorry) (name/from-string "Lean.Name.num")))))

;; Ansatz re-exports the closure for Lean's checker (ansatz.export.writer, not ported); writ
;; asks collect-axioms, Lean's `#print axioms`.
(deftest sorry-is-an-axiom-to-lean
  (prove 'exported-sorry '[] '(= Nat 5 6) '[(sorry)])
  (is (some #{"sorryAx"} (a/collect-axioms 'exported-sorry)) "like #print axioms")
  (prove 'no-sorry-axioms '[n :- Nat] '(= Nat n n) '[(rfl)])
  (is (not (some #{"sorryAx"} (a/collect-axioms 'no-sorry-axioms)))))

(deftest a-definition-may-use-sorry
  (let [err (java.io.StringWriter.)]
    (binding [*err* err]
      (eval '(writ.lean.core/defn sorry-fn [n :- Nat] Nat sorry)))
    (is (str/includes? (str err) "declaration uses `sorry`: sorry-fn")))
  ;; Ansatz also runs the compiled function (Lean's lean_sorry panic); writ compiles no
  ;; runtime functions.
  (is (some #{"sorryAx"} (a/collect-axioms 'sorry-fn))))
