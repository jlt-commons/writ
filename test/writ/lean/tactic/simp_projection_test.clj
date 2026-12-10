(ns writ.lean.tactic.simp-projection-test
  "simp reduces a projection's structure at reducible transparency only (Lean
   Simp/Types.lean mkMetaConfig: proj := .yesWithDelta, transparency := .reducible;
   Meta/WHNF.lean whnfCore). Lean reference: test/lean/simp_projection_hyp.lean.

   Ported from Ansatz's test/ansatz/tactic/simp_projection_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.test-env]
            [writ.lean.core-support :as core-support]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]))

(use-fixtures :once core-support/isolated-session)

(def ^:private defs
  '[(writ.lean.core/structure SimpProjRow [] (id Nat) (alive Bool))
    (writ.lean.core/structure SimpProjKey [] (id Nat) (alive Bool))
    (writ.lean.core/defn simp-proj-key [r :- SimpProjRow] SimpProjKey (SimpProjKey.mk (:id r) (:alive r)))
    (writ.lean.core/defn simp-proj-mem [x :- Nat, xs :- (List Nat)] Bool
      (match xs nil false (cons h t) (Bool.or (Nat.beq x h) (simp-proj-mem x t))))
    (writ.lean.core/defn simp-proj-ok [xs :- (List Nat), b :- Bool, r :- SimpProjKey] Bool
      (Bool.or (simp-proj-mem (:id r) xs) b))])

(defn- verifies? [n]
  (let [ci (env/lookup (a/env) (name/from-string n))]
    (and (some? ci) (env/verifies? (a/env) (:type ci) (:value ci)))))

(deftest simp-only-keeps-projection-of-a-definition-stuck
  (let [saved-env @a/ansatz-env]
    (try
      (a/init! @writ.lean.test-env/env)
      (binding [a/*verbose* false
                *ns* (the-ns 'writ.lean.tactic.simp-projection-test)]
        (run! eval defs)
        (testing "a hypothesis over (:id (simp-proj-key r)) rewrites the unfolded goal"
          (a/prove-theorem 'simp-proj-ok-of-mem
                           '[xs :- (List Nat), b :- Bool, r :- SimpProjRow]
                           '(=> (= (simp-proj-mem (:id r) xs) true)
                                (= (simp-proj-ok xs b (simp-proj-key r)) true))
                           '[(intro hk)
                             (have hk2 (= (simp-proj-mem (:id (simp-proj-key r)) xs) true))
                             (exact hk)
                             (simp only [simp-proj-ok hk2 Bool.true_or])])
          (is (verifies? "simp-proj-ok-of-mem")))
        (testing "as in Lean, (:id (simp-proj-key r)) is not reduced to (:id r) without unfolding simp-proj-key"
          (is (thrown? Exception
                       (a/prove-theorem 'simp-proj-ok-of-mem-reduced
                                        '[xs :- (List Nat), b :- Bool, r :- SimpProjRow]
                                        '(=> (= (simp-proj-mem (:id r) xs) true)
                                             (= (simp-proj-ok xs b (simp-proj-key r)) true))
                                        '[(intro hk)
                                          (simp only [simp-proj-ok hk Bool.true_or])])))
          (a/prove-theorem 'simp-proj-ok-of-mem-unfolded
                           '[xs :- (List Nat), b :- Bool, r :- SimpProjRow]
                           '(=> (= (simp-proj-mem (:id r) xs) true)
                                (= (simp-proj-ok xs b (simp-proj-key r)) true))
                           '[(intro hk)
                             (simp only [simp-proj-ok simp-proj-key hk Bool.true_or])])
          (is (verifies? "simp-proj-ok-of-mem-unfolded"))))
      (finally
        (reset! a/ansatz-env saved-env)))))
