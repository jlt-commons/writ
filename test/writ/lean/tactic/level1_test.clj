(ns writ.lean.tactic.level1-test
  "Ported from Ansatz's test/ansatz/tactic/level1_test.clj (Apache 2.0). See NOTICE."
  (:require [writ.lean.test-env :as test-env]
            [clojure.test :refer [deftest is]]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.level :as lvl]
            [writ.lean.tactic.basic :as basic]
            [writ.lean.tactic.proof :as proof]
            [writ.lean.tactic.extract :as extract]))

(def ^:private test-env test-env/env)

(defn- env [] (or @test-env (throw (ex-info "no env" {}))))
(def ^:private nat (e/const' (name/from-string "Nat") []))
(def ^:private u1 (lvl/succ lvl/zero))
(defn- nat-eq [a b] (e/app* (e/const' (name/from-string "Eq") [u1]) nat a b))
(defn- fh [ps n] (some (fn [[id d]] (when (= (str n) (str (:name d))) id)) (:lctx (proof/current-goal ps))))

;; test-grind-transitivity is left out: grind is not ported.

(deftest test-induction-rfl
  (let [goal (e/forall' "n" nat (nat-eq (e/bvar 0) (e/bvar 0)) :default)
        [ps _] (proof/start-proof (env) goal)
        ps1 (basic/intro ps "n")
        ps2 (basic/induction ps1 (fh ps1 "n"))
        ps3 (basic/rfl ps2)
        ps4 (basic/rfl ps3)]
    (is (proof/solved? ps4))
    (extract/verify ps4)))

