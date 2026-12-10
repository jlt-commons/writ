(ns writ.lean.instance-registry-test
  "The Init environment synthesizes against Lean's @[instance] registry (the bundled
  resources/writ/lean/init-instances.tsv.gz), not against name-guessing: a class whose instances
  follow no naming convention resolves.

  Ported from Ansatz's test/ansatz/tactic/instance_registry_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest testing is]]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.tactic.instance :as inst]
            [writ.lean.tc :as tc]
            [writ.lean.test-env :as test-env]))

(deftest bundled-registry-is-installed
  (let [idx (inst/index-for @test-env/env)]
    (is (< 50 (count idx)) "hundreds of Init classes, not a hand-listed few")
    (is (= ["instNonemptyOfMonad" "instNonemptyOfInhabited"]
           (mapv (comp str :name) (inst/get-instances idx (name/from-string "Nonempty"))))
        "in Lean's order — most recently declared first")))

(deftest registry-only-class-synthesizes
  (testing "`Nonempty Nat` has no `instNonemptyNat`; only the registry knows instNonemptyOfInhabited"
    (let [env @test-env/env
          goal (e/app (e/const' (name/from-string "Nonempty") [(lvl/succ lvl/zero)])
                      (e/const' (name/from-string "Nat") []))
          r (inst/synthesize* (tc/mk-tc-state env) env (inst/index-for env) goal 0)]
      (is (some? r))
      (is (= "instNonemptyOfInhabited" (str (e/const-name (e/get-app-fn r))))))))

(deftest re-registration-takes-the-later-priority
  (testing "`attribute [instance 50] C.toX` after the structure-parent registration at 1000 is one
            entry at priority 50 (Lean's DiscrTree.insertVal replaces the equal value in place)"
    (let [idx (inst/parse-instance-tsv ["ExistsAddOfLE\tCanonicallyOrderedAdd.toExistsAddOfLE\t1000"
                                        "ExistsAddOfLE\tAddGroup.existsAddOfLE\t100"
                                        "ExistsAddOfLE\tCanonicallyOrderedAdd.toExistsAddOfLE\t50"])]
      (is (= [["AddGroup.existsAddOfLE" 100] ["CanonicallyOrderedAdd.toExistsAddOfLE" 50]]
             (mapv (juxt (comp str :name) :priority)
                   (inst/get-instances idx (name/from-string "ExistsAddOfLE"))))))))
