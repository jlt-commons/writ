(ns writ.lean.default-instance-test
  "Lean default instances; Lean reference: Ansatz's test/lean/default_instances.lean, whose
  #guard_msgs block (Init's @[default_instance] table under Lean v4.36.0, in the extension's own
  order) is quoted in lean-table below.

  Ported from Ansatz's test/ansatz/tactic/default_instance_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.meta :as meta]
            [writ.lean.name :as name]
            [writ.lean.tactic.default-instance :as di]
            [writ.lean.tc :as tc]
            [writ.lean.test-env :as test-env]))

(def ^:private lean-output
  "ForIn instForInOfForIn' 1000
ForIn' Std.Rii.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLeast?OfMonadOfFiniteIteratorId 1000
ForIn' Std.Rio.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLTOfLawfulUpwardEnumerableLeast?OfMonadOfFiniteIteratorId 1000
ForIn' Std.Ric.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulUpwardEnumerableLeast?OfMonadOfFiniteIteratorId 1000
ForIn' Std.Roi.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId 1000
ForIn' Std.Roo.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId 1000
ForIn' Std.Roc.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId 1000
ForIn' Std.Rci.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfMonadOfFiniteIteratorId 1000
ForIn' Std.Rco.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId 1000
ForIn' Std.Rcc.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfMonadOfFiniteIteratorId 1000
HAdd instHAdd 1000
HAnd instHAndOfAndOp 1000
HAndThen instHAndThenOfAndThen 1000
HAppend instHAppendOfAppend 1000
HDiv instHDiv 1000
HMod instHMod 1000
HMul instHMul 1000
HOr instHOrOfOrOp 1000
HOrElse instHOrElseOfOrElse 1000
HPow instHPow 1000
HSMul instHSMul 1000
HShiftLeft instHShiftLeftOfShiftLeft 1000
HShiftRight instHShiftRightOfShiftRight 1000
HSub instHSub 1000
HXor instHXorOfXorOp 1000
Neg Int.instNegInt 500
OfNat instOfNatNat 100
OfScientific instOfScientificFloat 501
Pow instPowOfHomogeneousPow 1000
Pow instPowNat 1000
String.Slice.Pattern.BackwardPattern String.Slice.Pattern.CharPred.instBackwardPatternForallCharBool 1000
String.Slice.Pattern.ForwardPattern String.Slice.Pattern.CharPred.instForwardPatternForallCharBool 1000
String.Slice.Pattern.ToBackwardSearcher String.Slice.Pattern.CharPred.instToBackwardSearcherForallCharBoolDefaultBackwardSearcher 1000
String.Slice.Pattern.ToForwardSearcher String.Slice.Pattern.CharPred.instToForwardSearcherForallCharBoolDefaultForwardSearcher 1000")

(defn- lean-table
  "class → [[instance priority] …] in Lean's order."
  []
  (reduce (fn [m line]
            (let [[c i p] (str/split line #" ")]
              (update m c (fnil conj []) [i (parse-long p)])))
          {} (str/split-lines lean-output)))

(deftest the-table-is-leans-from-the-corpus
  ;; the corpus's `default-instance` rows replayed by writ.lean.attrs: Lean's table, in its
  ;; order, restricted to the instances the Init env carries
  (let [env @test-env/env
        expected (into {} (keep (fn [[c entries]]
                                  (let [present (filterv #(env/lookup env (name/from-string (first %))) entries)]
                                    (when (seq present) [c present]))))
                       (lean-table))]
    (is (= expected (di/default-instances env)))
    (is (= [["instHDiv" 1000]] (get (di/default-instances env) "HDiv")))
    (is (= [1000 501 500 100] (di/priorities (di/default-instances env))))))

(deftest an-env-without-the-extension-has-no-default-instances
  ;; Lean: defaultInstanceExtension's state is empty unless entries were added or imported
  (is (= {} (di/default-instances (env/with-extension @test-env/env :default-instances nil)))))

(deftest default-instances-resolve-heterogeneous-operators
  ;; Ansatz checks this through the elaborator (`HDiv.hDiv a 2` at Int); here the pending
  ;; instance problem `HDiv Int ?β ?γ` is handed to synthesize-using-default directly
  (testing "HDiv Int ?β ?γ takes instHDiv, which fixes ?β ?γ := Int"
    (let [env @test-env/env
          st (tc/mk-tc-state env)
          c (fn [s & ls] (e/const' (name/from-string s) (vec ls)))
          type0 (e/sort' (lvl/succ lvl/zero))
          mctx (-> meta/empty-context
                   (meta/add-expr-mvar-decl 10 type0 (:lctx st))
                   (meta/add-expr-mvar-decl 11 type0 (:lctx st)))
          goal (e/app* (c "HDiv" lvl/zero lvl/zero lvl/zero) (c "Int") (e/mvar 10) (e/mvar 11))
          mctx (meta/add-expr-mvar-decl mctx 12 goal (:lctx st) {:kind :synthetic})
          mctx' (di/synthesize-using-default mctx st [12])]
      (is (some? mctx'))
      (when mctx'
        (is (= (c "Int") (meta/zonk-expr mctx' (e/mvar 10))))
        (is (= (c "Int") (meta/zonk-expr mctx' (e/mvar 11))))
        (let [r (meta/zonk-expr mctx' (e/mvar 12))]
          (is (= "instHDiv" (str (e/const-name (e/get-app-fn r)))))
          (is (not (meta/has-expr-mvar? r)) "the determined [Div Int] argument is synthesized")
          (is (tc/is-def-eq st (tc/infer-type st r) (meta/zonk-expr mctx' goal)))))))
  (testing "all-numeral operands still default to Nat: OfNat ?α 2 takes instOfNatNat"
    (let [env @test-env/env
          st (tc/mk-tc-state env)
          mctx (meta/add-expr-mvar-decl meta/empty-context 20 (e/sort' (lvl/succ lvl/zero)) (:lctx st))
          goal (e/app* (e/const' (name/from-string "OfNat") [lvl/zero]) (e/mvar 20) (e/lit-nat 2))
          mctx (meta/add-expr-mvar-decl mctx 21 goal (:lctx st) {:kind :synthetic})
          mctx' (di/synthesize-using-default mctx st [21])]
      (is (= (e/const' (name/from-string "Nat") []) (some-> mctx' (meta/zonk-expr (e/mvar 20))))))))
