(ns writ.lean.indpred-below-test
  "Lean Meta/IndPredBelow.lean: below as an inductive predicate and
  brecOn as a theorem for recursive inductive predicates, over Lean's
  Init.  Lean parity: Ansatz's test/lean-parity/dsl/indpred_below.lean.

  Ported from Ansatz's test/ansatz/indpred_below_test.clj (Apache 2.0).
  See NOTICE."
  (:require [clojure.test :refer [deftest testing is]]
            [writ.lean.test-env :as test-env]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.inductive-support :as s :refer [c prop nat pi]]))

(def ^:private env*
  (delay
    (let [step #(e/app (c "IpStep") %)]
      (s/define-inductive @test-env/env [] 0
        [["IpStep" (pi [k nat] prop)
          [["IpStep.base" (step (e/lit-nat 0))]
           ["IpStep.next" (pi [^:implicit n nat h (step n)] (step (e/app (c "Nat.succ") n)))]]]]))))

(defn- ci [s] (s/lookup @env* s))

(deftest below-is-an-inductive-predicate
  (let [below (ci "IpStep.below")]
    (is (env/induct? below))
    (is (= 1 (:num-params below)) "the motive is its parameter")
    (is (= ["IpStep.below.base" "IpStep.below.next"] (mapv str (:ctors below))))
    (testing "next carries the field, its below proof, then its motive proof"
      (let [t (:type (ci "IpStep.below.next"))
            body (loop [t t k 0] (if (< k 2) (recur (e/forall-body t) (inc k)) t))]
        (is (= 5 (count (s/binder-infos t))))
        (is (= "IpStep.below" (str (e/const-name (e/get-app-fn (e/forall-type (e/forall-body body)))))))))))

(deftest brec-on-is-a-checked-theorem
  (let [b (ci "IpStep.brecOn")]
    (is (env/thm? b))
    (is (env/verifies? @env* (:type b) (:value b)))
    (is (= [:implicit :implicit :default :default] (s/binder-infos (:type b))))
    (is (nil? (ci "IpStep.binductionOn")))))

(deftest review-cases
  (testing "a constructor named below collides with the generated I.below (Lean reports it)"
    (is (thrown-with-msg? Exception #"IpColl\.below"
                          (s/define-inductive @env* [] 0
                            [["IpColl" prop [["IpColl.base" (c "IpColl")]
                                             ["IpColl.below" (pi [h (c "IpColl")] (c "IpColl"))]]]])))))
