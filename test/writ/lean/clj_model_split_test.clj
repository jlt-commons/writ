(ns writ.lean.clj-model-split-test
  "A law over Bool and Int parameters checked by reduction: the Bools and the Int decisions
  that block the statement are split by Bool.casesOn, and only a branch whose facts
  contradict each other is left to omega (writ.lean.clj-model.split)."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.core-support :as core-support]
            [writ.spec-demo.kernel-split]))

(use-fixtures :once core-support/isolated-session)

(def ^:private K 'writ.spec-demo.kernel-split)

(defn- f [s] (symbol (str K) (str s)))

;; the script is not run: only the split can check these
(defn- check-split [law prop]
  (kl/ensure-session!)
  (with-redefs [b/prove-conforms! (fn [& _] (throw (ex-info "no script here" {})))]
    (kl/check-law K law prop {} {:budget-ms 600000})))

(deftest a-law-over-bools-and-ints-is-checked-by-splitting
  (is (= :checked (:kernel (check-split 'bump-grows
                                        (list 'forall '[on Bool n Int]
                                              (list '=> '(< n 1000) (list '<= 'n (list (f 'bump) 'on 'n))))))))
  (testing "a branch the facts rule out is closed by omega"
    (is (= :checked (:kernel (check-split 'tally-bound
                                          (list 'forall '[a Bool b Bool va Int vb Int e Int]
                                                (list '=> (list '<= (list (f 'tally) 'a 'b 'va 'vb) 'e)
                                                      (list '<= (list (f 'tally) 'a 'b 'va 'vb) (list 'inc 'e)))))))))
  (testing "a law false at some value is not"
    (is (not= :checked (:kernel (check-split 'bump-strict
                                             (list 'forall '[on Bool n Int]
                                                   (list '< 'n (list (f 'bump) 'on 'n)))))))
    (is (not= :checked (:kernel (check-split 'tally-one
                                             (list 'forall '[a Bool b Bool va Int vb Int]
                                                   (list '<= (list (f 'tally) 'a 'b 'va 'vb) 1))))))))
