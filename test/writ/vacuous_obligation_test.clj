(ns writ.vacuous-obligation-test
  "A ranking's obligation whose hypothesis no input meets is proved, vacuously: the
  transition it follows cannot fire from the region, which is all the ranking needs. A
  spec's own law whose hypothesis no input meets is not: it would test nothing."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            writ.spec-demo.ewd840-proof-spec
            writ.spec-demo.vacuous-hypothesis-spec))

(defn- law [r nm] (first (filter #(= nm (str (:law %))) (:laws r))))

(deftest a-transition-the-region-never-takes-is-proved-vacuous
  ;; :finish fires once termination is detected, and the region is where it is not
  (let [r (spec/check 'writ.spec-demo.ewd840-proof-spec {:seed 42 :adequacy false :cache false})
        l (law r "ewd840#temporal:liveness:rank:system:finish")]
    (is (= :proved (:status l)) (str (select-keys l [:unproved :detail])))
    (is (not (:no-hypothesis l)))))

(deftest a-law-whose-hypothesis-never-holds-is-not-proved
  (let [r (spec/check 'writ.spec-demo.vacuous-hypothesis-spec {:seed 42 :adequacy false :cache false})
        l (law r "low-and-high")]
    (is (not= :proved (:status l)))
    (is (:no-hypothesis l))
    (testing "the check says so"
      (is (not (:ok r))))))
