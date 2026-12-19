(ns writ.witness-draws-test
  "A law that some run takes an event finds a witness when the event's parameters are
  drawn from huge sets: small values, the set's bounds and values of the state are tried
  too, each only when it is a member of the set."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.huge-draw-bad-spec]
            [writ.spec-demo.huge-draw-spec]
            [writ.spec.nondet :as nd]))

(defn- check [s] (spec/check s {:seed 1 :adequacy false :cache false :more-trials false}))

(defn- law [r nm] (first (filter #(= nm (str (:law %))) (:laws r))))

(deftest candidates-are-members
  (let [big (nd/interval 0 115792089237316195423570985008687907853269984665640564039457584007913129639935N)
        cs (set (nd/candidates big {:balance 21 :xs [5 -4]}))]
    (is (every? #(nd/member? big %) cs))
    (is (every? cs [0 1 20 21 22 4 5 6 115792089237316195423570985008687907853269984665640564039457584007913129639935N]))
    (is (not (cs -1))))
  (let [ms (nd/maps-of #{"a" "b"} (nd/interval 0 1024))]
    (is (= [{"a" 3 "b" 4}] (filter map? (nd/candidates ms {:bals {"a" 3 "b" 4} :other {"a" 2000 "b" 1}}))))))

(deftest a-witness-from-a-huge-interval
  (let [r (check 'writ.spec-demo.huge-draw-spec)]
    (is (:ok r) (:message r))
    (is (= :witnessed (:status (law r "huge-draw:state:bid"))))
    (is (= :witnessed (:status (law r "huge-draw:state:rebalance"))))))

(deftest no-witness-where-none-is-a-member
  (testing "a guard only a value past the set's top, or below its bottom, meets"
    (let [r (check 'writ.spec-demo.huge-draw-bad-spec)]
      (is (not (:ok r)))
      (is (= :witnessed (:status (law r "huge-draw:state:bid"))))
      (is (= :failed (:status (law r "huge-draw:state:over"))))
      (is (= :failed (:status (law r "huge-draw:state:under")))))))
