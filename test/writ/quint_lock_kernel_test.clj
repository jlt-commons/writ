(ns writ.quint-lock-kernel-test
  "quint's lock: `safe` proved by induction and the kernel checking every obligation and
  the composition.  Its obligations range over six Bool choices of the stages, the lock's
  holder and four Ints (the visits and entries), which the kernel route checks by
  reduction and splits, the arithmetic left to omega (writ.lean.clj-model.split)."
  (:require [clojure.test :refer [deftest is]]
            [writ.spec :as spec]
            [writ.spec-demo.lock-inv-spec]))

(deftest quint-lock-safe-is-kernel-checked
  (let [r (spec/check 'writ.spec-demo.lock-inv-spec {:seed 42 :adequacy false :cache false :kernel {:budget-ms 180000}})
        inv (first (filter #(= 'safe (:invariant %)) (:invariants r)))]
    (is (= :proved (:verdict inv)) (pr-str inv))
    (is (= 4 (count (:obligations inv))))
    (is (every? #(= :kernel-checked (:kernel %)) (:obligations inv)) (pr-str (:obligations inv)))
    (is (= :kernel-checked (get-in inv [:kernel :status])) (pr-str (:kernel inv)))))
