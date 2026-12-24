(ns writ.quint-tendermint-msgset-test
  "The state shape of quint's Tendermint, a set of message records, at the kernel
  (writ-c7d.168): a set of closed records of literals is a type laws take, so each
  obligation reaches the kernel; Init's are checked there, and the transitions', out of
  this budget, stay tested and are not claimed proved.  The false invariants are refused."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.quint-tendermint-msgset-spec]))

(def ^:private result
  (delay (spec/check 'writ.spec-demo.quint-tendermint-msgset-spec
                     {:seed 1 :adequacy false :cache false :more-trials false
                      :kernel {:max-heartbeats 300000 :timeout-ms 120000}})))

(defn- invariant [n] (some #(when (= n (:invariant %)) %) (:invariants @result)))

(defn- laws-of [n]
  (filter #(str/includes? (str (:law %)) (str "#invariant:" n ":")) (:laws @result)))

(deftest a-set-of-message-records-reaches-the-kernel
  (doseq [n '[validity round-0 decides-v0 no-v2]
          l (laws-of n)]
    (testing (str (:law l))
      (is (not= :unsupported-type (get-in l [:kernel :reason])) (pr-str (:kernel l)))))
  (doseq [n '[validity round-0]
          l (laws-of n) :when (str/includes? (str (:law l)) ":init:ready")]
    (is (= :kernel-checked (get-in l [:kernel :status])) (str (:law l)))))

(deftest what-the-kernel-did-not-check-is-not-proved
  (doseq [n '[validity round-0]]
    (is (= :tested (:verdict (invariant n))) (pr-str (invariant n)))
    (is (not= :kernel-checked (get-in (invariant n) [:kernel :status])))))

(deftest the-false-twins-are-refused
  ;; a process decides v1 on a quorum of v1 prevotes; it may prevote v2
  (is (= :not-inductive (:verdict (invariant 'decides-v0))))
  (is (= :not-inductive (:verdict (invariant 'no-v2)))))
