(ns writ.quint-tendermint-msgset-test
  "The state shape of quint's Tendermint, a set of message records, at the kernel
  (writ-c7d.168): a set of closed records of literals is a type laws take, so each
  obligation reaches the kernel; Init's are checked there, and the transitions', out of
  this budget, stay tested and are not claimed proved (each checks in a few million
  heartbeats, a-transition-is-kernel-checked-and-its-false-twin-is-not).  The false
  invariants are refused."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.lean.clj-model.laws :as laws]
            [writ.spec :as spec]
            [writ.spec-demo.quint-tendermint-msgset-spec]))

(def ^:private s 'writ.spec-demo.quint-tendermint-msgset-spec)

(def ^:private seen (atom nil))

(def ^:private result
  (delay (let [check-laws laws/check-laws]
           (with-redefs [laws/check-laws (fn [sn rs tenv o] (reset! seen [rs tenv]) (check-laws sn rs tenv o))]
             (spec/check s {:seed 1 :adequacy false :cache false :more-trials false
                            :kernel {:max-heartbeats 300000 :timeout-ms 120000}})))))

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

(deftest a-transition-is-kernel-checked-and-its-false-twin-is-not
  ;; writ-c7d.171: = on the records answers, so decide, which reads the prevotes, checks; the
  ;; same obligation of decides-v0, false as a process may decide v1, is refused.
  ;; writ-c7d.172/.174: an every? over the prevotes, a set of unknown order, is followed by its
  ;; unordered branch alone (CljM.ans_cond_everyC), not split on the order with the rest of the
  ;; obligation in each branch: prevote's validity and round-0 obligations check in about
  ;; 1.8M heartbeats (past 10M before), decide in 0.9M (3.2M). no-v2's prevote obligation, false
  ;; as a process may prevote v2, conj'd to the same set, is refused
  @result
  (let [[rs tenv] @seen
        at (fn [re] (let [l (some #(when (re-find re (str (:law %))) %) rs)]
                      (laws/ensure-session!)
                      (:kernel (laws/check-law s (:law l) (:prop l) tenv {:max-heartbeats 2500000 :timeout-ms 300000}))))]
    (is (= :checked (at #"invariant:validity:system:decide$")))
    (is (not= :checked (at #"invariant:decides-v0:system:decide$")))
    (is (= :checked (at #"invariant:validity:system:prevote$")))
    (is (= :checked (at #"invariant:round-0:system:prevote$")))
    (is (not= :checked (at #"invariant:no-v2:system:prevote$")))))
