(ns writ.quint-votes-test
  "conj and contains? on a set of closed records, at the kernel (writ-c7d.171): `=` on the
  encodings of the set's elements answers (writ.lean.clj-model.keyed), so the transition of
  quint Tendermint's smallest message-set state is kernel-checked, and laws false because two
  records differ in one field are refused there too."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.laws :as laws]
            [writ.lean.clj-model :as m]
            [writ.lean.core :as a]
            [writ.lean.core-support :as cs]
            [writ.spec :as spec]
            [writ.spec-demo.quint-votes-spec]))

(def ^:private s 'writ.spec-demo.quint-votes-spec)

(def ^:private budget 2000000)

(def ^:private run
  (delay (let [seen (atom nil)
               check-laws laws/check-laws
               r (with-redefs [laws/check-laws (fn [sn rs tenv o] (reset! seen [rs tenv]) (check-laws sn rs tenv o))]
                   (spec/check s {:seed 1 :adequacy false :cache false :more-trials false
                                  :kernel {:max-heartbeats budget :timeout-ms 300000}}))]
           {:result r :laws @seen})))

(defn- invariant [n] (some #(when (= n (:invariant %)) %) (:invariants (:result @run))))

(defn- law [re] (some #(when (re-find re (str (:law %))) %) (:laws (:result @run))))

(deftest conj-of-a-record-into-a-set-of-records-is-kernel-checked
  (doseq [n '[round-0 no-round-1]]
    (testing (str n)
      (is (= :proved (:verdict (invariant n))) (pr-str (invariant n)))
      (is (= :kernel-checked (get-in (invariant n) [:kernel :status])) (pr-str (:kernel (invariant n))))
      (let [l (law (re-pattern (str n ":system:prevote$")))]
        (is (= :kernel-checked (get-in l [:kernel :status])) (pr-str (:kernel l)))
        (is (< (get-in l [:kernel :heartbeats]) budget))))))

(deftest a-record-differing-in-one-field-is-refused
  ;; only-v0: prevote v1 adds a record whose :id differs; only-p1: p2's differs in :src;
  ;; no-p1-v0: prevote p1 v0 adds the record no-round-1 keeps out but for its :round
  (doseq [n '[only-v0 only-p1 no-p1-v0]]
    (testing (str n)
      (is (= :not-inductive (:verdict (invariant n))) (pr-str (invariant n)))
      (let [[rs tenv] (:laws @run)
            l (some #(when (re-find (re-pattern (str n ":system:prevote$")) (str (:law %))) %) rs)]
        (is (some? l))
        (laws/ensure-session!)
        (is (not= :checked (:kernel (laws/check-law s (:law l) (:prop l) tenv {:max-heartbeats budget}))))))))

(deftest keq-on-a-closed-record-codec-is-its-eq
  ;; the theorems are kernel-checked when the set's codec is defined: keq of two encodings
  ;; of Pre is some of the conjunction of its fields' equalities, and each field's choice of
  ;; literals compares as its constructors do
  (laws/ensure-session!)
  (let [pre [:record [[:id [:lits ["v0" "v1" "v2" "None"]] false] [:round [:lits [0 1]] false]
                      [:src [:lits ["p1" "p2" "p3" "p4"]] false]] :closed]
        enc (:enc (b/value-codec pre))
        round (:enc (b/value-codec [:lits [0 1]]))]
    (b/value-codec [:set pre])
    (doseq [t [(str enc "_keq") (str round "_eqF3") (str round "_eqF0l_1") (str round "_exh")]]
      (is (a/has-constant? t) t)
      (is (every? laws/allowed-axioms (a/collect-axioms t)) t))))

(deftest a-set-of-literals-defines-in-a-session-without-the-list-library
  ;; the first CI run of writ-c7d.171: a set codec defined where only the model and the
  ;; scalar codecs are installed met keyed's lemmas before CljM.lchain was defined
  (cs/isolated-session
   (fn []
     (binding [a/*verbose* false]
       (m/install-model!)
       (b/install-codecs!)
       (is (some? (:enc (b/value-codec [:set [:lits [1 2 3]]]))))
       (is (a/has-constant? "CljM.trav_append"))))))
