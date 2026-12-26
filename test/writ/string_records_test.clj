(ns writ.string-records-test
  "A behaviour spec whose state is a closed record of string keys, by induction at the
  kernel (writ-c7d.173): every obligation of the true invariant is kernel-checked, and the
  false one's step is refused."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.string-records-spec]))

(def ^:private result
  (delay (spec/check 'writ.spec-demo.string-records-spec
                     {:seed 1 :adequacy false :cache false :more-trials false
                      :kernel {:max-heartbeats 2000000 :timeout-ms 300000}})))

(defn- invariant [n] (some #(when (= n (:invariant %)) %) (:invariants @result)))

(defn- laws-of [n]
  (filter #(str/includes? (str (:law %)) (str "#invariant:" n ":")) (:laws @result)))

(deftest a-string-keyed-state-is-kernel-checked
  (is (seq (laws-of 'two-coins)))
  (doseq [l (laws-of 'two-coins)]
    (testing (str (:law l))
      (is (= :kernel-checked (get-in l [:kernel :status])) (pr-str (:kernel l)))))
  (is (= :kernel-checked (get-in (invariant 'two-coins) [:kernel :status])) (pr-str (invariant 'two-coins))))

(deftest the-false-twin-is-refused
  (is (= :not-inductive (:verdict (invariant 'bob-has-none))))
  (is (not= :kernel-checked (get-in (invariant 'bob-has-none) [:kernel :status]))))
