(ns writ.lean.clj-model-maps-test
  "Laws over map parameters kernel-checked by the model's default script with the map lemmas
   (writ.lean.clj-model.maps): get, contains?, assoc, count, keys, get-in and assoc-in, on a map
   of any size keyed by keywords or by Nats. A dissoc on a map of 9+ entries is a hash map whose
   order the model does not claim, so a law through one is not checked."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.core-support :as core-support]
            [writ.spec-demo.kernel-laws]))

(use-fixtures :once core-support/isolated-session)

(defn- check [law prop]
  (kl/ensure-session!)
  (kl/check-law 'writ.spec-demo.kernel-laws law prop {} {:budget-ms 600000}))

(def ^:private checked
  '[[count-keys (forall [m (Map Keyword Int)] (= (count m) (count (keys m))))]
    [found-has-a-value (forall [m (Map Keyword Int), k Keyword] (=> (contains? m k) (some? (get m k))))]
    [assoc-reads-back (forall [m (Map Keyword Int), k Keyword, v Int] (= v (get (assoc m k v) k)))]
    [assoc-leaves-the-others (forall [m (Map Nat Int), a Nat, b Nat] (=> (not= a b) (= (get (assoc m a 1) b) (get m b))))]
    [assoc-a-new-key-counts-one-more
     (forall [m (Map Keyword Int), k Keyword] (=> (not (contains? m k)) (= (inc (count m)) (count (assoc m k 0)))))]
    [assoc-in-reads-back (forall [k Keyword, v Nat] (= v (get (:tags (assoc-in {:tags {}} [:tags k] v)) k)))]
    [get-in-reads-an-assoc (forall [m (Map Keyword Nat), k Keyword, v Nat] (= v (get-in {:tags (assoc m k v)} [:tags k])))]])

(deftest map-laws-are-kernel-checked
  (doseq [[law prop] checked]
    (testing (str law)
      (let [r (check law prop)]
        (is (= :checked (:kernel r)) (str (:reason r) " " (:detail r)))
        (is (every? #{"propext" "Quot.sound" "Classical.choice"} (:axioms r)))))))

(deftest a-dissoc-on-a-hash-map-makes-no-claim
  (let [r (check 'dissoc-removes '(forall [m (Map Keyword Int), k Keyword] (not (contains? (dissoc m k) k))))]
    (is (= [:not-checked :script-failed] [(:kernel r) (:reason r)]))))
