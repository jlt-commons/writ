(ns writ.prove-action-laws-test
  "What the prover reads for the laws of quint's action properties (writ-c7d.53): a
  record whose keys are literals other than keywords, {\"c1\" Int \"c2\" Int}; a key that
  is none of a record's keys as a term but one of them on every path, a client of
  (Or \"c1\" \"c2\") looked up in that record; conj onto a vector of unknown length; and
  subvec.  Each with a law that holds, proved, and one that does not, left unproved."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.prove :as prover]))

(defn- proved? [prop]
  (boolean (:proved (prover/prove-law {:prop prop :defs {} :tenv {} :target 'none :own {}
                                       :allow-vacuous true}))))

(defn- proved-total?
  "Proved where nothing may throw: a law whose code throws is not."
  [prop]
  (boolean (:proved (prover/prove-law {:prop prop :defs {} :tenv {} :target 'none :own {}
                                       :allow-vacuous true :total true}))))

(deftest a-record-of-literal-keys
  (is (proved? '(forall [m {"a" Int "b" Int}] (integer? (+ (get m "a") (get m "b"))))))
  (is (proved? '(forall [m {1 (Or "x") 2 (Or "y")}] (= "y" (get m 2)))))
  (is (not (proved? '(forall [m {1 (Or "x") 2 (Or "y")}] (= "x" (get m 2))))))
  (testing "a string key is not the keyword of its name"
    (is (not (proved? '(forall [m {"a" Int}] (integer? (get m :a)))))))
  (testing "it may hold keys it does not name"
    (is (not (proved? '(forall [m {"a" Int}] (nil? (get m "b"))))))
    (is (not (proved? '(forall [m {"a" Int}] (= 1 (count m))))))
    ;; so a model check's first step, from every input of a record type, does not
    ;; reach only the states its search drew: {:low 0 :x 1} is an input too
    (is (not (proved? '(forall [in {:low 0}] (some (fn [r] (= r in)) [{:low 0}])))))
    (is (not (proved? '(forall [in {1 "a"}] (= in {1 "a"})))))))

(deftest a-map-of-unknown-size-of-values-named-by-a-symbol
  ;; regression: reading its values as a record took (seq 'Any) and threw
  (is (not (proved? '(forall [m (Map Int Any)] (forall [k Int] (=> (contains? m k) (some? (get m k)))))))))

(deftest a-key-the-path-makes-one-of-the-records
  (is (proved? '(forall [k (Or "a" "b")] (forall [m {"a" Int "b" Int}] (integer? (get m k))))))
  (is (proved? '(forall [k (Or "a" "b")] (forall [m {"a" Int "b" Int}]
                                           (= (dec (get m k)) (get (update m k dec) k))))))
  (testing "a key that may be none of them"
    (is (not (proved? '(forall [k (Or "a" "c")] (forall [m {"a" Int "b" Int}] (integer? (get m k))))))))
  (testing "one the path rules out of the record's keys"
    (is (proved? '(forall [k String] (forall [m {"a" Int "b" Int}]
                                       (=> (or (= k "a") (= k "b")) (integer? (get m k)))))))
    (is (not (proved? '(forall [k String] (forall [m {"a" Int "b" Int}]
                                            (=> (not= k "a") (integer? (get m k))))))))))

(deftest conj-onto-a-vector-of-unknown-length
  (is (proved? '(forall [v (Vec Int)] (forall [x Int] (= x (last (conj v x)))))))
  (is (proved? '(forall [v (Vec Int)] (forall [x Int] (= (inc (count v)) (count (conj v x)))))))
  (is (not (proved? '(forall [v (Vec Int)] (forall [x Int] (= x (first (conj v x))))))))
  (is (not (proved? '(forall [v (Vec Int)] (forall [x Int] (= v (conj v x))))))))

(deftest subvec
  (testing "of a vector of unknown length"
    (is (proved? '(forall [v (Vec Int)] (forall [x Int] (= v (subvec (conj v x) 0 (count v)))))))
    (is (not (proved? '(forall [v (Vec Int)] (forall [x Int] (= v (subvec (conj v x) 1 (inc (count v)))))))))
    (is (proved? '(forall [v (Vec Int)] (=> (<= 1 (count v)) (= (dec (count v)) (count (subvec v 1)))))))
    (is (not (proved? '(forall [v (Vec Int)] (=> (<= 1 (count v)) (= (count v) (count (subvec v 1))))))))
    (is (proved? '(forall [v (Vec Int)] (vector? (subvec v 0)))))
    (is (not (proved? '(forall [v (Vec Int)] (=> (<= 2 (count v)) (= (first v) (first (subvec v 1)))))))))
  (testing "of a vector of known elements, at an index not known"
    (is (proved? '(forall [i (Or 0 1)] (= i (count (subvec [7 8] 0 i))))))
    (is (not (proved? '(forall [i (Or 0 1)] (= 1 (count (subvec [7 8] 0 i)))))))
    (is (proved? '(forall [i (Or 0 1 2)] (= (- 2 i) (count (subvec [7 8] i))))))
    (is (not (proved? '(forall [i (Or 0 1 2)] (= [8] (subvec [7 8] i)))))))
  (testing "it throws unless 0 <= i <= j <= the count"
    (is (proved-total? '(forall [v (Vec Int)] (=> (<= 1 (count v)) (vector? (subvec v 1))))))
    (is (not (proved-total? '(forall [v (Vec Int)] (vector? (subvec v 1))))))
    (is (proved-total? '(forall [v (Vec Int)] (forall [x Int] (= (conj v x) (subvec (conj v x) 0 (inc (count v))))))))
    (is (not (proved-total? '(forall [v (Vec Int)] (forall [x Int] (vector? (subvec (conj v x) 0 (+ 2 (count v)))))))))
    (is (proved-total? '(forall [i (Or 0 2)] (vector? (subvec [7 8] i)))))
    (is (not (proved-total? '(forall [i (Or 0 3)] (vector? (subvec [7 8] i))))))))

(deftest a-map-literal-against-a-record
  ;; writ-c7d.59: equal maps agree at the keys both name, though the record may hold others
  (is (proved? '(forall [in {:x (Or 0 1 2) :safe Bool}]
                  (not (= (hash-map :x (mod (inc (get in :x)) 3) :safe true) in)))))
  (is (proved? '(forall [in {:x Int}] (=> (= {:x 1} in) (= 1 (:x in))))))
  (is (proved? '(forall [in {:x Int :y (Opt Int)}] (=> (= {:x 1} in) (nil? (:y in))))))
  (testing "and may be equal by the keys the record does not name"
    (is (not (proved? '(forall [in {:x Int}] (not (= {:x 1 :y 2} in))))))
    (is (not (proved? '(forall [in {:x Int}] (not (= {:x 1} in))))))
    (is (not (proved? '(forall [in {:x (Or 0 1 2) :safe Bool}]
                         (not (= (hash-map :x (get in :x) :safe true) in))))))))
