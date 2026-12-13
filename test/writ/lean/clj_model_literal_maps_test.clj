(ns writ.lean.clj-model-literal-maps-test
  "Laws over a map keyed by finitely many literals, (Map (Or l…) T), taken to the kernel: one
  case per choice of keys present, the map built from a set of its entries, so a case makes
  no claim of the order writ's map iterates in. A law that holds in every order is checked;
  one that reads the order is not. zipmap of a set and (repeat x), as quint's ballot builds
  its votes, is checked the same way."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.core-support :as core-support]
            [writ.spec-demo.kernel-laws]))

(use-fixtures :once core-support/isolated-session)

(def ^:private K 'writ.spec-demo.kernel-laws)

(defn- check [law prop & [tenv]]
  (kl/ensure-session!)
  (kl/check-law K law prop (or tenv {}) {:budget-ms 600000}))

(def ^:private two {:writ.spec/refines {'Two {:var 'p :base '(Or "a" "b") :pred-form true}}})

(deftest a-map-of-literal-keys-is-a-case-per-set-of-keys
  (let [fs (kl/law-fn '(forall [m (Map (Or "a" "b" "c") Int)] (= m m)) {})]
    (is (= 8 (count fs)) "each key absent or an Int")
    (is (= [0 1 1 1 2 2 2 3] (sort (map (comp count :codecs) fs))))
    (is (every? #(str/includes? (pr-str (:fn %)) "hash-set") fs)
        "built from a set of its entries: its order is the set's, which the model does not claim"))
  (testing "through an alias of the literals, and inside a record"
    (is (= 4 (count (kl/law-fn '(forall [m (Map Two Int)] (= m m)) two))))
    (is (= 4 (count (kl/law-fn '(forall [s {:votes (Map Two Int) :count Int}] (= s s)) two)))))
  (testing "a map keyed by a plain scalar keeps its one value case"
    (is (= 1 (count (kl/law-fn '(forall [m (Map Bool Int)] (= m m)) {}))))))

(deftest a-law-true-in-every-order-is-checked
  (doseq [[law prop tenv] [['lit-keys '(forall [m (Map (Or "a" "b" "c") Int)] (every? #{"a" "b" "c"} (keys m)))]
                           ['lit-count '(forall [m (Map Two Int)] (<= (count m) 2)) two]
                           ['lit-assoc '(forall [m (Map (Or "a" "b") Int), x Int] (= x (get (assoc m "a" x) "a")))]
                           ['lit-eq '(forall [m (Map (Or "a" "b") Int)] (= m (into {} (map (fn [[k v]] [k v]) m))))]
                           ['lit-every '(forall [m (Map (Or "a" "b") Nat)] (every? (fn [[_ v]] (<= 0 v)) m))]
                           ['lit-empty '(forall [m (Map (Or :a :b) Int)] (= (empty? m) (= 0 (count m))))]
                           ['lit-nil-keys '(forall [m (Map (Or :a :b) Int)] (=> (empty? m) (nil? (keys m))))]
                           ['lit-seq-keys '(forall [m (Map (Or :a :b) Int)] (=> (not (empty? m)) (sequential? (keys m))))]
                           ['lit-set '(forall [m (Map (Or "a" "b") Int)]
                                        (=> (= 2 (count m)) (= #{"a" "b"} (set (keys m)))))]]]
    (let [r (check law prop tenv)]
      (is (= :checked (:kernel r)) (str law " " (:reason r) " " (:detail r)))
      (is (every? kl/allowed-axioms (:axioms r)) (str law)))))

(deftest a-false-law-is-not-checked
  (doseq [[law prop] [['at-most-one '(forall [m (Map (Or :a :b) Int)] (<= (count m) 1))]
                      ['only-a '(forall [m (Map (Or :a :b) Int)] (every? (fn [[k v]] (= :a k)) m))]
                      ['never-empty '(forall [m (Map (Or :a :b) Int)] (not (empty? m)))]]]
    (is (= :not-checked (:kernel (check law prop))) (str law))))

(deftest a-law-that-reads-the-order-is-not-checked
  ;; with both keys present, writ draws {"a" .. "b" ..} and {"b" .. "a" ..}: neither law holds
  ;; of both, and the model claims neither order
  (doseq [[law prop] [['first-a '(forall [m (Map (Or "a" "b") Int)] (=> (= 2 (count m)) (= "a" (first (keys m)))))]
                      ['first-b '(forall [m (Map (Or "a" "b") Int)] (=> (= 2 (count m)) (= "b" (first (keys m)))))]
                      ['key-vec '(forall [m (Map (Or "a" "b") Int)] (=> (= 2 (count m)) (= ["a" "b"] (vec (keys m)))))]]]
    (let [r (check law prop)]
      (is (= :not-checked (:kernel r)) (str law " " (pr-str r))))))

(deftest zipmap-of-a-set-and-repeat-is-checked
  (doseq [[law prop] [['zip-all '(forall [x Int] (= {"a" x "b" x "c" x} (zipmap #{"a" "b" "c"} (repeat x))))]
                      ['zip-get '(forall [x Int] (= x (get (zipmap #{"a" "b" "c"} (repeat x)) "b")))]
                      ['zip-closed '(= #{"a" "b"} (set (keys (zipmap #{"a" "b"} (repeat 0)))))]
                      ['take-rep '(forall [x Int] (= [x x x] (take 3 (repeat x))))]]]
    (let [r (check law prop)]
      (is (= :checked (:kernel r)) (str law " " (:reason r) " " (:detail r)))))
  (testing "not where the order shows, or values differ"
    (doseq [[law prop] [['zip-order '(= ["a" "b"] (vec (keys (zipmap #{"a" "b"} (repeat 0)))))]
                        ['zip-pairs '(= {"a" 1 "b" 2} (zipmap #{"a" "b"} [1 2]))]]]
      (is (= :not-checked (:kernel (check law prop))) (str law)))))
