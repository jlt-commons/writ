(ns writ.prove-closed-records-test
  "What writ's prover reads of a Closed record (writ-c7d.68): (writ.spec/closed? m ks), a
  refinement's predicate, says m has no keys but ks, so =, count, keys and every entry of a
  record m are decided over the keys it names.  A record not known to be closed keeps the
  open reading (writ-c7d.59): it may hold keys it does not name.  Each rule with a law that
  holds, proved, and one that does not, left unproved."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.prove :as prover]
            [writ.spec :as spec]
            writ.spec-demo.ewd840-proof-spec))

(defn- proved? [prop]
  (boolean (:proved (prover/prove-law {:prop prop :defs {} :tenv {} :target 'none :own {}
                                       :allow-vacuous true}))))

(deftest count-of-a-closed-record
  (is (proved? '(forall [m {:a Int :b Int}] (=> (writ.spec/closed? m #{:a :b}) (= 2 (count m))))))
  (is (proved? '(forall [m {:a Int :b (Opt Int)}] (=> (writ.spec/closed? m #{:a :b}) (<= 1 (count m) 2)))))
  (is (not (proved? '(forall [m {:a Int :b (Opt Int)}] (=> (writ.spec/closed? m #{:a :b}) (= 2 (count m)))))))
  (testing "an open record may hold more"
    (is (not (proved? '(forall [m {:a Int :b Int}] (= 2 (count m))))))
    (is (not (proved? '(forall [m {:a Int :b Int}] (=> (map? m) (= 2 (count m)))))))))

(deftest keys-and-entries-of-a-closed-record
  (is (proved? '(forall [m {:a Int :b Int}] (=> (writ.spec/closed? m #{:a :b}) (= #{:a :b} (set (keys m)))))))
  (is (proved? '(forall [m {:a Int :b Int}]
                  (=> (writ.spec/closed? m #{:a :b}) (every? (fn [[k _]] (contains? #{:a :b} k)) m)))))
  (is (not (proved? '(forall [m {:a Int :b Int}] (=> (writ.spec/closed? m #{:a :b}) (= #{:a} (set (keys m))))))))
  (testing "an open record may hold more"
    (is (not (proved? '(forall [m {:a Int :b Int}] (= #{:a :b} (set (keys m)))))))
    (is (not (proved? '(forall [m {:a Int :b Int}] (every? (fn [[k _]] (contains? #{:a :b} k)) m)))))))

(deftest equality-of-a-closed-record
  (is (proved? '(forall [m {:a Int :b Int}] (=> (writ.spec/closed? m #{:a :b}) (= m {:a (:a m) :b (:b m)})))))
  (is (proved? '(forall [m {:a Int :b Int}] (=> (writ.spec/closed? m #{:a :b}) (not (= m {:a (:a m)}))))))
  (is (proved? '(forall [m {:a Int}]
                  (forall [n {:a Int}]
                    (=> (and (writ.spec/closed? m #{:a}) (writ.spec/closed? n #{:a}) (= (:a m) (:a n)))
                        (= m n))))))
  (is (proved? '(forall [m {:a Int}]
                  (forall [n {:a Int}]
                    (=> (and (writ.spec/closed? m #{:a}) (writ.spec/closed? n #{:a}) (not= (:a m) (:a n)))
                        (not (= m n)))))))
  (is (not (proved? '(forall [m {:a Int :b Int}] (=> (writ.spec/closed? m #{:a :b}) (= m {:a (:a m) :b 0}))))))
  (testing "an open record agrees with a map at the keys both name, and nothing more (writ-c7d.59)"
    (is (not (proved? '(forall [m {:a Int :b Int}] (= m {:a (:a m) :b (:b m)})))))
    (is (not (proved? '(forall [m {:a Int}] (forall [n {:a Int}] (=> (= (:a m) (:a n)) (= m n)))))))
    (is (not (proved? '(forall [m {:a Int}]
                         (forall [n {:a Int}]
                           (=> (and (writ.spec/closed? m #{:a}) (= (:a m) (:a n))) (= m n)))))))
    (is (proved? '(forall [m {:a Int :b Int}] (=> (= m {:a 1 :b 2}) (= 1 (:a m))))))))

(deftest closed-is-a-fact-about-the-value
  (testing "an assoc of a key it names keeps it closed, of another does not"
    (is (proved? '(forall [m {:a Int :b Int}]
                    (=> (writ.spec/closed? m #{:a :b}) (writ.spec/closed? (assoc m :a 1) #{:a :b})))))
    (is (proved? '(forall [m {:a Int :b Int}] (not (writ.spec/closed? (assoc m :a 1) #{:a})))))
    (is (not (proved? '(forall [m {:a Int :b Int}] (writ.spec/closed? (assoc m :a 1) #{:a :b}))))))
  (testing "a record that names a key ks lacks is never closed over ks"
    (is (proved? '(forall [m {:a Int :b Int}] (not (writ.spec/closed? m #{:a})))))
    (is (not (proved? '(forall [m {:a Int :b (Opt Int)}] (not (writ.spec/closed? m #{:a})))))))
  (testing "ks naming a key the record does not: closed, it may still hold that one"
    (is (not (proved? '(forall [m {:a Int}] (=> (writ.spec/closed? m #{:a :b}) (= 1 (count m)))))))
    (is (proved? '(forall [m {:a Int}] (=> (writ.spec/closed? m #{:a :b}) (= (:a m) (get m :a)))))))
  (testing "of a map built whole, its keys"
    (is (proved? '(forall [x Int] (writ.spec/closed? {:a x} #{:a :b}))))
    (is (proved? '(forall [x Int] (not (writ.spec/closed? {:a x :c 1} #{:a :b})))))
    (is (proved? '(forall [x Int] (writ.spec/closed? {} #{}))))
    (is (not (proved? '(forall [x Int] (writ.spec/closed? {:a x :c 1} #{:a :b}))))))
  (testing "of no map, false: a vector, a seq, a set, nil (writ-c7d.112, .115)"
    (is (proved? '(forall [v (Vec Int)] (not (writ.spec/closed? v #{})))))
    (is (proved? '(forall [x Int] (not (writ.spec/closed? [x] #{0})))))
    (is (proved? '(forall [x Int] (not (writ.spec/closed? (list x) #{})))))
    (is (proved? '(forall [x Int] (not (writ.spec/closed? #{x} #{1})))))
    (is (proved? '(forall [x Int] (not (writ.spec/closed? nil #{})))))
    (is (not (proved? '(forall [v (Vec Int)] (writ.spec/closed? v #{})))))))

(deftest a-closed-record-is-no-sequential
  ;; the kinds stay apart (writ-c7d.112, .115): a closed record is never = to a vector or set
  (is (proved? '(forall [m {:a Int}] (=> (writ.spec/closed? m #{:a}) (not (= m [(:a m)]))))))
  (is (proved? '(forall [m {:a Int}] (=> (writ.spec/closed? m #{:a}) (not (= m #{[:a (:a m)]}))))))
  (is (not (proved? '(forall [m {:a Int}] (=> (writ.spec/closed? m #{:a}) (= m [[:a (:a m)]])))))))

(deftest ewd840-obligations-proved-by-writ
  ;; writ-c7d.68: Typed is a Closed record, and each obligation of the ranking reads whole
  ;; states, so writ's prover proves every one, as the kernel checks every one
  (let [r (spec/check 'writ.spec-demo.ewd840-proof-spec {:seed 42 :adequacy false :cache false})
        p (first (:temporals r))]
    (is (= 14 (count (:obligations p))))
    (is (every? #(= :proved (:status %)) (:obligations p))
        (str (mapv (juxt :law :status) (:obligations p))))))

(deftest a-refinements-predicate-is-what-the-refine-macro-defines
  ;; the prover read (refine T (Closed {...})) as (defn T? [x] true), so a landing in T was
  ;; proved whatever keys the step added; and an Index's, without the records kept under
  ;; their key
  (let [defn-of #'writ.spec.prove/refine->defn]
    (is (= '(defn T? [x] (writ.spec/closed? x #{:a})) (defn-of '(refine T (Closed {:a Int})))))
    (is (= '(defn T? [s] (and (writ.spec/closed? s #{:a}) (pos? (:a s))))
           (defn-of '(refine T [s (Closed {:a Int})] (pos? (:a s))))))
    (is (= '(defn T? [x] (writ.spec/indexed? :id [] x)) (defn-of '(refine T (Index :id {:id Int})))))
    (is (= '(defn T? [x] true) (defn-of '(refine T {:a Int}))))
    (is (= '(defn T? [s] (pos? (:a s))) (defn-of '(refine T [s {:a Int}] (pos? (:a s))))))))

(deftest a-maps-order-is-how-it-was-built
  ;; on Jolt a map literal or an assoc'd map keeps its keys in the order they went in (an
  ;; array map, up to 64 keys), and hash-map's in hash order: the rewriter read both as
  ;; hash-map, its keys sorted, so two maps of one set of keys were one term, and a law
  ;; on the order of their keys, false, was proved (found by the ground check over seq
  ;; ops on assoc'd maps)
  (is (not (proved? '(forall [x Int] (= (keys (assoc {:a x} "a" nil)) (keys {"a" nil :a x}))))))
  (is (not (proved? '(forall [x Int] (= (keys {:a x :b 1}) (keys {:b 1 :a x}))))))
  (is (not (proved? '(forall [x Int] (= (first (keys (assoc (hash-map :a x) "a" nil))) :a)))))
  (testing "a map is still = to one of the same entries, in any order"
    (is (proved? '(forall [x Int] (= {:b x :a 1} (assoc {:a 1} :b x)))))
    (is (proved? '(forall [x Int] (= (keys {:a x :b 1}) (keys (assoc {:a 0 :b 1} :a x))))))
    (is (proved? '(forall [x Int] (= (dissoc {:a x :b 1 :c 2} :b) {:c 2 :a x}))))
    (is (proved? '(forall [x Int] (not (= {:a x} {:a x :b 1})))))
    (is (proved? '(forall [x Int] (= x (get (assoc {:b 1} :a x) :a)))))))
