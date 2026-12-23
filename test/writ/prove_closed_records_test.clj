(ns writ.prove-closed-records-test
  "What writ's prover reads of a Closed record (writ-c7d.68): (writ.spec/closed? m ks), a
  refinement's predicate, says m has no keys but ks, so =, count, keys and every entry of a
  record m are decided over the keys it names.  A record not known to be closed keeps the
  open reading (writ-c7d.59): it may hold keys it does not name.  Each rule with a law that
  holds, proved, and one that does not, left unproved."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.prove :as prover]
            [writ.spec :as spec]
            [writ.spec.graph :as graph]
            writ.spec-demo.ewd840-proof-spec
            writ.spec-demo.open-records-spec))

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

(def ^:private inner-refs
  {'Inner {:var 'x :base '{:a Int} :pred '(writ.spec/closed? x #{:a}) :pred-name 'Inner?}
   'Pos {:var 'n :base 'Int :pred '(pos? n) :pred-name 'Pos?}})

(deftest a-guard-reaches-refinements-nested-in-a-type
  ;; writ-c7d.74: erase-law guarded a law's top-level refined binders alone, so a Closed
  ;; record in a record's field or a collection was read open.  A value of the type meets
  ;; each refinement inside it, at the places writ's check of the type looks (prop/conforms?)
  (let [g #(graph/guard % 'o inner-refs nil)]
    (testing "a record's field, absent or nil where it is (Opt T)"
      (is (= '(writ.spec/closed? (get o :in) #{:a}) (g '{:in Inner})))
      (is (= '(or (nil? (get o :in)) (writ.spec/closed? (get o :in) #{:a})) (g '{:in (Opt Inner)})))
      (is (= '(and (writ.spec/closed? (get o :in) #{:a}) (pos? (get o :n))) (g '{:in Inner :n Pos :b Int}))))
    (testing "an Opt's value, a set's elements, a map's keys and values"
      (is (= '(or (nil? o) (writ.spec/closed? o #{:a})) (g '(Opt Inner))))
      (is (= '(every? (fn [o-el] (writ.spec/closed? o-el #{:a})) o) (g '(Set Inner))))
      (is (= '(and (every? (fn [o-k] (pos? o-k)) (keys o)) (every? (fn [o-v] (writ.spec/closed? o-v #{:a})) (vals o)))
             (g '(Map Pos Inner)))))
    (testing "at any depth"
      (is (= '(every? (fn [o-el] (or (nil? (get o-el :in)) (writ.spec/closed? (get o-el :in) #{:a}))) o)
             (g '(Vec {:in (Opt Inner)})))))
    (testing "nothing where the type holds no refinement, or holds it in one of several choices"
      (is (nil? (g '{:in {:a Int} :b (Set Int)})))
      (is (nil? (g '(Or Inner Int))))
      (is (nil? (g '(Opt Int)))))))

(deftest a-law-assumes-the-refinements-nested-in-its-types
  (testing "a Closed record in a refinement's field is read closed (open-records-spec)"
    (let [r (spec/check 'writ.spec-demo.open-records-spec {:seed 42 :adequacy false :cache false})
          by (into {} (map (juxt :law identity) (:laws r)))]
      (doseq [l '[outer-closed-in-size-is-one opt-closed-in-size-at-most-one]]
        (is (= :proved (get-in by [l :status])) (str l " " (get by l))))
      (testing "and no more than the types say: an (Opt Inner) may be nil, an Outer's :in is open"
        (doseq [l '[opt-closed-in-size-is-one outer-in-size-is-one]]
          (is (= :failed (get-in by [l :status])) (str l)))))))

(deftest an-assoc-of-a-key-the-record-does-not-name
  ;; writ-c7d.75: map-assoc and map-without gave up on a literal key the record does not
  ;; name.  The key is an entry apart from the record's other keys, which may have held it
  (testing "true of every record"
    (is (proved? '(forall [m {:a Int :b Int}] (contains? (assoc m :c 1) :c))))
    (is (proved? '(forall [m {:a Int :b Int}] (= 1 (:c (assoc m :c 1))))))
    (is (proved? '(forall [m {:a Int :b Int}] (not (contains? (dissoc m :c) :c)))))
    (is (proved? '(forall [m {:a Int :b Int}] (not (writ.spec/closed? (assoc m :c 1) #{:a :b})))))
    (is (proved? '(forall [m {:a Int :b Int}] (= (:a m) (:a (dissoc (assoc m :c 1) :c)))))))
  (testing "of a closed record, its keys and count"
    (is (proved? '(forall [m {:a Int :b Int}] (=> (writ.spec/closed? m #{:a :b}) (= 3 (count (assoc m :c 1)))))))
    (is (proved? '(forall [m {:a Int :b Int}]
                    (=> (writ.spec/closed? m #{:a :b}) (writ.spec/closed? (assoc m :c 1) #{:a :b :c})))))
    (is (proved? '(forall [m {:a Int :b Int}] (=> (writ.spec/closed? m #{:a :b}) (writ.spec/closed? (dissoc m :c) #{:a :b})))))
    (is (proved? '(forall [m {:a Int :b Int}]
                    (=> (writ.spec/closed? m #{:a :b}) (= #{:a :b :c} (set (keys (assoc m :c 1)))))))))
  (testing "but not of an open one, which may have held :c, or hold others"
    (is (not (proved? '(forall [m {:a Int :b Int}] (= 3 (count (assoc m :c 1)))))))
    (is (not (proved? '(forall [m {:a Int :b Int}] (writ.spec/closed? (dissoc m :c) #{:a :b})))))
    (is (not (proved? '(forall [m {:a Int :b Int}] (writ.spec/closed? (assoc m :c 1) #{:a :b :c})))))
    (is (not (proved? '(forall [m {:a Int :b Int}] (= m (dissoc (assoc m :c 1) :c)))))))
  (testing "nor of the record it came from, which may have held :c"
    (is (not (proved? '(forall [m {:a Int :b Int}] (=> (writ.spec/closed? (dissoc m :c) #{:a :b}) (= 2 (count m)))))))))

(deftest a-walk-in-a-call-is-assumed-wherever-its-value-is-used
  ;; a fn's body is evaluated once per arguments and its value reused, but the walk of an
  ;; open record inside it was noted only where it was first evaluated: in the hypothesis
  ;; here, so the goal read (size m) as the count of the named keys, 2, and this false law
  ;; was proved
  (let [n 'writ.spec-demo.memo
        size (symbol (str n) "size")
        sigs {size {:params '[{:a Int :b Int}] :ret 'Nat}}
        [defs own] (prover/definitions [[n '[(defn size [m] (count m))]]] sigs)
        sized? (fn [body]
                  (boolean (:proved (prover/prove-law {:prop (list 'forall '[m {:a Int :b Int}] body)
                                                       :defs defs :own own :target n :sigs sigs :tenv {}
                                                       :rets {size 'Nat} :allow-vacuous true}))))]
    (is (not (sized? (list '=> (list '> (list size 'm) 5) (list '< (list size 'm) 3)))))
    (testing "and where the record is closed, the walk is exact"
      (is (sized? (list '=> '(writ.spec/closed? m #{:a :b}) (list '= 2 (list size 'm)))))
      (is (sized? (list '=> (list 'and '(writ.spec/closed? m #{:a :b}) (list '> (list size 'm) 5)) (list '< (list size 'm) 3)))))
    (testing "a walk on one branch is needed only there"
      (is (proved? '(forall [o (Opt {:a Int})] (=> (or (nil? o) (writ.spec/closed? o #{:a})) (<= (count o) 1))))))))

(deftest a-hash-maps-order-under-collisions-is-how-it-was-built
  ;; writ-c7d.76: the rewriter keeps a hash-map term's keys in the order it was built,
  ;; put-entry's: a new key after the others, a key given again in its first place, a
  ;; dissoc'd one gone and the rest kept.  That is Jolt's order whatever the hashes: keys
  ;; that differ in hash come in hash order, a function of the keys, and keys of one hash
  ;; share a bucket kept in the order they went in, nil first (collections.ss bucket-add,
  ;; alist-remove).  Only a transient's dissoc! moves a bucket's last key into the hole,
  ;; and the rewriter has no transients.  "AaAa" "AaBB" "BBAa" "BBBB" share a hash
  (let [[a b c d :as ks] ["AaAa" "AaBB" "BBAa" "BBBB"]
        m (hash-map a 1 b 2 c 3 d 4)]
    (is (apply = (map hash ks)))
    (testing "on Jolt, the order they went in"
      (is (= ks (keys m)))
      (is (= (reverse ks) (keys (hash-map d 4 c 3 b 2 a 1))))
      (is (= [a b c] (keys (assoc (hash-map a 1 b 2) c 3))))
      (is (= [a b c d] (keys (assoc m a 9))) "a key given again keeps its place")
      (is (= [a b] (keys (hash-map a 1 b 2 a 5))))
      (is (= [b c d] (keys (dissoc m a))))
      (is (= [c d] (keys (dissoc m a b)) (keys (dissoc (dissoc m a) b))))
      (is (= [b c d a] (keys (assoc (dissoc m a) a 1))) "a key put back goes last")
      (is (= [nil 0 ""] (keys (hash-map 0 :x nil :y "" :z))) "nil first, as the JVM seqs it")
      (is (= [nil "" 0] (keys (hash-map "" :z nil :y 0 :x)))))
    (testing "an array map past its 64 keys is a hash map in the order of its entries"
      (let [kvs (concat [d 0 a 1 c 2] (mapcat (fn [i] [(keyword (str "k" i)) i]) (range 61)))
            h (assoc (apply array-map kvs) :z 1)]
        (is (instance? clojure.lang.PersistentHashMap h))
        (is (= [d a c] (filter string? (keys h))))
        (is (= (keys h) (keys (apply hash-map (concat kvs [:z 1])))))))
    (testing "and the rewriter reads them so"
      (is (proved? '(forall [x Int] (= (keys (assoc (hash-map "AaAa" 1 "AaBB" 2) "BBAa" x)) (keys (hash-map "AaAa" 1 "AaBB" 2 "BBAa" x))))))
      (is (proved? '(forall [x Int] (= (keys (dissoc (hash-map "AaAa" 1 "AaBB" 2 "BBAa" x) "AaAa")) (keys (hash-map "AaBB" 2 "BBAa" x))))))
      (is (not (proved? '(forall [x Int] (= (keys (hash-map "AaAa" x "AaBB" 2)) (keys (hash-map "AaBB" 2 "AaAa" x)))))))
      (is (not (proved? '(forall [x Int] (= (first (keys (assoc (hash-map "AaAa" x) "AaBB" 2))) "AaBB"))))))))

(deftest a-hypothesis-reads-a-record-at-a-key-of-its-type
  ;; writ-c7d.127: a lookup at a variable of (Or "a" "b") is at one of the record's keys, but a
  ;; hypothesis was read before its variables' facts, so it could not tell, gave up, and was
  ;; left out: (<= (get m k) 100) said nothing
  (testing "proved"
    (doseq [law '[(forall [m {"a" Int "b" Int}] (forall [k (Or "a" "b")] (=> (and (= k "a") (<= (get m k) 100)) (<= (get m "a") 100))))
                  (forall [m {"a" Int "b" Int}] (forall [k (Or "a" "b")] (=> (<= (get m k) 100) (or (<= (get m "a") 100) (<= (get m "b") 100)))))
                  (forall [m {"a" Int "b" Int}]
                    (forall [k (Or "a" "b")]
                      (forall [x Int]
                        (=> (writ.spec/closed? m #{"a" "b"})
                            (=> (and (every? (fn [v] (<= v 100)) (vals m)) (<= (+ (get m k) x) 100))
                                (every? (fn [v] (<= v 100)) (vals (assoc m k (+ (get m k) x)))))))))]]
      (is (proved? law) (pr-str law))))
  (testing "and a false law of the same shape is not"
    (let [m {"a" 101 "b" 100}]
      (is (and (<= (get m "b") 100) (not (<= (get m "a") 100))) "k \"b\" meets the hypothesis, not the goal"))
    (doseq [law '[(forall [m {"a" Int "b" Int}] (forall [k (Or "a" "b")] (=> (<= (get m k) 100) (<= (get m "a") 100))))
                  (forall [m {"a" Int "b" Int}] (forall [k (Or "a" "b")] (=> (and (= k "b") (<= (get m k) 100)) (<= (get m "a") 100))))
                  (forall [m {"a" Int "b" Int}] (forall [k String] (=> (and (<= (get m k 0) 100) (<= (get m "b") 100)) (<= (get m "a") 100))))
                  (forall [m {"a" Int "b" Int}] (forall [k (Or "a" "b" "c")] (=> (and (= k "c") (<= (get m k 0) 100)) (<= (get m "a") 100))))
                  (forall [m {"a" Int "b" Int}]
                    (forall [k (Or "a" "b")]
                      (forall [x Int]
                        (=> (writ.spec/closed? m #{"a" "b"})
                            (=> (and (every? (fn [v] (<= v 100)) (vals m)) (<= (get m k) 100))
                                (every? (fn [v] (<= v 100)) (vals (assoc m k (+ (get m k) x)))))))))]]
      (is (not (proved? law)) (pr-str law)))))
