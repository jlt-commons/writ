(ns writ.lean.clj-model-unordered-test
  "Maps of unknown iteration order (`CljM.V.vumap`), zipmap and repeat in the kernel model of
   Clojure: a map built from a hash-ordered source answers every order-free question (get,
   count, =, every?, a set of its keys) and no question of its order; (repeat x) is an infinite
   seq the model takes only a prefix of. Each row runs the model in the kernel against the
   same fn on Jolt."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model-support :as s :refer [run-op]]))

(use-fixtures :once s/setup)

(defn- row
  "Run `form` over `params` in the model and on Jolt: no model bug. Ids name kernel models,
   so each row has its own."
  [id form params]
  (let [{:keys [counts model-bugs]} (s/run-model-row {:id (keyword "unordered" (name id)) :form form :params params})]
    (is (zero? (:model-bug counts)) (str id " " (pr-str model-bugs)))
    counts))

(defn- rep-zip
  "`(zipmap <set of xs> (repeat v))` in the model."
  [xs v]
  (m/evaluate (list 'Option.bind (list 'CljM.repeat (m/encode v))
                    (list 'fn '[r :- CljM.V] (list 'CljM.zipmap (m/encode (set xs)) 'r)))))

(deftest a-map-built-from-a-set-has-its-entries-but-no-order
  (testing "into {} from a hash set: a map, its order unclaimed"
    (is (m/strict= {:a 1 :b 2} (run-op "CljM.into" {} #{[:a 1] [:b 2]})))
    (is (m/strict= {:a 1 :b 2} (into {} #{[:a 1] [:b 2]}))))
  (testing "order-free questions answer"
    (doseq [[id form] {:get '(get (into {} (map (fn [k] [k x]) s)) 1)
                       :count '(count (into {} (map (fn [k] [k x]) s)))
                       :contains '(contains? (zipmap s (repeat x)) 2)
                       :eq '(= (zipmap s (repeat x)) (zipmap (sort s) (repeat x)))
                       :every '(every? (fn [[k v]] (= v x)) (zipmap s (repeat x)))
                       :key-set '(set (keys (zipmap s (repeat x))))
                       :sorted-vals '(sort (vals (assoc (zipmap s (repeat x)) 7 x)))
                       :assoc '(assoc (zipmap s (repeat x)) 9 0)
                       :dissoc '(dissoc (zipmap s (repeat x)) 1)
                       :update-vals '(update-vals (zipmap s (repeat x)) inc)
                       :merge '(merge {:z 1} (zipmap s (repeat x)))
                       :select '(select-keys (zipmap s (repeat x)) [1 2])
                       :invoke '((zipmap s (repeat x)) 3)
                       :map? '(map? (zipmap s (repeat x)))
                       :empty '(empty (zipmap s (repeat x)))}]
      (let [c (row id form '[[s :ints] [x :int]])]
        (is (pos? (:agree c)) (str id " " c)))))
  (testing "a set of 2+ keys: every order-free question is claimed"
    (is (m/strict= {1 0 2 0 3 0} (:some (rep-zip [1 2 3] 0))))
    (is (some? (m/evaluate '(Option.bind (CljM.repeat (CljM.V.vlong 0))
                                         (fn [r :- CljM.V]
                                           (Option.bind (CljM.zipmap (CljM.V.vset (CljM.V.vcons (CljM.V.vlong 1) (CljM.V.vcons (CljM.V.vlong 2) CljM.V.vnil))) r)
                                                        (fn [z :- CljM.V] (CljM.count z))))))))))

(deftest a-map-of-unknown-order-says-nothing-of-its-order
  (doseq [[id form] {:first-key '(first (keys (zipmap s (repeat x))))
                     :key-vec '(vec (keys (zipmap s (repeat x))))
                     :val-seq '(seq (vals (into {} (map (fn [k] [k k]) s))))
                     :first-entry '(first (zipmap s (repeat x)))
                     :reduce '(reduce (fn [acc [k _]] (conj acc k)) [] (zipmap s (repeat x)))
                     :str '(str (zipmap s (repeat x)))
                     :drop '(drop 9 (zipmap s (repeat x)))}]
    (row id form '[[s :ints] [x :int]]))
  (testing "of #{1 2 3}, the first key is no claim: the order is the set's hash order"
    (let [z (fn [op] (m/evaluate (list 'Option.bind (list 'CljM.repeat '(CljM.V.vlong 0))
                                       (list 'fn '[r :- CljM.V]
                                             (list 'Option.bind (list 'CljM.zipmap (m/encode #{1 2 3}) 'r)
                                                   (list 'fn '[z :- CljM.V] (list op 'z)))))))]
      (is (nil? (z 'CljM.first)))
      (is (nil? (z 'CljM.vec)))
      (is (= {:some 3} (z 'CljM.count)))
      (is (:writ.lean.clj-model/unordered (meta (:some (z 'CljM.keys))))))))

(deftest zipmap-pairs-keys-and-values-in-order
  (testing "ordered keys and values: pairs in order until either runs out"
    (row :zip-vec '(zipmap ks vs) '[[ks [:vec :int]] [vs [:vec :int]]])
    (is (m/strict= {1 7 2 6} (run-op "CljM.zipmap" [1 2 1] [5 6 7])))
    (is (m/strict= {1 7 2 6} (zipmap [1 2 1] [5 6 7]))))
  (testing "a set's keys against values that differ: which key meets which is the set's order, no claim"
    (is (= :none (run-op "CljM.zipmap" #{1 2} [5 6])))
    (is (= :none (run-op "CljM.zipmap" #{1 2} [5])))
    (row :zip-set-vec '(zipmap s [1 2 3]) '[[s :ints]]))
  (testing "either side empty: {}"
    (is (m/strict= {} (run-op "CljM.zipmap" #{1 2} [])))
    (is (m/strict= {} (run-op "CljM.zipmap" nil [1]))))
  (testing "of (repeat x) every value is x, in any order of the keys"
    (row :zip-rep '(zipmap s (repeat x)) '[[s :ints] [x :int]])
    (is (m/strict= {} (:some (rep-zip [] 0))))
    (is (m/strict= {:a "x"} (:some (rep-zip [:a] "x"))))))

(deftest repeat-is-an-infinite-seq-taken-by-prefix
  (doseq [[id form] {:take '(take n (repeat x))
                     :repeat-n '(repeat n x)
                     :seq? '(seq? (repeat x))
                     :sequential? '(sequential? (repeat x))
                     :coll? '(coll? (repeat x))
                     :list? '(list? (repeat x))
                     :empty? '(empty? (repeat x))
                     :rep-empty '(empty (repeat x))
                     :rep-get '(get (repeat x) 0)
                     :rep-map? '(map? (repeat x))}]
    (let [c (row id form '[[n :int] [x :int]])]
      (is (pos? (:agree c)) (str id " " c))))
  (testing "no claim where Jolt would not finish, or the model does not follow"
    (doseq [[id form] {:rep-count '(count (take 3 (cons 1 (repeat x))))
                       :rep-eq '(= [x x] (repeat x))
                       :rep-first '(first (repeat x))}]
      (row id form '[[x :int]]))
    (is (nil? (m/evaluate '(Option.bind (CljM.repeat (CljM.V.vlong 0))
                                        (fn [r :- CljM.V] (CljM.eq (CljM.V.vvec CljM.V.vnil) r))))))
    (is (nil? (m/evaluate '(Option.bind (CljM.repeat (CljM.V.vlong 0))
                                        (fn [r :- CljM.V] (CljM.eqS r r)))))
        "an infinite seq is never compared, even with itself"))
  (testing "(repeat n x) of a non-positive n is (), a PersistentList as on Jolt"
    (is (m/strict= () (run-op "CljM.repeatN" 0 :a)))
    (is (list? (repeat 0 :a)))))
