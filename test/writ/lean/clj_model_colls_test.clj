(ns writ.lean.clj-model-colls-test
  "Sequences, maps, sets, strings, higher-order functions, varargs and `case` in the kernel
   model of Clojure (writ.lean.clj-model.colls, writ.lean.clj-model.translate). Each op is
   evaluated by writ's kernel; the modelled functions are run against the same fn on Jolt.
   Ansatz's Value showcase (summarize, key-names) becomes rows over EDN maps, since writ has no
   Value boundary type.

  Ported from Ansatz's test/ansatz/clj_model_colls_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.translate :as tr]
            [writ.lean.clj-model-support :as s :refer [run-op run-args big-map]]))

(def ^:private sum3-src '(fn [x & more] (reduce + x more)))
(def ^:private code-src '(fn [s] (case s "a" 1 ("b" "c") 2 0)))

(defn- setup [f]
  (s/setup
   (fn []
     ;; a variadic function: the extra declared parameters reach `more` as a seq
     (b/define-modelled! 'sum3 '[x :- Int, y :- Int, z :- Int] 'Int sum3-src 'writ.lean.clj-model-colls-test)
     ;; case: hashed-key equality tests, a list groups alternatives
     (b/define-modelled! 'code '[s :- String] 'Int code-src 'writ.lean.clj-model-colls-test)
     (f))))

(use-fixtures :once setup)

(deftest ops-in-the-kernel
  (doseq [[k args expected]
          [["CljM.seq" [[]] nil] ["CljM.seq" ['(1 2)] '(1 2)] ["CljM.first" [{:a 1}] [:a 1]]
           ["CljM.first" [#{1 2}] :none] ["CljM.first" [#{1}] 1] ["CljM.rest" [[1]] ()]
           ["CljM.conj1" [nil 1] '(1)] ["CljM.conj1" [[1] 2] [1 2]] ["CljM.conj1" [{} [:a 1]] {:a 1}]
           ["CljM.into" [{} #{[:a 1] [:b 2]}] {:a 1 :b 2}] ["CljM.into" [#{} [1 1 2]] #{1 2}]
           ["CljM.range" [0 3 1] (seq [0 1 2])] ["CljM.range" [0 10 0] :none] ["CljM.take" [2 [1 2 3]] (seq [1 2])]
           ["CljM.nth3" [{} -1 :nf] :nf] ["CljM.sort" [#{3 1 2}] (seq [1 2 3])] ["CljM.sort" [[1 "a"]] :none]
           ["CljM.subs3" ["abc" 1 2] "b"] ["CljM.subs" ["😀" 0] :none]
           ["CljM.name" [:a/b] "b"] ["CljM.keyword" ["a/b"] :a/b] ["CljM.count" ["ab"] 2] ["CljM.count" ["😀"] :none]
           ["CljM.hashMapOk" [{:a 1}] :none]]]
    (is (m/strict= expected (apply run-op k args)) (str k " " (pr-str args))))
  (doseq [[k args expected]
          [["CljM.str" [1 :a nil "s" \c -12] "1:asc-12"] ["CljM.merge" [nil false] nil] ["CljM.merge" [5] 5]
           ["CljM.max" [3 9 2] 9] ["CljM.max" ["a"] "a"] ["CljM.concat" [[1] '(2)] (seq [1 2])]]]
    (is (m/strict= expected (apply run-args k args)) (str k " " (pr-str args)))))

(deftest jolt-agrees-with-the-op-table
  (testing "the expected answers above are Jolt's"
    (is (m/strict= '(1 2) (seq '(1 2))))
    (is (m/strict= [:a 1] (first {:a 1})))
    (is (m/strict= #{1 2} (into #{} [1 1 2])))
    (is (m/strict= (seq [1 2 3]) (sort #{3 1 2})))
    (is (= "b" (subs "abc" 1 2)))
    (is (= "1:asc-12" (str 1 :a nil "s" \c -12)))
    (is (nil? (apply merge [nil false])))
    (is (= :a/b (keyword "a/b"))))
  (testing "distinct of a set or a map: Jolt answers where the JVM throws"
    (is (m/strict= (distinct #{1 2 3}) (run-op "CljM.distinct" #{1 2 3})))
    (is (m/strict= (distinct {:a 1}) (run-op "CljM.distinct" {:a 1})))
    (is (m/strict= (distinct [1 2 1]) (run-op "CljM.distinct" [1 2 1])))))

(deftest map-entries
  (let [e (first {:a 1})]
    (testing "a map entry is its own value: map-entry?, key and val tell it from the vector [k v]"
      (doseq [[k args expected]
              [["CljM.first" [{:a 1}] e] ["CljM.mapEntryQ" [e] true] ["CljM.mapEntryQ" [[:a 1]] false]
               ["CljM.mapEntryQ" [(first {:a 1 :b 2})] true]
               ["CljM.key" [e] :a] ["CljM.val" [e] 1] ["CljM.key" [[:a 1]] :none] ["CljM.val" [nil] :none]
               ["CljM.findV" [{:a 1 :b 2} :b] (find {:a 1 :b 2} :b)] ["CljM.findV" [{:a 1} :z] nil]
               ["CljM.findV" [nil :a] nil] ["CljM.findV" [[5 6] 1] (find [5 6] 1)] ["CljM.findV" [#{1} 1] :none]
               ["CljM.empty" [e] nil] ["CljM.empty" [[1]] []] ["CljM.empty" [{:a 1}] {}] ["CljM.empty" [#{1}] #{}]
               ["CljM.empty" ['(1)] ()] ["CljM.empty" [(map inc [1])] ()] ["CljM.empty" ["s"] nil] ["CljM.empty" [nil] nil]]]
        (let [r (apply run-op k args)]
          (is (m/strict= expected r) (str k " " (pr-str args)))
          (is (= (map-entry? expected) (map-entry? r)) (str k " " (pr-str args) ": map entry")))))
    (testing "every op that does not name a map entry treats it as the vector [k v]"
      (doseq [[k args expected]
              [["CljM.vectorQ" [e] true] ["CljM.mapQ" [e] false] ["CljM.count" [e] 2] ["CljM.nth" [e 1] 1]
               ["CljM.get" [e 0] :a] ["CljM.conj1" [e 2] [:a 1 2]] ["CljM.assoc" [e 0 :b] [:b 1]]
               ["CljM.eq" [e [:a 1]] true] ["CljM.seq" [e] (seq [:a 1])] ["CljM.conj1" [{} e] {:a 1}]
               ["CljM.invoke" [e 0] :a]]]
        (let [r (apply run-op k args)]
          (is (m/strict= expected r) (str k " " (pr-str args)))
          (is (not (map-entry? r)) (str k " " (pr-str args) ": no map entry")))))))

(deftest hash-order-taint
  (testing "a seq over a hash-ordered collection has its elements but no order"
    (let [ks (run-op "CljM.keys" (big-map))]
      (is (:writ.lean.clj-model/unordered (meta ks)))
      (is (m/strict= (keys (big-map)) ks))
      (is (m/strict= (map identity (reverse (keys (big-map)))) ks) "compared as a multiset")))
  (testing "(first (keys m)) is no claim on a hash map; (sort (keys m)) is"
    (let [f (:counts (s/run-model-row {:id :showcase/first-keys :form '(first (keys m)) :params '[[m :kmap]]}))
          r (:counts (s/run-model-row {:id :showcase/sort-keys :form '(sort (keys m)) :params '[[m :kmap]]}))]
      (is (zero? (:model-bug f)))
      (is (pos? (:no-claim f)) "the first key of a map of 9+ entries depends on hash order")
      (is (zero? (:model-bug r)))
      (is (zero? (:no-claim r)) "sorting forgets the order")))
  (testing "a hash map never shrinks back into an array map"
    (let [{:keys [counts]} (s/run-model-row
                            {:id :showcase/hash-map-dissoc :params '[[x :int]]
                             :form '(vec (keys (dissoc (hash-map :a 1 :b 2 :c 3 :d 4 :e 5 :f 6 :g 7 :h 8 :i x) :a)))})]
      (is (zero? (:model-bug counts)))
      (is (zero? (:agree counts)) "an 8-entry hash map's order is never claimed")
      (is (pos? (:no-claim counts))))
    (is (= :none (run-op "CljM.dissoc" (big-map) :k0)))
    (is (instance? clojure.lang.PersistentHashMap (dissoc (big-map) :k0 :k1)) "the Jolt fact, as on the JVM"))
  (testing "a small map is an array map: its iteration order is known"
    (is (= '(:b :a) (run-op "CljM.keys" (array-map :b 1 :a 2))))
    (is (= '(:b :a) (keys (array-map :b 1 :a 2))))))

(deftest a-set-takes-one-argument
  (testing "a set called with a default throws on Jolt (ArityException), so the model makes no
            claim; a map takes one"
    (is (thrown? clojure.lang.ArityException (#{1} 1 :d)))
    (is (= :none (run-op "CljM.invoke3" #{1} 1 :d)))
    (is (= :none (run-op "CljM.invoke3" #{} 1 :d)))
    (is (= 1 (run-op "CljM.invoke3" {:a 1} :a :d)))))

(deftest a-set-literal-with-computed-elements
  ;; writ-c7d.135: Jolt throws on two equal elements (by =, [0] and (0) too), so the model
  ;; claims only a literal whose elements are distinct, a set whose order it does not state
  (let [lit (fn [a b c] (try #{a b c} (catch Exception _ :throws)))]
    (is (= :throws (lit 0 0 1)))
    (is (= :throws (lit [0] '(0) 1)))
    (doseq [a [0 1 nil :a [0] 1.0] b [0 2 nil '(0) :a] c [3 1]
            :let [j (lit a b c) k (run-args "CljM.setLit" a b c)]]
      (if (= :throws j)
        (is (= :none k) (pr-str [a b c]))
        (is (or (= :none k) (and (set? k) (= j k))) (pr-str [a b c j k])))))
  (is (= #{1 2} (run-args "CljM.setLit" 1 2)))
  (is (= :none (run-args "CljM.setLit" 1 1)))
  (testing "its order is unknown: first of it is no claim"
    (is (nil? (m/evaluate '(Option.bind (CljM.setLit (CljM.V.vcons (CljM.V.vlong 1) (CljM.V.vcons (CljM.V.vlong 2) CljM.V.vnil))) CljM.first))))))

(deftest contains?-of-a-set-is-membership
  ;; writ-c7d.79: (contains? (set xs) k) is CljM.memSet, membership by hashed-key equivalence
  ;; whatever the order of xs or its duplicates
  (doseq [xs [[] [1 2 1] '(1 nil) [[0] '(0)] [0.0 -0.0] [1.5 :a] {:a 1 :b 2} #{1 2} "ab" nil]
          k [0 1 nil [0] '(0) 0.0 -0.0 1.5 :a [:a 1] \a]
          :let [j (contains? (set xs) k) r (run-op "CljM.memSet" xs k)]]
    (is (or (= :none r) (= j r)) (pr-str [xs k j r])))
  (is (true? (run-op "CljM.memSet" [1 2 1] 1)))
  (is (false? (run-op "CljM.memSet" [1 2 1] 3)))
  (is (= :none (run-op "CljM.memSet" 5 1)) "(set 5) throws"))

(deftest functions-are-a-second-sort
  (testing "higher-order calls take Lean lambdas; values in function position are invoked"
    (doseq [[form ok?] '[[(fn [xs] (map (fn [x] (* x x)) xs)) true]
                         [(fn [m k] (m k)) true]
                         [(fn [xs] (filter #{1 2} xs)) true]
                         [(fn [xs] (map (comp inc (partial * 2)) xs)) true]
                         [(fn [xs] (let [f (fn [x] (inc x))] (f (first xs)))) true]
                         [(fn [x] (fn [y] y)) false]
                         [(fn [x] [inc]) false]]]
      (let [r (try (tr/translate form 'writ.lean.clj-model-colls-test 'f) :ok
                   (catch clojure.lang.ExceptionInfo ex (:reason (ex-data ex))))]
        (is (= (if ok? :ok :escaping-fn) r) (pr-str form)))))
  (testing "a fn literal picks its arity per call, as Clojure does"
    (let [{:keys [counts]} (s/run-model-row
                            {:id :showcase/arity :params '[[a :int] [b :int]]
                             :form '[((fn ([x] [:one x]) ([x & r] [:many r])) a) ((fn ([x] x) ([x & r] r)) a b)]})]
      (is (zero? (:model-bug counts)))
      (is (zero? (:no-claim counts))))))

(deftest map-showcase
  (testing "Ansatz's summarize over Value: select-keys, update, reduce over a vector of keys"
    (let [{:keys [counts]} (s/run-model-row
                            {:id :showcase/summarize :params '[[m :value]]
                             :form '(let [r (update (select-keys m [:a :b]) :a (fn [x] (if (int? x) x 0)))]
                                      (assoc r :sum (reduce (fn [acc k] (+ acc (get r k 0))) 0 [:a :b])))})]
      (is (zero? (:model-bug counts)))
      (is (pos? (:agree counts)))))
  (testing "Ansatz's key-names: sorted keys of a map as strings"
    (let [{:keys [counts]} (s/run-model-row {:id :showcase/key-names :params '[[m :kmap]]
                                             :form '(mapv name (sort (keys m)))})]
      (is (zero? (:model-bug counts)))
      (is (pos? (:agree counts))))))

(deftest varargs-and-case
  (is (= {:clj-model/fixed 1 :clj-model/rest? true} (:arity (b/info 'sum3))))
  (let [sum3 (eval sum3-src)
        code (eval code-src)]
    (is (= 6 (sum3 1 2 3)))
    (let [{:keys [counts]} (s/check-model 'sum3 sum3 [[1 2 3] [0 -1 7] [Long/MAX_VALUE 1 0] [Long/MIN_VALUE -1 0]])]
      (is (zero? (:model-bug counts)))
      (is (= 4 (:agree counts)) "past long range Jolt promotes, and so does the model"))
    (is (= [1 2 2 0] (mapv code ["a" "b" "c" "z"])))
    (let [{:keys [counts]} (s/check-model 'code code (map vector ["a" "b" "c" "z" "" "😀"]))]
      (is (zero? (:model-bug counts)))
      (is (= 6 (:agree counts))))))
