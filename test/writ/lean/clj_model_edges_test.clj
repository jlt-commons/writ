(ns writ.lean.clj-model-edges-test
  "The model at the edges of what it reads, against Jolt: constants whose order is no
   literal's, map literals with computed keys, recursive callees that swap, shadow and wrap
   the fns they take, writ's own `drive` and `indexed?` beside the copies the model has of
   them, and refinements whose :build makes values the base's generator does not."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.callees :as callees]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model.literal :as lit]
            [writ.lean.clj-model.sources :as sources]
            [writ.lean.clj-model-support :as s]
            [writ.lean.core-support :as core-support]
            [writ.source :as source]
            [writ.spec]
            [writ.spec.instrument :as instrument]
            [writ.spec-demo.kernel-built-edges-spec]
            [writ.spec-demo.kernel-model-edges :as e]))

(use-fixtures :once (fn [f] (core-support/isolated-session (fn [] (kl/ensure-session!) (f)))))

(def ^:private this-ns 'writ.lean.clj-model-edges-test)

(defonce ^:private counter (atom 0))

(defn- against-jolt
  "The counts of the model of fn `form` against Jolt on argument tuples, with any call the
   model gets wrong; or :refused."
  [form tuples]
  (let [k (str "edges.f" (swap! counter inc))
        arity (try (binding [callees/*find-source* sources/find-source
                             callees/*find-constant* sources/find-constant]
                     (s/define-model! k form this-ns))
                   (catch clojure.lang.ExceptionInfo ex
                     (if (= :clj/refused (:kind (ex-data ex))) :refused (throw ex))))]
    (if (= :refused arity)
      :refused
      (let [f (binding [*ns* (the-ns this-ns)] (eval form))
            r (s/faithfulness k {:clj-model/fixed (:fixed arity) :clj-model/rest? (:rest? arity)} f tuples)]
        (assoc (:counts r) :bad (:model-bugs r))))))

(defn- faithful [form tuples]
  (let [r (against-jolt form tuples)]
    (is (map? r) (str (pr-str form) " is refused"))
    (is (= [] (:bad r)) (pr-str form))
    r))

;; ── Constants ───────────────────────────────────────────────────────────────────────────

(deftest a-sorted-constant-is-refused
  (testing "its order is its comparator's, not the order entries went in"
    (doseq [form '[(fn [] (first (assoc e/by-name :a 1)))
                   (fn [] (seq (into e/by-name {:a 1})))
                   (fn [] (seq (assoc e/descending 3 1)))
                   (fn [] (get e/by-name "x"))
                   (fn [] (conj e/names :a))]]
      (is (= :refused (against-jolt form [[]])) (pr-str form))))
  (testing "nor as a value inside one, or a shared literal"
    (is (nil? (sources/find-constant #'e/holding-sorted)))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"sorted" (m/encode [(sorted-set 1)])))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"sorted" (lit/shared! #{{:a (sorted-map 1 2)}}))))
  (testing "a var whose literal was replaced by an equal sorted map"
    (is (= {:value {:b 2 :c 3}} (sources/find-constant #'e/plain-map)))
    (with-redefs [e/plain-map (sorted-map :b 2 :c 3)]
      (is (nil? (sources/find-constant #'e/plain-map))))))

(deftest a-small-hash-map-constant-claims-no-order
  (is (instance? clojure.lang.PersistentHashMap e/small-hash))
  (doseq [form '[(fn [] (vec (vals (merge e/small-hash {:q 1}))))
                 (fn [] (first (assoc e/small-hash :a 1)))
                 (fn [] (first e/small-hash))]]
    (is (= 1 (:no-claim (faithful form [[]]))) (pr-str form)))
  (doseq [form '[(fn [] (get e/small-hash :x)) (fn [] (count e/small-hash))
                 (fn [] (= e/small-hash {:x 3 :y 2 :z 1})) (fn [] (assoc e/small-hash :a 1))
                 (fn [] [e/entry (first e/entry) (vector? e/entry)])]]
    (is (= 1 (:agree (faithful form [[]]))) (pr-str form)))
  (is (= {:some {:x 3 :y 2 :z 1}} (m/evaluate (list 'Option.some (symbol (lit/shared! e/small-hash)))))))

;; ── Map literals ────────────────────────────────────────────────────────────────────────

(deftest map-literals-with-computed-keys
  (let [vs [0 1 -1 1N :a nil "a" [1] '(1) {:a 1} {:a 1N}]]
    (doseq [form '[(fn [a b] {a 1 b 2}) (fn [a b] (seq {a 1 b 2 :z 3}))]]
      (let [r (faithful form (for [a vs b vs] [a b]))]
        (is (pos? (:throws r)) "two equal keys throw")
        (is (< 50 (:agree r)))))
    (is (pos? (:agree (faithful '(fn [a] {a 1 :b 2 :c 3 :d 4 :e 5 :f 6 :g 7 :h 8 :i 9}) (map vector vs)))))
    (testing "past 8 entries its order is its hash's"
      (is (zero? (:agree (faithful '(fn [a] (vec (keys {a 1 :b 2 :c 3 :d 4 :e 5 :f 6 :g 7 :h 8 :i 9})))
                                   (map vector vs))))))))

(deftest a-map-literal-with-a-nan-key-is-refused
  (testing "Jolt's eval of a form built as data loses the value at a NaN key"
    (doseq [form '[(fn [a] (vals {##NaN a})) (fn [a] (vals {##NaN 1 :b a})) (fn [a] (vals '{##NaN 1}))
                   (fn [a] (:k {:k {##NaN 1}}))]]
      (is (= :refused (against-jolt form [[0]])) (pr-str form))))
  (is (= 1 (:agree (faithful '(fn [a] (count #{##NaN a})) [[0]]))))
  (is (= 1 (:agree (faithful '(fn [a] (vec (vals {[##NaN] a ##Inf 2}))) [[0]])))))

;; ── Recursive callees that take fns ─────────────────────────────────────────────────────

(deftest recursive-callees-that-take-fns
  (doseq [call '[(e/swapping inc dec n 0) (e/swapping inc (fn [x] (* 2 x)) n 1)
                 (e/nested inc n) (e/even-with inc n) (e/even-with {1 2} n) (e/odd-with (comp inc inc) n)
                 (let [inc dec] (e/even-with inc n))
                 (let [f 7] (e/even-with (fn [n] (+ n f)) n))
                 (e/even-with (fn [g] (+ g n)) n)]]
    (is (= 5 (:agree (faithful (list 'fn '[n] call) [[0] [1] [2] [3] [-1]]))) (pr-str call)))
  (testing "a recursion that changes the fn it takes, or a fn that enters it again, is refused"
    (doseq [call '[(e/shadowed-f dec n 10) (e/wrapping inc n 0)
                   (e/nested (fn [x] (e/nested inc x)) n)]]
      (is (= :refused (against-jolt (list 'fn '[n] call) [[1]])) (pr-str call)))))

;; ── writ's own fns, modelled by a copy ──────────────────────────────────────────────────

(deftest the-models-drive-is-writs
  (testing "on each kind of step, and at the step limit"
    (doseq [start '[[:Done] [:Done 1] [:Done 1 2] [:Do 1] [:Do 1 2] [:Do 1 2 3] nil "x" [] :Done (list :Done 1)]]
      (is (= 1 (:agree (faithful (list 'fn [] (list 'writ.spec/drive start
                                                    '(fn [st r] (if (< st 5) [:Do st (inc st)] [:Done [st r]]))
                                                    '(fn [q] [q])))
                                 [[]])))
          (pr-str start)))
    (doseq [last-step [999 1000]]
      (is (= 1 (:agree (faithful (list 'fn [] (list 'writ.spec/drive [:Do 0 1]
                                                    (list 'fn '[st r] (list 'if (list '< 'st last-step) '[:Do st (inc st)] '[:Done st]))
                                                    '(fn [q] q)))
                                 [[]])))
          (str last-step))))
  (testing "its definition is the one sources/writ-modelled was written from: a change here needs one there"
    (is (= '(loop [s s, reqs [], n 0]
              (cond
                (and (vector? s) (= :Done (first s))) {:result (second s) :requests reqs}
                (>= n max-steps) {:error (str "the core did not finish in " max-steps " steps") :requests reqs}
                (and (vector? s) (= :Do (first s)) (= 3 (count s)))
                (recur (step (nth s 2) (respond (second s))) (conj reqs (second s)) (inc n))
                :else {:error (str "a step is [:Do request state] or [:Done result], had " (pr-str s))
                       :requests reqs}))
           (last (get (source/read-ns-defns 'writ.spec.values) 'drive))))))

(deftest the-models-indexed?-is-writs
  (let [dbs [{} {1 {:id 1 :e "a"}} {1 {:id 1 :e "a"} 2 {:id 2 :e "a"}} {1 {:id 1 :e "a"} 2 {:id 2}} {1 {:id 2}}
             {1 nil} {nil nil} nil [] [[1 {:id 1}]] {1 {:id 1} 2 {:id 2}} {1 3} {:a [1]}]]
    (doseq [unique [[] [:e] [:e :id]]]
      (is (= (count dbs) (:agree (faithful (list 'fn '[db] (list 'writ.spec/indexed? :id unique 'db)) (map vector dbs))))
          (pr-str unique)))))

;; ── Laws ────────────────────────────────────────────────────────────────────────────────

(defn- checked? [prop]
  (let [sp 'writ.spec-demo.kernel-built-edges-spec
        refines (into {} (map (juxt :name identity)) (:refines (instrument/entry sp nil)))]
    (= :checked (:kernel (kl/check-law sp 'edge prop {:writ.spec/refines refines} {:max-heartbeats 3000000})))))

(deftest a-law-over-a-built-refinement-covers-what-its-build-makes
  (testing "keys in another order, a key the type does not name"
    (is (= [:b :a] (keys (e/reorder {:a 1 :b 2}))))
    (is (not (checked? '(forall [r Reordered] (= :a (first (keys r)))))))
    (is (not (checked? '(forall [r Widened] (= 1 (count r))))))
    (is (not (checked? '(forall [r Widened] (= r {:a (:a r)}))))))
  (testing "the predicate, and no more"
    (is (checked? '(forall [r Reordered] (<= (:a r) (:b r)))))
    (is (checked? '(forall [n Small] (< n 5))))
    (is (not (checked? '(forall [n Small] (< n 4)))))))

(deftest a-lazy-seq-not-realised-does-not-throw
  (is (false? (eval '(writ.spec/throws? (let [_ (distinct 5)] 1)))))
  (is (not (checked? '(forall [n Int] (writ.spec/throws? (let [x (distinct n)] 1))))))
  (is (checked? '(forall [n Int] (writ.spec/throws? (distinct n))))))
