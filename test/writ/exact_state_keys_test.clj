(ns writ.exact-state-keys-test
  "writ-c7d.128: a search tells states apart as code can, not by =."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.state-search :as ss]
            [writ.spec.gen]
            [writ.spec.model-search :as ms]
            [writ.spec.liveness :as lv]
            [writ.spec-demo.split-tally-live-spec]
            [writ.spec-demo.conj-end-spec]))

(deftest a-list-met-after-a-vector-is-searched
  (testing "the list's conj breaks the invariant; = took it for the vector seen first"
    (let [r (spec/check 'writ.spec-demo.conj-end-spec {:adequacy false :seed 42})
          st (into {} (map (juxt (comp str :law) :status)) (:laws r))]
      (is (= :failed (get st "conj-end#always")))
      (is (= :tested (get st "conj-end#deadlock"))))))

(deftest a-search-keeps-apart-what-a-step-tells-apart
  (let [start? #(or (= :start %) (and (map? %) (:start %)))
        moves (fn [ys] (fn [s v] (if (start? v) (mapv (fn [y] {:ps [{:kind :step :step s :v y}] :to [s y]}) ys) [])))
        n (fn [ys & [x]] (:states (ss/search {:entry 'a :x (or x :start) :moves (moves ys) :wait? (constantly false)})))]
    (is (= 3 (n [[1 2] '(1 2)])) "a vector and a list")
    (is (= 3 (n [{:a 1 :b 2} (writ.spec.gen/->Drawn 1 2)])) "a map and a record")
    (is (= 3 (n [0.0 -0.0])) "0.0 and -0.0")
    (is (= 3 (n [1 1.0])) "1 and 1.0")
    (is (= 3 (n [[1 2] '(1 2)] {:start true :z ##NaN})) "a vector and a list, from a start holding a NaN")
    (is (= 2 (n [[##NaN] [##NaN]] {:start true :z ##NaN})) "a NaN and a NaN, from a start holding one")
    (is (= 2 (n [{:a [1 {:b #{2}}]} {:a [1 {:b #{2}}]}])) "plain values by =")
    (is (= 2 (n [{:a [1 2.5]} {:a [1 2.5]}])) "a double the same as itself")))

(deftest the-model-checker-keys-keep-apart-what-a-step-tells-apart
  (is (not= (ms/state-key 0.0) (ms/state-key -0.0)))
  (is (not= (ms/state-key '(1 2)) (ms/state-key (map identity [1 2]))))
  (is (= (ms/state-key ##NaN) (ms/state-key ##NaN))))

(deftest a-liveness-graph-is-not-searched-over-states-merged-by-=
  (testing "the vector and the list would be one node, with the moves of the first"
    (is (:open (lv/state-graph "writ.spec-demo.conj-end-spec" {:xs :none} 20 {}))))
  (testing "a node holding a NaN is found again: every move's target is a node with moves"
    (let [g (lv/state-graph "writ.spec-demo.split-tally-live-spec" {:n 1 :z ##NaN} 20 {})]
      (is (not (:open g)))
      (is (every? #(contains? (:succ g) %) (for [[_ ms] (:succ g), m ms] (:to m)))))))

(deftest exact=-tells-apart-what-=-merges
  (let [e ss/exact=]
    (is (not (e [1 2] '(1 2))))
    (is (not (e '(1 2) (map identity [1 2]))))
    (is (not (e 0.0 -0.0)))
    (is (not (e (sorted-map 1 2) {1 2})))
    (is (not (e (writ.spec.gen/->Drawn 1 2) {:a 1 :b 2})))
    (is (not (e (first {1 2}) [1 2])))
    (is (e ##NaN ##NaN))
    (is (e {:a [1 2.5] :b '(1)} {:a [1 2.5] :b '(1)}))
    (is (e #{[1] 2} #{2 [1]}))))
