(ns writ.lean.clj-model-same-test
  "`CljM.eqS`, `=` with a structural fast path (`CljM.ident`): it answers as `CljM.eq` does
  on every pair, the same term answers true at once, and a double or a seq of unknown order
  never takes the fast path."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.kernel.tc :as ktc]
            [writ.lean.core :as a]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.literal :as lit]
            [writ.lean.clj-model-support :as s]))

(use-fixtures :once s/setup)

(defn- whnf-str [op x y]
  (let [c #(e/const' (name/from-string %) [])]
    (e/->string (ktc/whnf (ktc/mk-tc (a/env)) (e/app (e/app (c op) (lit/value-expr x)) (lit/value-expr y))))))

(def values
  [nil true 1 -2 "s" :k 'y \c [1] '(1) (seq [1]) [] {} #{} {:a 1} {:a 1 :b 2} {:b 2 :a 1} #{1 2}
   [:x {1 {:id 1 :pc [:l11 1 :none]}}] (first {:a 1}) [:a 1] 1.5])

(deftest eqS-answers-as-eq
  (doseq [x values y values]
    (is (= (m/evaluate-op "CljM.eq" x y) (m/evaluate-op "CljM.eqS" x y)) (pr-str x y))))

(deftest the-same-term-is-the-fast-path
  (doseq [x (remove #(or (double? %) (and (coll? %) (some double? %))) values)]
    (is (= "Bool.true" (whnf-str "CljM.ident" x x)) (pr-str x)))
  (testing "no fast path through a double, nor between a vector and a list"
    (is (= "Bool.false" (whnf-str "CljM.ident" 1.5 1.5)))
    (is (= "Bool.false" (whnf-str "CljM.ident" [1] '(1))))))
