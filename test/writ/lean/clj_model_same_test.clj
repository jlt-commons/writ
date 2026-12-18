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
            [writ.lean.clj-model-support :as s]
            [writ.spec]))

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

;; ── writ.spec/same (writ-c7d.112) ───────────────────────────────────────────────────────

(defrecord P [a b])
(defrecord Q [a b])

(def same-values
  "Values to compare with writ.spec/same: NaN, the infinities and the zeros, alone and inside
  vectors, lists, seqs, maps (as value and as key), sets, map entries and records."
  (let [nan ##NaN]
    [nil 1 1.0 -0.0 0.0 nan ##Inf ##-Inf "s" :k
     [nan] [1.0] (list nan) (seq [nan]) [nan [nan]] [##Inf] [1 nan] []
     {:a nan} {:a 1.0} {:a nan :b 1} {:b 1 :a nan} {:a {:b nan}} {:a {:b 1}} {nan 1} {}
     #{nan} #{1.0} #{} (first {:a nan}) [:a nan]
     (->P 1 nan) (->P 1 1.0) (->Q 1 nan) {:a 1 :b nan}]))

(deftest same-answers-as-writ-spec-same
  (doseq [x same-values y same-values]
    (is (m/agree? (m/evaluate-op "CljM.sameV" x y) #(writ.spec/same x y)) (pr-str x y))))

(deftest same-claims-what-eq-cannot
  (testing "a NaN, alone or at any depth, is the same as itself"
    (doseq [x [##NaN [##NaN] (list ##NaN) {:a ##NaN} {:a {:b ##NaN}} [:a ##NaN] [##NaN [##NaN]]]]
      (is (= {:some true} (m/evaluate-op "CljM.sameV" x x)) (pr-str x))
      (is (nil? (m/evaluate-op "CljM.eq" x x)) (pr-str x))))
  (testing "and not the same as anything else"
    (doseq [[x y] [[##NaN 1.0] [##NaN ##Inf] [{:a ##NaN} {:a 1.0}] [[##NaN] [1 ##NaN]]
                   [{:a ##NaN :b 1} {:a ##NaN :b 2}] [1 1.0]]]
      (is (= {:some false} (m/evaluate-op "CljM.sameV" x y)) (pr-str x y))
      (is (= {:some false} (m/evaluate-op "CljM.sameV" y x)) (pr-str y x)))))
