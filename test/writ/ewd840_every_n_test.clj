(ns writ.ewd840-every-n-test
  "quint's lean/Tests/TemporalProofs.lean (Apache-2.0, Copyright 2022 Informal Systems):
  ewd840's `liveness` for every ring size N (writ-c7d.36), as Quint proves it, where
  writ.spec-demo.ewd840-proof-spec proves it at N=3.  The ring's size is the length of the
  state's vectors, so each obligation ranges over rings of every size: writ's prover proves
  each over vectors of unknown length and ranges of symbolic size, and the kernel checks
  the composition, which is the same for every N."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.walk :as walk]
            [writ.lean.clj-model.laws :as laws]
            [writ.lean.core-support :as core-support]
            [writ.lean.temporal :as tl]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.liveness :as lv]
            [writ.spec.liveness-rank :as rank]
            writ.spec-demo.ewd840-n-proof-spec))

(use-fixtures :once core-support/isolated-session)

(def ^:private s 'writ.spec-demo.ewd840-n-proof-spec)

(defn- clj-of
  "A law's body as Clojure: writ's (=> a b) as (or (not a) b)."
  [body]
  (walk/postwalk #(if (and (seq? %) (= '=> (first %))) (list 'or (list 'not (second %)) (nth % 2)) %) body))

(defn- tuples [vs k] (if (zero? k) [[]] (for [t (tuples vs (dec k)) v vs] (conj t v))))

(defn- rings
  "Every state of Typed with N nodes."
  [n]
  (for [a (tuples [true false] n) c (tuples [:white :black] n) t (range n) tc [:white :black]]
    {:active a :color c :tpos t :tcolor tc}))

(deftest the-obligations-hold-of-small-rings
  (let [e (get @spec/registry s)
        pl (rank/plan (assoc (bh/law-ctx e) :spec-ns s) (first (lv/properties e)))]
    (is (= [] (:unstated pl)))
    (doseq [l (:laws pl)
            :let [[_ [_ t] body] (:prop l)
                  f (binding [*ns* (find-ns s)] (eval (list 'fn ['in] (clj-of body))))]
            :when (not= 'Any t)
            n [1 2 3 4]]
      (is (every? #(boolean (f %)) (rings n)) (str (:name l) " at N=" n)))))

(deftest liveness-for-every-ring-size
  ;; The laws' trials draw rings of up to the default 50 nodes, each state of a ring of N
  ;; nodes with N*N moves.  A law's searches stop at their heartbeat budget, and the runs it
  ;; samples instead stop at theirs (writ.spec.state-search, writ-c7d.99): such a law is
  ;; inconclusive, never passed.  The proofs range over every N whatever the draws.
  (let [r (spec/check s {:seed 42 :adequacy false :cache false :kernel {}})
        p (first (:temporals r))]
    (testing "writ's prover proves every obligation over rings of every size"
      (is (= 14 (count (:obligations p))))
      (is (every? #(= :proved (:status %)) (:obligations p)) (str (:obligations p))))
    (testing "the kernel checks the composition: the obligations give liveness"
      (is (= :kernel-checked (get-in p [:kernel :status])) (str (:kernel p)))
      (is (= :proved (:verdict p)) (str (:reasons p))))))
