(ns writ.lean.collect-axioms-test
  "writ.lean.core/collect-axioms keeps each declaration's axioms once found: its answers are
  the walk of the whole closure's, on Init's declarations and its cycles."
  (:require [clojure.test :refer [deftest is]]
            [writ.lean.expr :as e]
            [writ.kernel.init-env :as init]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]))

(defn- names-in [x]
  (let [acc (volatile! #{})]
    (letfn [(go [x]
              (case (e/tag x)
                :const (vswap! acc conj (e/const-name x))
                :app (do (go (e/app-fn x)) (go (e/app-arg x)))
                :lam (do (go (e/lam-type x)) (go (e/lam-body x)))
                :forall (do (go (e/forall-type x)) (go (e/forall-body x)))
                :let (do (go (e/let-type x)) (go (e/let-value x)) (go (e/let-body x)))
                :mdata (go (e/mdata-expr x))
                :proj (go (e/proj-struct x))
                nil))]
      (go x))
    @acc))

(defn- walked
  "The axioms n rests on, by walking its whole closure afresh."
  [environment n]
  (loop [todo [(name/from-string n)] visited #{} axioms #{}]
    (if-let [c (peek todo)]
      (if (visited c)
        (recur (pop todo) visited axioms)
        (let [ci (env/lookup! environment c)
              deps (cond-> (names-in (:type ci))
                     (and (#{:def :thm :opaque} (:kind ci)) (:value ci)) (into (names-in (:value ci)))
                     (= :induct (:kind ci)) (into (:ctors ci)))]
          (recur (into (pop todo) deps) (conj visited c)
                 (cond-> axioms (= :axiom (:kind ci)) (conj (name/->string c))))))
      (vec (sort axioms)))))

(deftest the-kept-answers-are-the-walks
  (let [E @init/env
        ns (->> (keys (:constants E)) (map str) sort (take-nth 37) vec)]
    (is (< 150 (count ns)))
    (doseq [n (concat ["Classical.em" "Quot.sound" "Nat.rec" "List.cons" "Eq.mpr" "funext"] ns)]
      (is (= (walked E n) (a/collect-axioms E n) (a/collect-axioms E n)) n))))
