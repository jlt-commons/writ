(ns writ.prove.rewrite.linear
  "Integer arithmetic in linear normal form, {:c const :m {atom coef}}, and
  deciding whether a set of linear constraints over the integers has no
  solution.  Pure: nothing here reads a context."
  (:require [writ.prove.term :as t :refer [head]]))

(defn lin+ [a b] {:c (+ (:c a) (:c b)) :m (merge-with + (:m a) (:m b))})
(defn lin* [k a] {:c (* k (:c a)) :m (into {} (map (fn [[x v]] [x (* k v)])) (:m a))})

(defn lin->term [{:keys [c m]}]
  (let [pairs (vec (t/sort-printed first (remove (comp zero? second) m)))]
    (cond (empty? pairs) [:lit c]
          (and (zero? c) (= 1 (count pairs)) (= 1 (second (first pairs)))) (ffirst pairs)
          :else [:lin c pairs])))

(defn lin-neg-canon
  "A difference d, for d = 0, written so its first coefficient is positive:
  d = 0 and -d = 0 are one fact."
  [lf]
  (let [x (lin->term lf)]
    (if (and (= :lin (head x)) (neg? (second (first (nth x 2)))))
      (lin->term (lin* -1 lf))
      x)))

(defn- gcd [a b] (if (zero? b) (abs a) (recur b (mod a b))))

(defn- tighten
  "c + sum k*x >= 0 over integers, divided through by the gcd of the ks
  with the constant rounded down: 2x - 1 >= 0 is x - 1 >= 0."
  [{:keys [c m]}]
  (let [m (into {} (remove (comp zero? val)) m)
        g (reduce gcd 0 (vals m))]
    (if (> g 1)
      {:c (quot (- c (mod c g)) g) :m (into {} (map (fn [[x k]] [x (quot k g)])) m)}
      {:c c :m m})))

(def ^:private infeasible-memo
  "infeasible?'s answers, by its constraints in order: a search asks the
  same question many times over, under facts that come and go with its
  case splits.  A pure function's answers, so shared by every search;
  emptied when it grows large."
  (atom {}))

(declare infeasible*)

(defn infeasible?
  "Do these integer constraints, each c + sum k*x >= 0, have no solution?
  Fourier-Motzkin elimination, tightened at each step for integers: a
  true answer is a proof, a false one only means no proof was found."
  [cs]
  (let [cs (vec cs)
        hit (find @infeasible-memo cs)]
    (if hit
      (val hit)
      (let [r (infeasible* cs)]
        (swap! infeasible-memo #(assoc (if (< (count %) 20000) % {}) cs r))
        r))))

(defn- infeasible*
  [cs]
  ;; an atom is a term, and equal terms made apart are apart objects: each
  ;; is put in once, so a map holding it finds it by identity, not by
  ;; comparing the terms.  The keys are the same, so is everything else
  (let [canon (volatile! {})
        one (fn [k] (or (get @canon k) (do (vswap! canon assoc k k) k)))
        cs (map (fn [c] (update c :m #(into {} (map (fn [[k v]] [(one k) v])) %))) cs)]
  (loop [cs (map tighten cs), budget 400]
    (let [cs (distinct cs)]
      (cond
        (some #(and (empty? (:m %)) (neg? (:c %))) cs) true
        (> (count cs) budget) false
        :else
        (if-let [x (first (mapcat (comp keys :m) cs))]
          (let [{pos true neg false} (group-by #(pos? (get-in % [:m x])) (filter #(get-in % [:m x]) cs))
                rest (remove #(get-in % [:m x]) cs)
                combined (for [p pos, q neg
                               :let [a (get-in p [:m x]) b (- (get-in q [:m x]))]]
                           (tighten (lin+ (lin* b p) (lin* a q))))]
            (recur (concat rest combined) budget))
          false))))))
