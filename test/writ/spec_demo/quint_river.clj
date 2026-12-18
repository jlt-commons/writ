(ns writ.spec-demo.quint-river
  "quint's examples/puzzles/river/river.qnt (Apache-2.0, Copyright 2023 Informal Systems;
  Igor Konnov): the farmer carries the wolf, the goat and the cabbage across the river,
  one at a time.  The state is {:origin #{..} :boat #{..} :destination #{..}}, each a set
  of the names quint uses."
  (:require [clojure.set :as set]))

(defn- init
  "quint's `init`: everybody on the origin bank, the boat empty."
  [_]
  [:ready {:origin #{"wolf" "goat" "cabbage" "farmer"} :boat #{} :destination #{}}])

(defn safe?
  "isSafe: the goat is not left with the cabbage, nor the wolf with the goat, without the
  farmer."
  [location]
  (and (or (not (set/subset? #{"goat" "cabbage"} location)) (contains? location "farmer"))
       (or (not (set/subset? #{"goat" "wolf"} location)) (contains? location "farmer"))))

(defn- subsets [s]
  (reduce (fn [acc x] (into acc (map #(conj % x) acc))) #{#{}} s))

(defn boardings
  "quint's `powerset(bank).filter(s => size(s) <= 2 and \"farmer\".in(s))`: the farmer and
  at most one item."
  [bank]
  (set (filter (fn [s] (and (<= (count s) 2) (contains? s "farmer"))) (subsets bank))))

(defn embark
  "embarkOrigin/embarkDestination: who boards leaves bank for the boat."
  [s bank who]
  (-> s (update :boat set/union who) (update bank set/difference who)))

(defn disembark
  "disembarkDestination/disembarkOrigin: everyone on the boat goes to bank."
  [s bank]
  (-> s (update bank set/union (:boat s)) (assoc :boat #{})))
