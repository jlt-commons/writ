(ns writ.spec-demo.quint-kettle
  "quint's testFixture/veil/kettle.qnt (Apache-2.0, Copyright 2022 Informal Systems) as
  plain fns of the state {:kettle k :reading {:state k :label s :pair [n b]}}: `init` and
  each action a guard and an effect.")

(defn- init
  "quint's `init`: the kettle at room temperature, its reading cold."
  [_]
  [:ready {:kettle :room-temperature
           :reading {:state :room-temperature :label "cold" :pair [0 false]}}])

(defn can-turn-on? [s] (= :room-temperature (:kettle s)))
(defn turn-on [s] (-> s (assoc :kettle :heating) (assoc-in [:reading :label] "warm")))

(defn can-turn-off? [s] (= :heating (:kettle s)))
(defn turn-off [s] (assoc s :kettle :cooling))

(defn hot? [s] (= :hundred-degrees (:kettle s)))
