(ns writ.spec-demo.quint-strong-fairness
  "quint's examples/language-features/strongFairness.qnt (Apache-2.0, Copyright 2022
  Informal Systems): a kettle whose sensor may turn it off at a hundred degrees.")

(defn- init [_] [:ready {:kettle :room-temperature}])

(defn- at? [k s] (= k (:kettle s)))
(defn- to [k s] (assoc s :kettle k))

(defn room? [s] (at? :room-temperature s))
(defn heating? [s] (at? :heating s))
(defn hot? [s] (at? :hundred-degrees s))
(defn settling? [s] (or (at? :hundred-degrees s) (at? :cooling s)))

(defn turn-on [s] (to :heating s))
(defn turn-off [s] (to :cooling s))
(defn sensor [s] (to :hundred-degrees s))
(defn stabilize [s] (if (hot? s) (to :cooling s) (to :room-temperature s)))
