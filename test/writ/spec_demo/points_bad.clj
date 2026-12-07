(ns writ.spec-demo.points-bad
  "shift builds a plain map with the point's fields: equal to no Point.")

(defrecord Point [x y])

(defn shift [p dx] {:x (+ (:x p) dx) :y (:y p)})

(defn mirror [p] (->Point (:y p) (:x p)))
