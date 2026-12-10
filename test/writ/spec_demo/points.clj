(ns writ.spec-demo.points
  "A record of fields, built with its constructor and changed with assoc.")

(defrecord Point [x y])

(defn shift [p dx] (assoc p :x (+ (:x p) dx)))

(defn mirror [p] (->Point (:y p) (:x p)))
