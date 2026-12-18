(ns writ.spec-demo.family-nan
  "Lawful code over values that may hold a NaN: a record with other keys, a Double!.")

(defn get-name [p] (:name p))
(defn set-name [p v] (assoc p :name v))

(defn pick [a b] a)

(defn keep-it [x] x)

(defn box [x] [x])
(defn unbox [v] (nth v 0 0.0))
