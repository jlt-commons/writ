(ns writ.spec-demo.family-nan
  "Lawful code over values that may hold a NaN: a record with other keys, a Double!.")

(defn get-name [p] (:name p))
(defn set-name [p v] (assoc p :name v))

(defn pick [a b] a)

(defn keep-it [x] x)

(defn box [x] [x])
(defn unbox [v] (if (seq v) (first v) 0.0))

;; broken: setting the name appends to it, and a NaN boxes as 0.0
(defn set-name-appending [p v] (assoc p :name (str (:name p) v)))
(defn box-scrubbed [x] [(if (== x x) x 0.0)])
