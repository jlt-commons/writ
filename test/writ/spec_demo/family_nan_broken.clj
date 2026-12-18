(ns writ.spec-demo.family-nan-broken
  "Code that breaks its family's laws, NaN or no NaN: setting the name appends to it, and a
  NaN boxes as 0.0.")

(defn get-name [p] (:name p))
(defn set-name-appending [p v] (assoc p :name (str (:name p) v)))

(defn box-scrubbed [x] [(if (== x x) x 0.0)])
(defn unbox [v] (nth v 0 0.0))
