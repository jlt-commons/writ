(ns writ.spec-demo.algebra-broken
  "The same operations, each with a mistake that breaks its algebra.")

(defn by-desc [a b] (if (< a b) 1 -1))

(defn same-parity? [a b] (< (abs (- a b)) 2))

(defn add-counts [m n] (merge-with - m n))

(defn normalize [xs] (mapv inc xs))

(defn get-name [p] (:name p))

(defn set-name [p s] (assoc p :name s :age (inc (:age p))))

(defn rle-encode [xs]
  (mapv (fn [g] [(dec (count g)) (first g)]) (partition-by identity xs)))

(defn rle-decode [runs]
  (vec (mapcat (fn [[n x]] (repeat n x)) runs)))
