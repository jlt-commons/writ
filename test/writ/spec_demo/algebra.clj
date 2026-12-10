(ns writ.spec-demo.algebra
  "Operations with a known algebra: an order, an equivalence, a monoid, an
  idempotent normaliser, a lens and an encoder with its decoder.")

(defn by-desc [a b] (compare b a))

(defn same-parity? [a b] (= (even? a) (even? b)))

(defn add-counts [m n] (merge-with + m n))

(defn normalize [xs] (vec (sort (distinct xs))))

(defn get-name [p] (:name p))

(defn set-name [p s] (assoc p :name s))

(defn rle-encode [xs]
  (mapv (fn [g] [(count g) (first g)]) (partition-by identity xs)))

(defn rle-decode [runs]
  (vec (mapcat (fn [[n x]] (repeat n x)) runs)))
