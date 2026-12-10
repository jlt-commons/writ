(ns writ.spec-demo.totality
  "A pair of neighbours, read from a vector: one reads one past the end.")

(defn pair-at [v i]
  (cond
    (< (inc i) (count v)) [(nth v i) (nth v (inc i))]
    ;; a long vector's last element is paired with the one past the end
    (and (< 64 (count v)) (< i (count v))) [(nth v i) (nth v (inc i))]
    :else []))

(defn safe-pair-at [v i]
  (if (< (inc i) (count v))
    [(nth v i) (nth v (inc i))]
    []))

(defn ratio [a b]
  (quot a b))

(defn sum-to [n]
  (if (pos? n) (+ n (sum-to (dec n))) 0))

(defn countdown [n k]
  ;; its :requires keeps k at least n, but the recursive call takes two
  ;; from k and one from n
  (if (pos? n)
    (countdown (dec n) (- k 2))
    (nth [1 2 3] (min k 2))))

(defn sum-pairs [n]
  (+ (sum-to n) (sum-to (inc n))))
