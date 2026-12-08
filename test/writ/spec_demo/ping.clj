(ns writ.spec-demo.ping
  "Fns that call each other: parity counting down by turns, and a tree
  whose size is its forest's, and a forest's its trees'.")

(declare odd-n?)

(defn even-n? [n] (if (pos? n) (odd-n? (dec n)) true))

(defn odd-n? [n] (if (pos? n) (even-n? (dec n)) false))

(declare forest-size)

(defn tree-size [t]
  (case (first t)
    :node (let [[_ kids] t] (inc (forest-size kids)))))

(defn forest-size [ts]
  (if (seq ts) (+ (tree-size (first ts)) (forest-size (rest ts))) 0))
