(ns writ.spec-demo.arities
  "Fns with more than one arity: a default argument, and an accumulator
  the short arity starts at zero.")

(defn clamp
  ([x] (clamp x 0 10))
  ([x lo hi] (max lo (min hi x))))

(defn total
  ([xs] (total xs 0))
  ([xs acc] (if (seq xs) (total (rest xs) (+ acc (first xs))) acc)))
