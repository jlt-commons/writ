(ns writ.spec-demo.arities-bad
  "clamp's short arity answers a string, against its own signature.")

(defn clamp
  ([x] (str x))
  ([x lo hi] (max lo (min hi x))))

(defn total
  ([xs] (total xs 0))
  ([xs acc] (if (seq xs) (total (rest xs) (+ acc (first xs))) acc)))
