(ns writ.spec-demo.kernel-trees
  "A recursive fn over a recursive data value, for the kernel route for laws
  (writ.lean.clj-model-laws-test). No spec: writ's termination check would want a guard.")

(defn depth [t]
  (if (= :leaf (first t))
    0
    (inc (max (depth (nth t 1)) (depth (nth t 3))))))
