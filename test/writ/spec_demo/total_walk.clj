(ns writ.spec-demo.total-walk
  "A sum over a list: total, but symbolic evaluation cannot walk a list of
  unknown length to show it.")

(defn total-of [xs]
  (if (seq xs) (+ (first xs) (total-of (rest xs))) 0))

(defn twice [n]
  (* 2 n))
