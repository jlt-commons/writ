(ns writ.spec-demo.kernel-rec-lit
  "Recursive fns the kernel route's laws call with a literal argument
   (writ.lean.clj-model-laws-test).")

(defn tot [xs acc] (if (seq xs) (tot (next xs) (+ acc (first xs))) acc))

(defn add-to [acc xs] (if (seq xs) (add-to (+ acc (first xs)) (next xs)) acc))

(defn down [n] (if (pos? n) (down (dec n)) n))

(defn cnt-to [xs n] (if (seq xs) (cnt-to (next xs) (inc n)) n))

(defn keep-first [x n] (if (pos? n) (keep-first x (dec n)) x))
