(ns writ.spec-demo.kernel-lemmas
  "Plain Clojure for kernel-checked lemmas that later laws cite (writ.lean.clj-model-lemmas-test).")

(defn grade
  "A score's grade, 0 to 7: eight branches, so a law over four grades has 8^4 cases to split."
  [x]
  (cond (< x 0) 0 (< x 10) 1 (< x 20) 2 (< x 30) 3 (< x 40) 4 (< x 50) 5 (< x 60) 6 :else 7))
