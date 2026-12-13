(ns writ.spec-demo.kernel-split
  "Plain Clojure over Bool and Int arguments, the kernel route's split is tested on
  (writ.lean.clj-model-split-test).")

(defn bump
  "n stepped up when on, else kept: a law over it mixes a Bool and an Int."
  [on n] (if on (inc n) n))

(defn tally
  "How many of the visits of the stages that are on are positive (quint's lock's `entered`)."
  [a b va vb] (count (filter pos? [(if a va 0) (if b vb 0)])))
