(ns writ.spec-demo.termination-quoted)

(defn spin [xs k]
  (if (= k 'xs)
    (spin xs k)
    0))
