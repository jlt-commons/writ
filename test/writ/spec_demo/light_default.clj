(ns writ.spec-demo.light-default
  "cycle-light has an arm for every light, and a default besides.")

(defn cycle-light [l]
  (case (first l)
    :Red [:Green (second l)]
    :Green [:Amber (second l)]
    :Amber [:Red (inc (second l))]
    l))
