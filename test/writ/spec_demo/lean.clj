(ns writ.spec-demo.lean
  "Swapping a pair and summing a list: a spec that leaves out what writ
  can work out.")

(defn swap-pair [p] [(second p) (first p)])

(defn total [xs] (reduce + 0 xs))

(defn scale [k xs] (map #(* k %) xs))
