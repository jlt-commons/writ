(ns writ.spec-demo.loop-recur-macro
  (:require [writ.spec-demo.loop-recur-macro-lib :refer [again]]))

(defn spin [n]
  (loop [i 0]
    (if (< i n)
      (recur (inc i))
      (again i))))
