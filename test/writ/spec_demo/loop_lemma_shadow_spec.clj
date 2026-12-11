(ns writ.spec-demo.loop-lemma-shadow-spec
  "The fn's :requires bounds the parameter n, not the loop's n that
  shadows it, so it cannot bound the loop."
  (:require [writ.spec :refer [spec ann loop-spec]]))

(spec writ.spec-demo.loop-lemma-shadow {:test false})

(ann climb [Nat -> Nat]
  {:requires (fn [n] (< n 10))})

(loop-spec climb [m]
  {:decreases [(- 10 m)]})
