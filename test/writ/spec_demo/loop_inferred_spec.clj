(ns writ.spec-demo.loop-inferred-spec
  (:require [writ.spec :refer [spec ann graph loop-spec]]))

(spec writ.spec-demo.loop-count {:test false})

(ann count-to [Nat -> Nat]
  {:ensures (fn [n r] (= r n))})

;; no :decreases: (- n i) is read off the guard (< i n) and certified
(loop-spec count-to [i sum]
  {:invariant (fn [i sum] (and (<= 0 i n) (= sum i)))})

(graph counting
  {:states {:value Nat}
   :edges {:value {[count-to] #{:value}}}})
