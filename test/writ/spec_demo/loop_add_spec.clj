(ns writ.spec-demo.loop-add-spec
  (:require [writ.spec :refer [spec ann graph loop-spec]]))

(spec writ.spec-demo.loop-add {:test false})

(ann add-to [Nat Nat -> Nat]
  {:ensures (fn [n m r] (= r (+ n m)))})

(loop-spec add-to [i sum]
  {:invariant (fn [i sum]
                (and (<= 0 i n) (= sum (+ m i))))
   :decreases [(- n i)]})

(graph counting
  {:states {:value Nat}
   :edges {:value {[add-to Nat] #{:value}}}})
