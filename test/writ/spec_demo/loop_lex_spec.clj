(ns writ.spec-demo.loop-lex-spec
  (:require [writ.spec :refer [spec ann graph loop-spec]]))

(spec writ.spec-demo.loop-lex {:test false})

(ann count-to [Nat -> Nat]
  {:ensures (fn [n r] (= r 0))})

(loop-spec count-to [i sum]
  {:invariant (fn [i sum]
                (and (<= 0 i n) (<= 0 sum n) (= i 0)))
   :decreases [(- n i) (- n sum)]})

(graph counting
  {:states {:value Nat}
   :edges {:value {[count-to] #{:value}}}})
