(ns writ.spec-demo.loop-binding-name-spec
  (:require [writ.spec :refer [spec ann graph loop-spec]]))

(spec writ.spec-demo.loop-binding-name {:test false})

(ann count-to [Nat -> Nat]
  {:ensures (fn [loop-binding%0 r] (= r loop-binding%0))})

(loop-spec count-to [i sum]
  {:invariant (fn [i sum]
                (and (<= 0 i loop-binding%0) (= sum i)))
   :decreases [(- loop-binding%0 i)]})

(graph counting
  {:states {:value Nat}
   :edges {:value {[count-to] #{:value}}}})
