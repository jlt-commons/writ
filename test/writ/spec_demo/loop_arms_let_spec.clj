(ns writ.spec-demo.loop-arms-let-spec
  (:require [writ.spec :refer [spec ann loop-spec]]))

(spec writ.spec-demo.loop-arms-let {:test false})

(ann drain [Nat -> Nat]
  {:ensures (fn [n r] (= r n))})

(loop-spec drain [i k]
  {:invariant (fn [i k] (= (+ i k) n))})
