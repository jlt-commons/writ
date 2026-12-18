(ns writ.spec-demo.int-counter-nat-spec
  "Any amount from Nat may be added."
  (:require [writ.spec :refer [spec graph on invariant ann]]
            [writ.spec-demo.int-counter :as c]))

(spec writ.spec-demo.int-counter
  "A count moved from outside."
  {:in {} :out {}})

(graph
  start {:ok wait}
  wait  {:add wait})

(ann wait [{:n Int} -> Any])

(on wait {:add {:with {k Nat} :by (fn [x {:keys [k]}] (c/add x k))}})

(invariant non-negative {wait (fn [s] (<= 0 (:n s)))})
