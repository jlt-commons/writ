(ns writ.spec-demo.int-counter-wide-spec
  "An amount from 0 to 100 is added."
  (:require [writ.spec :refer [spec graph on invariant ann]]
            [writ.spec-demo.int-counter :as c]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.int-counter
  "A count moved from outside."
  {:in {} :out {}})

(graph
  start {:ok wait}
  wait  {:add wait})

(ann wait [{:n Int} -> Any])

(on wait {:add {:with {k (nd/interval 0 100)} :by (fn [x {:keys [k]}] (c/add x k))}})

(invariant non-negative {wait (fn [s] (<= 0 (:n s)))})
