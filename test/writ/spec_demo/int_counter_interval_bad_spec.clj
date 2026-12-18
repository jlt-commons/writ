(ns writ.spec-demo.int-counter-interval-bad-spec
  "An amount is drawn from -n-1 to 10: the count may reach -1, so the invariant that it
  does not is not inductive, and no proof or test may say it is."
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

(on wait {:add {:with {k (fn [s] (nd/interval (- -1 (:n s)) 10))} :by (fn [x {:keys [k]}] (c/add x k))}})

(invariant non-negative {wait (fn [s] (<= 0 (:n s)))})
