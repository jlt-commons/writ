(ns writ.spec-demo.int-counter-uint-bad-spec
  "An amount from -1 to 2^256-1 is added: the count may reach -1."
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

(on wait {:add {:with {k (nd/interval -1 (dec (reduce *' (repeat 256 2N))))} :by (fn [x {:keys [k]}] (c/add x k))}})

(invariant non-negative {wait (fn [s] (<= 0 (:n s)))})
