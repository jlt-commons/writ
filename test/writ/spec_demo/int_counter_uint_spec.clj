(ns writ.spec-demo.int-counter-uint-spec
  "An amount from 0 to 2^256-1 is added: too many to write out, the obligation ranges overn  every integer between."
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

(on wait {:add {:with {k (nd/interval 0 (dec (reduce *' (repeat 256 2N))))} :by (fn [x {:keys [k]}] (c/add x k))}})

(invariant non-negative {wait (fn [s] (<= 0 (:n s)))})
