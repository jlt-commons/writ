(ns writ.spec-demo.int-counter-spec
  "An amount may be added, from any Int, when the count stays non-negative."
  (:require [writ.spec :refer [spec graph on invariant ann]]
            [writ.spec-demo.int-counter :as c]))

(spec writ.spec-demo.int-counter
  "A count moved from outside."
  {:in {} :out {}})

(graph
  start {:ok wait}
  wait  {:add wait})

(ann wait [{:n Int} -> Any])

(on wait {:add {:with {k Int} :when (fn [x {:keys [k]}] (c/can-add? x k))
                :by (fn [x {:keys [k]}] (c/add x k))}})

(invariant non-negative {wait (fn [s] (<= 0 (:n s)))})
