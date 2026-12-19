(ns writ.spec-demo.huge-draw-bad-spec
  "Events no run can take, their parameters drawn from huge sets: one wants a value past
  the set's top, one a value below its bottom.  Their laws must fail."
  (:require [writ.spec :refer [spec graph on]]
            [writ.spec-demo.huge-draw :as h]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.huge-draw
  "Bids and balances."
  {:in {} :out {}})

(graph
  init  {:ready state}
  state {:bid state, :over state, :under state})

(on state
  {:bid   {:with {v (nd/interval 0 h/max-uint)}
           :when (fn [s {:keys [v]}] (h/can-bid? s v))
           :by   (fn [s {:keys [v]}] (h/bid s v))}
   :over  {:with {v (nd/interval 0 h/max-uint)}
           :when (fn [_ {:keys [v]}] (> v h/max-uint))
           :by   (fn [s _] s)}
   :under {:with {v (nd/interval 0 h/max-uint)}
           :when (fn [_ {:keys [v]}] (= v -1))
           :by   (fn [s _] s)}})
