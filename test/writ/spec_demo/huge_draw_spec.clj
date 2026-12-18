(ns writ.spec-demo.huge-draw-spec
  "Events whose parameters are drawn from huge sets, each taken by some run: a witness
  needs a small value, or one of the state's."
  (:require [writ.spec :refer [spec graph on]]
            [writ.spec-demo.huge-draw :as h]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.huge-draw
  "Bids and balances."
  {:in {} :out {}})

(graph
  init  {:ready state}
  state {:bid state, :rebalance state})

(on state
  {:bid       {:with {v (nd/interval 0 h/max-uint)}
               :when (fn [s {:keys [v]}] (h/can-bid? s v))
               :by   (fn [s {:keys [v]}] (h/bid s v))}
   :rebalance {:with {m (nd/maps-of h/addrs (nd/interval 0 1024))}
               :when (fn [s {:keys [m]}] (h/can-rebalance? s m))
               :by   (fn [s {:keys [m]}] (h/rebalance s m))}})
