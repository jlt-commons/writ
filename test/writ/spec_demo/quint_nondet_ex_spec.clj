(ns writ.spec-demo.quint-nondet-ex-spec
  "quint's examples/language-features/nondetEx.qnt: mirrorInv (y == -x) holds over its
  unbounded states, proved by induction; the observation deltaChanges is reached; and
  mirrorTest (init, two steps, then mirrorInv) passes, run by writ.run."
  (:require [writ.spec :refer [spec graph on invariant ann]]
            [writ.spec-demo.quint-nondet-ex :as nd]))

(spec writ.spec-demo.quint-nondet-ex
  "Two counters that mirror each other."
  {:in {:v (Or 1 2 3)} :out {}})

(graph
  init   {:ready system}
  system {:step system})

(ann system [{:x Int :y Int :delta Int :old-delta Int} -> Any])

(on system
  {:step {:with {v #{1 2 3}}
          :by   (fn [s {:keys [v]}] (nd/step s v))}})

(invariant mirror-inv {system (fn [s] (= (:y s) (- (:x s))))})
