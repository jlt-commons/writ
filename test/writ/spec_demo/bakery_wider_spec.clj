(ns writ.spec-demo.bakery-wider-spec
  "quint's examples/classic/distributed/Bakery/bakery.qnt (Apache-2.0, Copyright 2022
  Informal Systems; Josef Widder) model checked, at two processes and numbers 0..3 (quint's
  `verification` instance has three and 0..10).  quint proves `correctness` by the inductive
  invariant IndInv (`quint verify --main verification --inductive-invariant IndInv`); writ
  finds it holds in every reachable state.  A number past the domain is a write that never
  ends, as ENFORCE_DOMAIN has it."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.bakery-wider :as bk]))

(spec writ.spec-demo.bakery-wider
  "Two processes take turns in a critical section by numbered tickets."
  {:in  {}
   :out {}})

(graph
  init   {:ready system}
  system {:step system})

(on system {:with {i bk/processes done #{true false} dirty bk/domain}}
  {:step {:when (fn [s {:keys [i done dirty]}] (bk/can-step? s i done dirty))
          :by   (fn [s {:keys [i done dirty]}] (bk/take-step s i done dirty))}})

;; quint's correctness: at most one process critical
(invariant correctness {system (fn [s] (<= (count (filter #(= :critical %) (vals (:op s)))) 1))})

(model-check {})
