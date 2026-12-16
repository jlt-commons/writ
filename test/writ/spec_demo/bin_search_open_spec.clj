(ns writ.spec-demo.bin-search-open-spec
  "quint's examples/classic/sequential/BinSearch/BinSearch.qnt (Apache-2.0, Copyright 2022
  Informal Systems), after Apalache's BinSearch10.tla, at BinSearch10: the input
  [1 2 3 4 5 6 8 9 10 33], the key 7, 16-bit integers.  Progress says each step that does
  not terminate the search narrows the interval [low, high]; quint states it as
  `not(next(isTerminated)) implies (next(low) > low or next(high) < high)` with a TODO,
  as it cannot say `always` of a formula about steps, so it holds there of the first step
  alone.  Here it is the action property TLA+'s
  [][~isTerminated' => low' > low \\/ high' < high]_vars, which holds: the model check's
  reachable set is its certificate.  StutterOnTermination keeps every variable; writ's
  run ends there by :halt.

  The first step's input here is an open record, as writ reads a record type: an input
  with keys it does not name, {:low 0 .. :x 1}, is one of its values, passes :begin as it
  is and is no state the search reached, so the certificate's first law is false and
  Progress is not proved by it (writ.spec-demo.bin-search-spec closes the input, as quint's
  is)."
  (:require [writ.spec :refer [spec graph on ann temporal model-check]]
            [writ.spec-demo.bin-search :as b]))

(spec writ.spec-demo.bin-search
  "Search a sorted sequence for a key, halving the interval."
  {:in {:low (Or 0) :high (Or 9) :terminated (Or false) :ret (Or 0) :steps (Or 0)} :out {:done Any}})

(graph
  init   {:begin system}
  system {:loop-iteration system, :loop-exit system, :halt :done})

(ann system [{:low Int :high Int :terminated Bool :ret Int :steps Int} -> Any])

(on init {:begin {}})

(on system
  {:loop-iteration {:when (fn [s] (b/iterating? s)) :by (fn [s] (b/loop-iteration s))}
   :loop-exit      {:when (fn [s] (b/exiting? s))   :by (fn [s] (b/loop-exit s))}
   :halt           {:when (fn [s] (:terminated s))}})

;; [][~isTerminated' => low' > low \/ high' < high]_vars
(temporal progress
  (always-action (fn [s t] (or (:terminated t) (> (:low t) (:low s)) (< (:high t) (:high s))))
                 :keep [:low :high :terminated :ret :steps]))

(model-check {})
