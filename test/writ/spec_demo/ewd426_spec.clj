(ns writ.spec-demo.ewd426-spec
  "quint's examples/classic/distributed/ewd426 (Apache-2.0, Copyright 2022 Informal
  Systems; Mahtab Norouzi, Josef Widder), ewd426.qnt's K-state machines at ewd426 (N = 5,
  K = 7).  Its README checks convergence, closure and persistence with TLC; Dijkstra's
  theorem is that they hold: from any states the ring reaches one token under the weak
  fairness of `step`, and keeps one from then on."
  (:require [writ.spec :refer [spec graph on fair temporal]]
            [writ.spec-demo.ewd426 :as ewd]))

(spec writ.spec-demo.ewd426
  "A self-stabilizing token ring of six machines."
  {:in  {:system (Tuple (Or 0 1 2 3 4 5 6) (Or 0 1 2 3 4 5 6) (Or 0 1 2 3 4 5 6) (Or 0 1 2 3 4 5 6) (Or 0 1 2 3 4 5 6) (Or 0 1 2 3 4 5 6))}
   :out {}})

(graph
  init {:ready system}
  system {:step system})

;; quint's `step`: a node that holds a token moves
(on system {:with {node ewd/nodes}}
  {:step {:when (fn [s {:keys [node]}] (ewd/token-k? (:system s) node))
          :by   (fn [s {:keys [node]}] (assoc-in s [:system node] (ewd/transition-k (:system s) node)))}})

;; a state predicate holds at `system`, the states quint's init and step reach, not at
;; writ's first position, the input before the first step; quint's init is a state, writ's `init` a step, fair so that it runs
(fair :weak init)

(defn one-token? [s] (= 1 (ewd/tokens ewd/token-k? (:system s))))

;; step.weakFair(Set(system)) implies eventually(count_tokens(system) == 1)
(temporal convergence (eventually (system (fn [s] (one-token? s)))) :fair [[:weak :step]])

;; always(count_tokens(system) == 1 implies always(count_tokens(system) == 1))
(temporal closure (always (=> (system (fn [s] (one-token? s))) (always (system (fn [s] (one-token? s)))))))

;; step.weakFair(Set(system)) implies eventually(always(count_tokens(system) == 1))
(temporal persistence (eventually (always (system (fn [s] (one-token? s))))) :fair [[:weak :step]])
