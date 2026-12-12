(ns writ.spec-demo.ewd426-3-spec
  "quint's examples/classic/distributed/ewd426 (Apache-2.0, Copyright 2022 Informal
  Systems; Mahtab Norouzi, Josef Widder), ewd426_3.qnt's three-state machines at
  ewd426_3 (N = 5), with the .qnt's deterministic choice for a middle machine that may
  follow either neighbour.  Convergence, closure and persistence, as for the K-state ring."
  (:require [writ.spec :refer [spec graph on fair temporal]]
            [writ.spec-demo.ewd426 :as ewd]))

(spec writ.spec-demo.ewd426
  "A self-stabilizing token ring of six machines."
  {:in  {:system (Tuple (Or 0 1 2) (Or 0 1 2) (Or 0 1 2) (Or 0 1 2) (Or 0 1 2) (Or 0 1 2))}
   :out {}})

(graph
  init {:ready system}
  system {:step system})

;; quint's `step`: a node that holds a token moves
(on system {:with {node ewd/nodes}}
  {:step {:when (fn [s {:keys [node]}] (ewd/token-3? (:system s) node))
          :by   (fn [s {:keys [node]}] (assoc-in s [:system node] (ewd/transition-3 (:system s) node)))}})

;; a state predicate holds at `system`, the states quint's init and step reach, not at
;; writ's first position, the input before the first step; quint's init is a state, writ's `init` a step, fair so that it runs
(fair :weak init)

(defn one-token? [s] (= 1 (ewd/tokens ewd/token-3? (:system s))))

;; step.weakFair(Set(system)) implies eventually(count_tokens(system) == 1)
(temporal convergence (eventually (system (fn [s] (one-token? s)))) :fair [[:weak :step]])

;; always(count_tokens(system) == 1 implies always(count_tokens(system) == 1))
(temporal closure (always (=> (system (fn [s] (one-token? s))) (always (system (fn [s] (one-token? s)))))))

;; step.weakFair(Set(system)) implies eventually(always(count_tokens(system) == 1))
(temporal persistence (eventually (always (system (fn [s] (one-token? s))))) :fair [[:weak :step]])
