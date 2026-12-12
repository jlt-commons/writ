(ns writ.spec-demo.ewd426-4-spec
  "quint's examples/classic/distributed/ewd426 (Apache-2.0, Copyright 2022 Informal
  Systems; Mahtab Norouzi, Josef Widder), ewd426_4.qnt's four-state machines at
  ewd426_4 (N = 5), the bottom machine up and the top one down.  Convergence, closure and
  persistence, as for the K-state ring."
  (:require [writ.spec :refer [spec graph on fair temporal]]
            [writ.spec-demo.ewd426 :as ewd]))

(spec writ.spec-demo.ewd426
  "A self-stabilizing token ring of six machines."
  {:in  {:system (Tuple {:x Bool :up Bool} {:x Bool :up Bool} {:x Bool :up Bool} {:x Bool :up Bool} {:x Bool :up Bool} {:x Bool :up Bool})}
   :out {}})

(graph
  init-4 {:ready system}
  system {:step system})

;; quint's `step`: a node that holds a token moves
(on system {:with {node ewd/nodes}}
  {:step {:when (fn [s {:keys [node]}] (ewd/token-4? (:system s) node))
          :by   (fn [s {:keys [node]}] (assoc-in s [:system node] (ewd/transition-4 (:system s) node)))}})

;; a state predicate holds at `system`, the states quint's init and step reach, not at
;; writ's first position, the input before the first step; quint's init is a state, writ's `init-4` a step, fair so that it runs
(fair :weak init-4)

(defn one-token? [s] (= 1 (ewd/tokens ewd/token-4? (:system s))))

;; step.weakFair(Set(system)) implies eventually(count_tokens(system) == 1)
(temporal convergence (eventually (system (fn [s] (one-token? s)))) :fair [[:weak :step]])

;; always(count_tokens(system) == 1 implies always(count_tokens(system) == 1))
(temporal closure (always (=> (system (fn [s] (one-token? s))) (always (system (fn [s] (one-token? s)))))))

;; step.weakFair(Set(system)) implies eventually(always(count_tokens(system) == 1))
(temporal persistence (eventually (always (system (fn [s] (one-token? s))))) :fair [[:weak :step]])
