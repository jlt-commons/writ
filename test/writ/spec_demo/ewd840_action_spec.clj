(ns writ.spec-demo.ewd840-action-spec
  "quint's examples/classic/distributed/ewd840/ewd840.qnt (Apache-2.0, Copyright 2022
  Informal Systems; Igor Konnov and Gabriela Moreira), its formulas about steps at
  ewd840_3, which quint's Veil backend refuses (integration-tests/veil.md).
  NeverChangeColor, [](color' = color)_vars, is among the .qnt's non-properties, there
  to see a counterexample: a probe paints node 0 white.  AllNodesTerminateIfNoMessages,
  <>[][\\A i: ~SendMsg(i)]_vars => <>(\\A i: ~active(i)), does not hold, nor under the
  weak fairness of System alone (a node may compute forever without sending); under
  step's it does (the .qnt's comments)."
  (:require [writ.spec :refer [spec graph on temporal]]
            [writ.spec-demo.ewd840 :as ewd]))

(spec writ.spec-demo.ewd840
  "Detect that every node of a ring of three went passive."
  {:in  {:active (Tuple Bool Bool Bool)
         :color  (Tuple (Or :white :black) (Or :white :black) (Or :white :black))
         :tpos   (Or 0 1 2)}
   :out {:done Any}})

(graph
  init   {:ready system}
  system {:initiate-probe system, :pass-token system, :send-msg system, :deactivate system,
          :finish :done})

(on system
  {:initiate-probe {:when (fn [s] (ewd/can-initiate-probe? s)) :by (fn [s] (ewd/initiate-probe s))}
   :finish         {:when (fn [s] (ewd/terminated? s))          :by (fn [s] s)}})

(on system {:with {i ewd/nodes}}
  {:pass-token {:when (fn [s {:keys [i]}] (ewd/can-pass-token? s i)) :by (fn [s {:keys [i]}] (ewd/pass-token s i))}
   :deactivate {:when (fn [s {:keys [i]}] (ewd/can-deactivate? s i)) :by (fn [s {:keys [i]}] (ewd/deactivate s i))}})

(on system {:with {i ewd/nodes j ewd/nodes}}
  {:send-msg {:when (fn [s {:keys [i j]}] (ewd/can-send-msg? s i j)) :by (fn [s {:keys [i j]}] (ewd/send-msg s i j))}})

(defn sends?
  "quint's SendMsg(i), for some i, as a relation of a step's two states."
  [s t]
  (boolean (some (fn [i] (some (fn [j] (and (ewd/can-send-msg? s i j) (= t (ewd/send-msg s i j)))) ewd/nodes)) ewd/nodes)))

(defn all-passive? [s] (not-any? true? (:active s)))

;; always((color' = color).orKeep(vars))
(temporal never-change-color
  (always-action (fn [s t] (= (:color t) (:color s))) :keep [:active :color :tpos :tcolor]))

;; eventually(always(Nodes.forall(i => not(SendMsg(i))).orKeep(vars)))
;;   implies eventually(Nodes.forall(i => not(active.get(i))))
(temporal all-nodes-terminate-if-no-messages
  (=> (eventually (always-action (fn [s t] (not (sends? s t))) :keep [:active :color :tpos :tcolor]))
      (eventually (fn [s] (all-passive? s))))
  :fair [[:weak init]])

;; System.weakFair(vars) implies AllNodesTerminateIfNoMessages
(temporal all-nodes-terminate-if-no-messages-fair-system
  (=> (eventually (always-action (fn [s t] (not (sends? s t))) :keep [:active :color :tpos :tcolor]))
      (eventually (fn [s] (all-passive? s))))
  :fair [[:weak init] [:weak (or :initiate-probe :pass-token)]])

;; step.weakFair(vars) implies AllNodesTerminateIfNoMessages
(temporal all-nodes-terminate-if-no-messages-fair-step
  (=> (eventually (always-action (fn [s t] (not (sends? s t))) :keep [:active :color :tpos :tcolor]))
      (eventually (fn [s] (all-passive? s))))
  :fair [[:weak init] [:weak (or :initiate-probe :pass-token :send-msg :deactivate)]])
