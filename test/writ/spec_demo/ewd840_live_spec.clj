(ns writ.spec-demo.ewd840-live-spec
  "quint's examples/classic/distributed/ewd840/ewd840.qnt (Apache-2.0, Copyright 2022
  Informal Systems; Igor Konnov and Gabriela Moreira), its temporal properties at
  ewd840_3 under `System.weakFair(vars)`, System the probe and the passing of the token.
  `liveness`, once every node is passive termination is detected, holds (quint proves it
  for every N, lean/Tests/TemporalProofs.lean); `falseLiveness`, whose premise is that each
  node is passive infinitely often, does not (the .qnt says so): a node may wake another
  behind the token forever.  NeverChangeColor and AllNodesTerminateIfNoMessages* are
  formulas about steps (`orKeep`), which quint's Veil backend refuses; writ states them as
  action properties, writ.spec-demo.ewd840-action-spec."
  (:require [writ.spec :refer [spec graph on temporal]]
            [writ.spec-demo.ewd840 :as ewd]
            [writ.spec-demo.ewd840-spec :as e3]))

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

(defn passive? [s i] (not (get-in s [:active i])))

(defn all-passive? [s] (and (vector? (:active s)) (every? #(passive? s %) (range ewd/n))))

;; System.weakFair(vars) implies (Nodes.forall(i => not(active.get(i))) leadsTo terminationDetected)
(temporal liveness
  (leads-to (fn [s] (all-passive? s)) (fn [s] (e3/termination-detected? s)))
  :fair [[:weak init] [:weak (or :initiate-probe :pass-token)]])

;; System.weakFair(vars) implies Nodes.forall(i => always(eventually(not(active.get(i)))))
;;   leadsTo terminationDetected
(temporal false-liveness
  (leads-to (and (infinitely-often (fn [s] (passive? s 0)))
                 (infinitely-often (fn [s] (passive? s 1)))
                 (infinitely-often (fn [s] (passive? s 2))))
            (fn [s] (e3/termination-detected? s)))
  :fair [[:weak init] [:weak (or :initiate-probe :pass-token)]])
