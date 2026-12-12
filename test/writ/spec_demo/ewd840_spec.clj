(ns writ.spec-demo.ewd840-spec
  "quint's examples/classic/distributed/ewd840/ewd840.qnt (Apache-2.0, Copyright 2022
  Informal Systems; Igor Konnov and Gabriela Moreira) model checked at ewd840_3.  quint
  proves TerminationDetection by the inductive invariant TypeOK and Inv
  (integration-tests/verification.md); writ finds both hold in every reachable state, from
  each of the 192 initial states quint's init draws.  Once every node is passive and the
  termination detected, no action of quint's is enabled (TLC would call it a deadlock); writ
  ends the run there by the event `:finish`, so the spec says it is meant."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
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

(defn termination-detected?
  "quint's terminationDetected."
  [{:keys [tpos tcolor color active]}]
  (and (= 0 tpos) (= :white tcolor) (= :white (color 0)) (not (active 0))))

(defn type-ok?
  "quint's TypeOK."
  [{:keys [active color tpos tcolor]}]
  (and (= ewd/n (count active)) (every? boolean? active)
       (= ewd/n (count color)) (every? #{:white :black} color)
       (contains? ewd/nodes tpos) (contains? #{:white :black} tcolor)))

(defn inv?
  "quint's Inv."
  [{:keys [active color tpos tcolor]}]
  (or (every? (fn [i] (or (not (< tpos i)) (not (active i)))) (range ewd/n))
      (some (fn [j] (and (<= j tpos) (= :black (color j)))) (range ewd/n))
      (= :black tcolor)))

;; quint's TerminationDetection
(invariant termination-detection
  {system (fn [s] (or (not (termination-detected? s)) (not-any? true? (:active s))))})

;; quint's IndInv
(invariant ind-inv {system (fn [s] (and (type-ok? s) (inv? s)))})

(model-check {})
