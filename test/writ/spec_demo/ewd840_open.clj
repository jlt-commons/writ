(ns writ.spec-demo.ewd840-open
  "writ.spec-demo.ewd840-proof-spec as it was before its states were declared Closed: its
  states are an open record, which its proof compares whole, so the kernel route grinds each
  law to its budget (and, before the budget was polled throughout, past it until the heap ran
  out). Kept for writ.lean.clj-model-laws-test's check that every law stops at its budget;
  not named *_spec.clj, so the demo bench leaves it out."
  (:require [writ.spec :refer [spec graph on temporal]]
            [writ.spec-demo.ewd840 :as ewd]))

(spec writ.spec-demo.ewd840
  "Detect that every node of a ring of three went passive."
  {:in  {:active (Tuple Bool Bool Bool)
         :color  (Tuple (Or :white :black) (Or :white :black) (Or :white :black))
         :tpos   (Or 0 1 2)
         :tcolor (Or :white :black)}
   :out {:done Any}})

(graph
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

(defn all-passive? [s] (not-any? true? (:active s)))

(defn rank
  "quint's rank: tpos + N * (if (allWhite) 0 else if (whiteAbove) 1 else 2)."
  [{:keys [tpos tcolor color]}]
  (let [all-white (and (= :white tcolor) (every? #(= :white (color %)) ewd/nodes))
        white-above (every? #(or (<= % tpos) (= :white (color %))) ewd/nodes)]
    (+ tpos (* ewd/n (cond all-white 0 white-above 1 :else 2)))))

(defn termination-detected?
  "quint's terminationDetected."
  [{:keys [tpos tcolor color active]}]
  (and (= 0 tpos) (= :white tcolor) (= :white (color 0)) (not (active 0))))

;; System.weakFair(vars) implies (Nodes.forall(i => not(active.get(i))) leadsTo terminationDetected)
(temporal liveness
  (leads-to (system (fn [s] (all-passive? s))) (fn [s] (termination-detected? s)))
  :fair [[:weak (or :initiate-probe :pass-token)]]
  :rank (fn [s] (rank s)))
