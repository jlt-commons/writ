(ns writ.spec-demo.ewd840-n-proof-spec
  "quint's lean/Tests/TemporalProofs.lean (Apache-2.0, Copyright 2022 Informal Systems):
  ewd840's `liveness` proved by a ranking for every ring size N, as Quint proves it with
  `leads_to_by_rank` and `wf1_inv`.  writ.spec-demo.ewd840-proof-spec is the same proof at
  N=3; here N is the length of the state's vectors (writ.spec-demo.ewd840-n), so Typed's
  states are rings of every size, and an event's node is drawn from the ring the state has.
  Typed is quint's invariant of that name (the token at a node, every colour white or
  black) with N ≥ 1 and the two vectors of one length, which quint's types give, and
  N < 2^31: no Jolt vector is longer (nth and assoc take an int index), and the model claims
  a range of at most 2147483647 elements, so the obligations hold for every N below 2^31."
  (:require [writ.spec :refer [spec graph on temporal refine ann]]
            [writ.spec-demo.ewd840-n :as ewd]))

(spec writ.spec-demo.ewd840-n
  "Detect that every node of a ring went passive."
  {:out {:done Any}})

(refine Typed [s (Closed {:active (Vec Bool)
                          :color  (Vec (Or :white :black))
                          :tpos   Nat
                          :tcolor (Or :white :black)})]
  (and (pos? (count (:active s)))
       (<= (count (:active s)) 2147483647)
       (= (count (:active s)) (count (:color s)))
       (< (:tpos s) (count (:active s)))))
(ann system [Typed -> Any])

(graph
  system {:initiate-probe system, :pass-token system, :send-msg system, :deactivate system,
          :finish :done})

(on system
  {:initiate-probe {:when (fn [s] (ewd/can-initiate-probe? s)) :by (fn [s] (ewd/initiate-probe s))}
   :finish         {:when (fn [s] (ewd/terminated? s))          :by (fn [s] s)}})

(on system {:with {i (fn [s _] (range (count (:active s))))}}
  {:pass-token {:when (fn [s {:keys [i]}] (ewd/can-pass-token? s i)) :by (fn [s {:keys [i]}] (ewd/pass-token s i))}
   :deactivate {:when (fn [s {:keys [i]}] (ewd/can-deactivate? s i)) :by (fn [s {:keys [i]}] (ewd/deactivate s i))}})

(on system {:with {i (fn [s _] (range (count (:active s)))) j (fn [s _] (range (count (:active s))))}}
  {:send-msg {:when (fn [s {:keys [i j]}] (ewd/can-send-msg? s i j)) :by (fn [s {:keys [i j]}] (ewd/send-msg s i j))}})

(defn all-passive? [s] (not-any? true? (:active s)))

(defn rank
  "quint's rank: tpos + N * (if (allWhite) 0 else if (whiteAbove) 1 else 2)."
  [{:keys [tpos tcolor color active]}]
  (let [n (count active)
        all-white (and (= :white tcolor) (every? #(= :white (color %)) (range n)))
        white-above (every? #(or (<= % tpos) (= :white (color %))) (range n))]
    (+ tpos (* n (cond all-white 0 white-above 1 :else 2)))))

(defn termination-detected?
  "quint's terminationDetected."
  [{:keys [tpos tcolor color active]}]
  (and (= 0 tpos) (= :white tcolor) (= :white (color 0)) (not (active 0))))

;; System.weakFair(vars) implies (Nodes.forall(i => not(active.get(i))) leadsTo terminationDetected)
(temporal liveness
  (leads-to (system (fn [s] (all-passive? s))) (fn [s] (termination-detected? s)))
  :fair [[:weak (or :initiate-probe :pass-token)]]
  :rank (fn [s] (rank s)))
