(ns writ.spec-demo.ewd840-proof-spec
  "quint's lean/Tests/TemporalProofs.lean (Apache-2.0, Copyright 2022 Informal Systems):
  ewd840's `liveness` proved by a ranking, as Quint proves it with `leads_to_by_rank` and
  `wf1_inv`.  The proof reads the .qnt's last definitions: once every node is passive,
  each step of System (a probe, or a pass of the token) lowers `rank`, tpos + N * (0 when
  every node and the token are white, 1 when every node above the token is, else 2),
  until node 0 detects termination, and System's weak fairness keeps it moving.  Quint's
  proof assumes the invariant Typed (the token at a node, every colour white or black),
  which its Typed_holds proves by induction: here Typed is the type of the values at
  `system`, the rank's region T, and the obligations that each event keeps the type
  (keep:*) are Typed_holds.  The states range over the whole type, as Quint's proof clears
  init and starts from any Typed state.  At ewd840_3; Quint proves it for every N.  Once termination is
  detected no action of quint's is enabled; writ ends the run there by `:finish`, as
  writ.spec-demo.ewd840-spec does."
  (:require [writ.spec :refer [spec graph on temporal refine ann]]
            [writ.spec-demo.ewd840 :as ewd]))

(spec writ.spec-demo.ewd840
  "Detect that every node of a ring of three went passive."
  {:out {:done Any}})

;; Typed, the states the ring's variables make and no other keys: quint's state is its
;; variables, and the proof compares whole states (a step that changes none stutters)
(refine Typed (Closed {:active (Tuple Bool Bool Bool)
                       :color  (Tuple (Or :white :black) (Or :white :black) (Or :white :black))
                       :tpos   (Or 0 1 2)
                       :tcolor (Or :white :black)}))
(ann system [Typed -> Any])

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
