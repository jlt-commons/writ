(ns writ.spec-demo.ewd840
  "quint's examples/classic/distributed/ewd840/ewd840.qnt (Apache-2.0, Copyright 2022
  Informal Systems; Igor Konnov and Gabriela Moreira), Dijkstra's termination detection on a
  ring (EWD 840), at ewd840_3: the state {:active [bool ..] :color [color ..] :tpos node
  :tcolor color}, each action a guard and an effect.")

(def n 3)

(def nodes (set (range n)))

(defn- init
  "quint's `init`: any activity, colours and token position, the token black.  quint draws
  them with nondet; here they are the step's input, which ranges over every one."
  [{:keys [active color tpos]}]
  [:ready {:active active :color color :tpos tpos :tcolor :black}])

(defn can-initiate-probe? [{:keys [tpos tcolor color]}]
  (and (= 0 tpos) (or (= :black tcolor) (= :black (color 0)))))
(defn initiate-probe [s]
  (-> s (assoc :tpos (dec n) :tcolor :white) (assoc-in [:color 0] :white)))

(defn can-pass-token? [{:keys [tpos active color tcolor]} i]
  (and (pos? i) (= i tpos) (or (not (active i)) (= :black (color i)) (= :black tcolor))))
(defn pass-token [{:keys [color tcolor] :as s} i]
  (-> s
      (assoc :tpos (dec i) :tcolor (if (= :black (color i)) :black tcolor))
      (assoc-in [:color i] :white)))

(defn can-send-msg? [{:keys [active]} i j] (and (active i) (not= i j)))
(defn send-msg [s i j]
  (-> s
      (assoc-in [:active j] true)
      (update-in [:color i] #(if (> j i) :black %))))

(defn can-deactivate? [{:keys [active]} i] (active i))
(defn deactivate [s i] (assoc-in s [:active i] false))

(defn terminated?
  "Every node passive and the termination detected: no action of quint's is enabled."
  [{:keys [active tpos tcolor color]}]
  (and (not-any? true? active) (= 0 tpos) (= :white tcolor) (= :white (color 0))))
