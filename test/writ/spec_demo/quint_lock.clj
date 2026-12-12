(ns writ.spec-demo.quint-lock
  "Quint's lock (quint/testFixture/veil/lock.qnt, Apache 2.0, see NOTICE)
  in Clojure: processes :a, :b and :c take a lock in turn.  The module's
  state is three atoms, and each of its actions, request, enter and leave,
  is a step on the process a move names.  Quint picks the process and the
  action with nondet; here a run is a script of moves, and since an
  invariant's induction ranges over every value a step may be entered on,
  it covers every choice."
  (:require [writ.run :as run]))

(def ^:private stage (atom {:a {:at :idle :visits 0} :b {:at :idle :visits 0} :c {:at :idle :visits 0}}))
(def ^:private lock (atom :free))
(def ^:private entries (atom 0))

(defn- pick [{:keys [moves]}]
  (if (seq moves)
    (let [[act p] (first moves)
          m {:p p :moves (vec (rest moves))}]
      (case act
        :request [:request m]
        :enter [:enter m]
        :leave [:leave m]))
    [:stop {:moves []}]))

;; action request(p): stage.get(p).at == Idle
(defn- request [{:keys [p] :as m}]
  (if (= :idle (get-in @stage [p :at]))
    (do (swap! stage assoc-in [p :at] :waiting)
        [:ok m])
    [:blocked m]))

;; action enter(p): stage.get(p).at == Waiting, lock == Free
(defn- enter [{:keys [p] :as m}]
  (if (and (= :waiting (get-in @stage [p :at])) (= :free @lock))
    (do (swap! stage assoc p {:at :critical :visits (inc (get-in @stage [p :visits]))})
        (reset! lock [:held p])
        (swap! entries inc)
        [:ok m])
    [:blocked m]))

;; action leave(p): lock == HeldBy(p)
(defn- leave [{:keys [p] :as m}]
  (if (= [:held p] @lock)
    (do (swap! stage assoc-in [p :at] :idle)
        (reset! lock :free)
        [:ok m])
    [:blocked m]))

(defn steps [moves]
  (run/run 'writ.spec-demo.quint-lock nil {:moves moves}))
