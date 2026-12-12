(ns writ.spec-demo.quint-semaphore
  "Quint's semaphore (quint/testFixture/veil/semaphore.qnt, Apache 2.0, see
  NOTICE) in Clojure: any of the processes :a, :b and :c enters while the
  lock is free and leaves when it is in.  A run is a script of moves, one
  of the module's actions on a process each."
  (:require [writ.run :as run]))

(def ^:private critical (atom #{}))
(def ^:private free (atom true))

(defn- pick [{:keys [moves]}]
  (if (seq moves)
    (let [[act p] (first moves)
          m {:p p :moves (vec (rest moves))}]
      (case act
        :enter [:enter m]
        :leave [:leave m]))
    [:stop {:moves []}]))

;; action enter(p): free
(defn- enter [{:keys [p] :as m}]
  (if @free
    (do (swap! critical conj p)
        (reset! free false)
        [:ok m])
    [:blocked m]))

;; action leave(p): critical.contains(p)
(defn- leave [{:keys [p] :as m}]
  (if (contains? @critical p)
    (do (swap! critical disj p)
        (reset! free true)
        [:ok m])
    [:blocked m]))

(defn steps [moves]
  (run/run 'writ.spec-demo.quint-semaphore nil {:moves moves}))
