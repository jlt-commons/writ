(ns writ.spec-demo.semaphore
  "quint's testFixture/veil/semaphore.qnt (Apache-2.0, Copyright 2022
  Informal Systems) as plain fns of the state {:critical #{p} :free bool}:
  a lock any process takes, quint's procs the three of `procs`.")

(def procs #{:p1 :p2 :p3})

(defn can-enter? [s _p] (:free s))
(defn enter [s p] (-> s (update :critical conj p) (assoc :free false)))

(defn can-leave? [s p] (contains? (:critical s) p))
(defn leave [s p] (-> s (update :critical disj p) (assoc :free true)))

(defn- init
  "quint's `init`: no process in its critical section, the lock free."
  [_]
  [:ready {:critical #{} :free true}])
