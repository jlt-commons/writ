(ns writ.spec-demo.readers-writers-live-spec
  "quint's examples/classic/distributed/ReadersWriters/ReadersWriters.qnt (Apache-2.0,
  Copyright 2022 Informal Systems) under its `Fairness`: the weak fairness of TryRead(actor)
  and TryWrite(actor) for each actor, of ReadOrWrite and of Stop, at two actors.  Its
  `Liveness`, one property per actor and conjunct, holds (the TLA+ examples check it with
  TLC, ReadersWriters.tla's MC); writ's search finds no fair lasso that breaks one."
  (:require [writ.spec :refer [spec graph on fair temporal]]
            [writ.spec-demo.readers-writers :as rw]))

(spec writ.spec-demo.readers-writers
  "Serve readers and writers from a queue."
  {:in  {}
   :out {}})

(graph
  init   {:ready system}
  system {:try-read system, :try-write system, :read-or-write system, :stop system})

(on system {:with {actor rw/actors}}
  {:try-read  {:when (fn [s {:keys [actor]}] (rw/can-try-read? s actor))  :by (fn [s {:keys [actor]}] (rw/try-read s actor))}
   :try-write {:when (fn [s {:keys [actor]}] (rw/can-try-write? s actor)) :by (fn [s {:keys [actor]}] (rw/try-write s actor))}
   :stop      {:when (fn [s {:keys [actor]}] (rw/can-stop? s actor))      :by (fn [s {:keys [actor]}] (rw/stop s actor))}})

(on system
  {:read-or-write {:when (fn [s] (rw/can-read-or-write? s)) :by (fn [s] (rw/read-or-write s))}})

;; quint's Fairness; quint's Init is a state, writ's `init` a step, fair so that it runs
(fair :weak init)
(fair :weak [system :try-read {:actor 1}])
(fair :weak [system :try-read {:actor 2}])
(fair :weak [system :try-write {:actor 1}])
(fair :weak [system :try-write {:actor 2}])
(fair :weak :read-or-write)
(fair :weak :stop)

;; quint's Liveness, a property per actor and conjunct
(temporal reads-1 (always (eventually (fn [s] (contains? (:readers s) 1)))))
(temporal reads-2 (always (eventually (fn [s] (contains? (:readers s) 2)))))
(temporal writes-1 (always (eventually (fn [s] (contains? (:writers s) 1)))))
(temporal writes-2 (always (eventually (fn [s] (contains? (:writers s) 2)))))
(temporal stops-reading-1 (always (eventually (fn [s] (not (contains? (:readers s) 1))))))
(temporal stops-reading-2 (always (eventually (fn [s] (not (contains? (:readers s) 2))))))
(temporal stops-writing-1 (always (eventually (fn [s] (not (contains? (:writers s) 1))))))
(temporal stops-writing-2 (always (eventually (fn [s] (not (contains? (:writers s) 2))))))
