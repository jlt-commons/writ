(ns writ.spec-demo.readers-writers-spec
  "quint's examples/classic/distributed/ReadersWriters/ReadersWriters.qnt (Apache-2.0,
  Copyright 2022 Informal Systems) model checked, at two actors (ReadersWriters_5's five give
  a queue of up to ten requests in any order).  quint verifies TypeOK and Safety (the
  examples' dashboard, `quint verify --init=Init --step=Next`); writ finds both hold in every
  reachable state.  Stop draws its actor from readers.union(writers): here from the actors,
  enabled for those reading or writing."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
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

(defn type-ok?
  "quint's TypeOK."
  [{:keys [readers writers waiting]}]
  (and (every? rw/actors readers) (every? rw/actors writers)
       (every? (fn [[k a]] (and (#{:read :write} k) (rw/actors a))) waiting)))

(defn safe?
  "quint's Safety: no one reads while someone writes, and at most one writes."
  [{:keys [readers writers]}]
  (and (not (and (seq readers) (seq writers))) (<= (count writers) 1)))

(invariant type-ok {system (fn [s] (type-ok? s))})

(invariant safety {system (fn [s] (safe? s))})

(model-check {})
