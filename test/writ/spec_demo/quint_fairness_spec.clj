(ns writ.spec-demo.quint-fairness-spec
  "quint's fairness.qnt: `step = any { finish, noop }`, the wait step `sys` with an event
  each.  stepFairDone, WF of step implies eventually done, holds (a noop changes nothing,
  so it is no ⟨step⟩_vars step); noopFairDone, WF of noop alone, fails; enabledUntilDone
  holds.  Quint's init, done' = false, is :in's done, every boolean."
  (:require [writ.spec :refer [spec graph on temporal]]
            [writ.spec-demo.quint-fairness :as f]))

(spec writ.spec-demo.quint-fairness
  "Finish once, or do nothing."
  {:in {:done Bool} :out {}})

(graph
  sys {:finish sys, :noop sys})

(on sys
  {:finish {:when (fn [s] (f/finishing? s)) :by (fn [s] (f/finish s))}
   :noop   {}})

(temporal step-fair-done
  (eventually (fn [s] (f/done? s)))
  :fair [[:weak (or :finish :noop)]])

(temporal noop-fair-done
  (eventually (fn [s] (f/done? s)))
  :fair [[:weak :noop]])

(temporal enabled-until-done
  (always (or (fn [s] (f/done? s)) (enabled :finish))))
