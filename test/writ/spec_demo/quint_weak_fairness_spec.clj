(ns writ.spec-demo.quint-weak-fairness-spec
  "quint's examples/language-features/weakFairness.qnt (Apache-2.0, Copyright 2022
  Informal Systems): the weak fairness of `finish` declared on its event, so every
  property assumes it.  eventuallyDone and notDoneLeadsToDone hold, the first proved by a
  ranking that stays 0; notDoneLeadsToDoneNoFairness, which assumes none, is
  fairness.qnt's noopFairDone (writ.spec-demo.quint-fairness-spec)."
  (:require [writ.spec :refer [spec graph on temporal]]
            [writ.spec-demo.quint-fairness :as f]))

(spec writ.spec-demo.quint-fairness
  "Finish once, or do nothing."
  {:in {:done Bool} :out {}})

(graph
  sys {:finish sys, :noop sys})

(on sys
  {:finish {:when (fn [s] (f/finishing? s)) :by (fn [s] (f/finish s)) :fair :weak}
   :noop   {}})

(temporal eventually-done
  (eventually (fn [s] (f/done? s)))
  :rank (fn [s] 0))

(temporal not-done-leads-to-done
  (leads-to (fn [s] (not (f/done? s))) (fn [s] (f/done? s))))
