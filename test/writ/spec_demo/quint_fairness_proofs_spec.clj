(ns writ.spec-demo.quint-fairness-proofs-spec
  "quint's fairness_proofs.lean: stepFairDone by WF1, `eventually_of_leads_to_not` and
  `wf1_inv`, with a rank that stays 0 (every fair step that changes the state reaches
  done).  noopFairDone, ranked the same way, is refused: a noop changes nothing, so
  nothing fair is enabled while not done, as quint refuses the proof file for it."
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
  :fair [[:weak (or :finish :noop)]]
  :rank (fn [s] 0))

(temporal noop-fair-done
  (eventually (fn [s] (f/done? s)))
  :fair [[:weak :noop]]
  :rank (fn [s] 0))
