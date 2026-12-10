(ns writ.spec-demo.gauge-vacuous-spec
  "An invariant the state's own refinement already says: every Hot is
  :Hot, so it constrains nothing."
  (:require [writ.spec :refer [spec ann refine graph invariant law]]
            [writ.spec-demo.gauge :refer [cool]]))

(spec writ.spec-demo.gauge)

(ann cool [Hot -> (Or Cold Hot)])

(refine Hot  [g (Tuple Keyword Int)] (= :Hot (first g)))
(refine Cold [g (Tuple Keyword Int)] (= :Cold (first g)))

(graph gauge
  {:final [Cold]
   :start [Hot [:Hot 8]]})

(invariant gauge :hot [g] (= :Hot (first g)))
