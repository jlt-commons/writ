(ns writ.spec-demo.gauge-shallow-spec
  "Runs too short to cool the gauge: no run reaches the final state."
  (:require [writ.spec :refer [spec ann refine graph invariant law]]
            [writ.spec-demo.gauge :refer [cool]]))

(spec writ.spec-demo.gauge)

(ann cool [Hot -> (Or Cold Hot)])

(refine Hot  [g (Tuple Keyword Int)] (= :Hot (first g)))
(refine Cold [g (Tuple Keyword Int)] (= :Cold (first g)))

(graph gauge
  {:depth 2
   :final [Cold]
   :runs 5
   :start [Hot [:Hot 8]]})
