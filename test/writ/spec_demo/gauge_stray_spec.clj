(ns writ.spec-demo.gauge-stray-spec
  "An invariant that names a graph the spec does not have."
  (:require [writ.spec :refer [spec ann refine graph invariant law]]
            [writ.spec-demo.gauge :refer [cool]]))

(spec writ.spec-demo.gauge)

(ann cool [Hot -> (Or Cold Hot)])

(refine Hot  [g (Tuple Keyword Int)] (= :Hot (first g)))
(refine Cold [g (Tuple Keyword Int)] (= :Cold (first g)))

(graph gauge
  {:final [Cold]
   :start [Hot [:Hot 8]]})

(invariant gauges :hot [g] (even? (second g)))
