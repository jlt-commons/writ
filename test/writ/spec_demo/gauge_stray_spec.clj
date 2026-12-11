(ns writ.spec-demo.gauge-stray-spec
  "An `at` of a type that is no state of the graph."
  (:require [writ.spec :refer [spec ann refine graph law at]]
            [writ.spec-demo.gauge :refer [cool]]))

(spec writ.spec-demo.gauge)

(ann cool [Hot -> (Or Cold Hot)])

(refine Hot  [g (Tuple Keyword Int)] (= :Hot (first g)))
(refine Cold [g (Tuple Keyword Int)] (= :Cold (first g)))

(graph {:final [Cold], :start [Hot [:Hot 8]]})

(at Lukewarm (fn [g] (even? (second g))))
