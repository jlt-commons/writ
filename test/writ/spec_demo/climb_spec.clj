(ns writ.spec-demo.climb-spec
  "An invariant that holds by induction only: a climb keeps an even count
  even, but takes an odd one to an odd one."
  (:require [writ.spec :refer [spec ann refine graph invariant law]]))

(spec writ.spec-demo.climb)

(ann climb [Up -> Up])

(refine Up [c (Tuple Keyword Int)] (= :Up (first c)))

(graph climbing
  {:final [Up]
   :start [Up [:Up 0]]})

(invariant climbing :up [c] (even? (second c)))

(law a-climb-adds-two
  (forall [c Up] (= (+ 2 (second c)) (second (climb c)))))
