(ns writ.spec-demo.climb-anywhere-spec
  "The climb, but a run may start at any Up: nothing makes the first
  count even, so a climb may not assume it is."
  (:require [writ.spec :refer [spec ann refine graph invariant law]]))

(spec writ.spec-demo.climb)

(ann climb [Up -> Up])

(refine Up [c (Tuple Keyword Int)] (= :Up (first c)))

(graph climbing
  {:final [Up]
   :start Up})

(invariant climbing :up [c] (even? (second c)))

(law a-climb-adds-two
  (forall [c Up] (= (+ 2 (second c)) (second (climb c)))))
