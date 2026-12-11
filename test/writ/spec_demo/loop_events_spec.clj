(ns writ.spec-demo.loop-events-spec
  "An event loop over a list: its measure is outside the linear fragment,
  so each arm's decrease is its own law, tally:loop-decreases:1 to 4."
  (:require [writ.spec :refer [spec ann loop-spec law]]))

(spec writ.spec-demo.loop-events {:test false})

(ann tally [(List Keyword) -> Nat])

(loop-spec tally [evs n]
  {:decreases [(count evs)]})

(law tally-resets
  (forall [xs (List Keyword)]
    (= (tally (concat xs [:reset])) 0)))
