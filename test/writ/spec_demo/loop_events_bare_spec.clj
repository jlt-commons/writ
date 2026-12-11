(ns writ.spec-demo.loop-events-bare-spec
  "The event loop with no loop-spec: each arm's recur takes the rest of
  the events, so it descends."
  (:require [writ.spec :refer [spec ann law]]))

(spec writ.spec-demo.loop-events {:test false})

(ann tally [(List Keyword) -> Nat])

(law tally-resets
  (forall [xs (List Keyword)]
    (= (tally (concat xs [:reset])) 0)))
