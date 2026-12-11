(ns writ.spec-demo.loop-lemma-count-spec
  "A loop over a list: its guard and measure are outside the linear
  fragment, and the measure's decrease is proved as a law with no lemma."
  (:require [writ.spec :refer [spec ann loop-spec law]]))

(spec writ.spec-demo.loop-lemma-count {:test false})

(ann tally [(List Nat) -> Nat]
  {:ensures (fn [xs r] (<= 0 r))})

(loop-spec tally [ys k]
  {:decreases [(count ys)]})

(law tally-counts
  (forall [xs (List Nat)] (= (tally xs) (count xs))))
