(ns writ.spec-demo.gauge-spec
  "A gauge's state graph with an invariant: while hot, its count is
  even.  Every edge that may land in :hot carries the predicate as its
  own obligation, and the start value must satisfy it too."
  (:require [writ.spec :refer [spec ann refine graph invariant law]]
            [writ.spec-demo.gauge :refer [cool]]))

(spec writ.spec-demo.gauge)

(ann cool [Hot -> (Or Cold Hot)])

(refine Hot  [g (Tuple Keyword Int)] (= :Hot (first g)))
(refine Cold [g (Tuple Keyword Int)] (= :Cold (first g)))

(graph gauge
  {:final [Cold]
   :start [Hot [:Hot 8]]})

(invariant gauge :hot [g] (even? (second g)))

(law a-hot-gauge-cools (forall [g Hot] (or (= :Cold (first (cool g)))
                                           (< (second (cool g)) (second g)))))

(law an-even-hot-gauge-drops-by-two
  (forall [g Hot] (=> (and (even? (second g)) (<= 2 (second g)))
                      (= (cool g) [:Hot (- (second g) 2)]))))
