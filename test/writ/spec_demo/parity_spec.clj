(ns writ.spec-demo.parity-spec
  "An invariant on a plain state: a bump lands there with no refinement
  to check, so the invariant must be checked on its own."
  (:require [writ.spec :refer [spec ann refine graph law at]]))

(spec writ.spec-demo.parity)

(ann bump [N -> N])
(ann wrap [N -> Up])

(refine Up [c (Tuple Keyword Int)] (= :Up (first c)))

(refine N Int)

(graph {:final [Up], :start [N 0]})

(at N (fn [n] (even? n)))
(at Up (fn [c] (even? (second c))))

(law bump-adds-one (forall [n Int] (= (inc n) (bump n))))
(law wrap-keeps-it (forall [n Int] (= n (second (wrap n)))))
