(ns writ.spec-demo.lean-spec
  "No target named, an alias with no predicate, and binders typed by the
  signatures they are passed to."
  (:require [writ.spec :refer [spec ann refine graph law]]))

(spec {:test false})

(refine Pair (Tuple Nat Nat))

(ann swap-pair [Pair -> Swapped])
(ann total     [(List Nat) -> Nat])
(ann scale     [Nat (List Nat) -> (List Nat)])

(refine Swapped Pair)

(graph {:name pairs})

(law swapping-twice-is-the-pair (forall [p] (= p (swap-pair (swap-pair p)))))

(law total-of-scaled (forall [k xs] (= (* k (total xs)) (total (scale k xs)))))

;; n is no direct argument of a signed fn, so it keeps its type
(law total-of-a-repeat (forall [n Nat, xs] (= (* n (total xs)) (total (apply concat (repeat n xs))))))
