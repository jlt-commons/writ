(ns writ.spec-demo.totality-spec
  "Fns whose laws are proved, but which throw for some input their ann admits."
  (:require [writ.spec :refer [spec ann law]]))

(spec writ.spec-demo.totality {:test false})

(ann pair-at      [(Vec Nat) Nat -> (Vec Nat)])
(ann safe-pair-at [(Vec Nat) Nat -> (Vec Nat)])
(ann ratio        [Nat Nat -> Nat])
(ann sum-to       [Nat -> Nat])

(law a-pair-has-at-most-two
  (forall [v (Vec Nat), i Nat] (<= (count (pair-at v i)) 2)))

(law a-safe-pair-has-at-most-two
  (forall [v (Vec Nat), i Nat] (<= (count (safe-pair-at v i)) 2)))

(law sum-to-is-at-least-n
  (forall [n Nat] (<= n (sum-to n))))

(ann countdown [Nat Int -> Nat] {:requires (fn [n k] (<= n k))})
(ann sum-pairs [Nat -> Nat])
