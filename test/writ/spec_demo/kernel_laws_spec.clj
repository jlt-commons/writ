(ns writ.spec-demo.kernel-laws-spec
  "Laws over Nat, Int, lists, records and tagged data that writ proves, for taking them to
   writ's kernel (writ.lean.clj-model-laws-test)."
  (:require [writ.spec :refer [spec data ann law]]))

(spec writ.spec-demo.kernel-laws {:require :proved})

(data Shape (circle Nat) (rect Nat Nat))

(ann add [Int Int -> Int])
(ann double-all [(List Nat) -> (List Nat)])
(ann total [(List Nat) -> Nat])
(ann label [{:name String :n Nat} -> String])
(ann shape-area [Shape -> Nat])
(ann clamp [Int Int Int -> Int])

(law add-commutes (forall [a Int, b Int] (= (add a b) (add b a))))

(law clamp-stays-in-range
  (forall [x Int, lo Int, hi Int] (=> (<= lo hi) (and (<= lo (clamp x lo hi)) (<= (clamp x lo hi) hi)))))

(law double-all-keeps-the-count (forall [xs (List Nat)] (= (count (double-all xs)) (count xs))))

(law total-is-not-negative (forall [xs (List Nat)] (<= 0 (total xs))))

(law a-label-is-a-string (forall [r {:name String :n Nat}] (string? (label r))))

(law an-area-is-not-negative (forall [s Shape] (<= 0 (shape-area s))))
