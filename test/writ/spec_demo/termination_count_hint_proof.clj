(ns writ.spec-demo.termination-count-hint-proof
  (:require [writ.spec :refer [proof-of lemma hint]]))

(proof-of writ.spec-demo.termination-count-spec)

(lemma count-rest
  (forall [xs (List Nat)]
    (=> (seq xs)
        (and (<= 0 (count (rest xs)))
             (< (count (rest xs)) (count xs))))))

;; one generated law, hinted by name -- no decreases-via needed
(hint walk-list:decreases:1 {:use [count-rest]})
