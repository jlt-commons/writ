(ns writ.spec-demo.termination-count-proof
  (:require [writ.spec :refer [proof-of lemma decreases-via]]))

(proof-of writ.spec-demo.termination-count-spec)

(lemma count-rest
  (forall [xs (List Nat)]
    (=> (seq xs)
        (and (<= 0 (count (rest xs)))
             (< (count (rest xs)) (count xs))))))

(decreases-via walk-list {:use [count-rest]})
