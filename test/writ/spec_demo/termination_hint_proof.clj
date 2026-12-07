(ns writ.spec-demo.termination-hint-proof
  (:require [writ.spec :refer [proof-of lemma decreases-via]]))

(proof-of writ.spec-demo.termination-hint-spec)

(lemma square-step
  (forall [n Nat]
    (=> (pos? n)
        (and (<= 0 (* 0 0)) (< (* 0 0) (* n n))))))

(decreases-via walk {:use [square-step] :induct n})
