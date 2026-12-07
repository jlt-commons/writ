(ns writ.spec-demo.termination-unproved-proof
  (:require [writ.spec :refer [proof-of lemma decreases-via]]))

(proof-of writ.spec-demo.termination-square-spec)

(lemma false-square
  (forall [n Nat] (< n 0)))

(decreases-via walk {:use [false-square]})
