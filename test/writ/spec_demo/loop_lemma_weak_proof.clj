(ns writ.spec-demo.loop-lemma-weak-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.loop-lemma-weak-spec)

(decreases-via steps {:use [square-nat]})
