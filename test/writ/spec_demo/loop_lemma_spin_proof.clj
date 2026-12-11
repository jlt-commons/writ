(ns writ.spec-demo.loop-lemma-spin-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.loop-lemma-spin-spec)

(decreases-via steps {:use [square-shrinks]})
