(ns writ.spec-demo.loop-lemma-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.loop-lemma-spec)

(decreases-via steps {:use [square-shrinks]})
