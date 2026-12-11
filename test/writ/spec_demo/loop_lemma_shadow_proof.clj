(ns writ.spec-demo.loop-lemma-shadow-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.loop-lemma-shadow-spec)

(decreases-via climb {})
