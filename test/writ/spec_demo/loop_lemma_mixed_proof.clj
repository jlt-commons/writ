(ns writ.spec-demo.loop-lemma-mixed-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.loop-lemma-mixed-spec)

(decreases-via rounds {})
