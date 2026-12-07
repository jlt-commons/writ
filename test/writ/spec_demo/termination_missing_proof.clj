(ns writ.spec-demo.termination-missing-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.termination-square-no-assumption-spec)

(decreases-via walk {:use [missing-lemma]})
