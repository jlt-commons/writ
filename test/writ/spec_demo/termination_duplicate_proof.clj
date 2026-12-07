(ns writ.spec-demo.termination-duplicate-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.termination-duplicate-spec)

(decreases-via walk {})
