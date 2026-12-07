(ns writ.spec-demo.termination-zero-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.termination-zero-spec)

(decreases-via walk {})
