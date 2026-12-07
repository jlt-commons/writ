(ns writ.spec-demo.termination-unreachable-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.termination-unreachable-spec)

(decreases-via walk {})
