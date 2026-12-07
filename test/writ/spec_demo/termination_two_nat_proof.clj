(ns writ.spec-demo.termination-two-nat-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.termination-two-nat-spec)

(decreases-via walk {})
