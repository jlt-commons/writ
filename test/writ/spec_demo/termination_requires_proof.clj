(ns writ.spec-demo.termination-requires-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.termination-requires-spec)

(decreases-via walk {})
