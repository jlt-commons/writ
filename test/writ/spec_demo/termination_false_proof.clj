(ns writ.spec-demo.termination-false-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.termination-false-spec)

(decreases-via walk {})
