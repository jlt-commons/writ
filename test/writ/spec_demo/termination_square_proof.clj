(ns writ.spec-demo.termination-square-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.termination-square-spec)

(decreases-via walk {:use [square-step]})
