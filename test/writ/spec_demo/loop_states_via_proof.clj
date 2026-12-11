(ns writ.spec-demo.loop-states-via-proof
  (:require [writ.spec :refer [proof-of decreases-via]]))

(proof-of writ.spec-demo.loop-states-via-spec)

(decreases-via busy-trips {})
