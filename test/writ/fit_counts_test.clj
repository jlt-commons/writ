(ns writ.fit-counts-test
  "A refinement whose predicate ties a count to another count or bounds a field by one is
  built to fit, as one that pins a field to a literal is (writ.spec.fit): two vectors of one
  length, (= (count (:a x)) (count (:b x))), are cut to the shorter; an index below a count,
  (< (:i x) (count (:a x))), is taken modulo it; a count that must be positive is met by
  drawing again.  Without it a ring's state, writ.spec-demo.ewd840-n-proof-spec's Typed, is
  never drawn."
  (:require [clojure.test :refer [deftest is]]
            [writ.spec.fit :as fit]
            writ.spec-demo.ewd840-n-proof-spec))

(deftest a-ring-of-any-size-is-drawn
  (let [xs (fit/sample 'Typed 'writ.spec-demo.ewd840-n-proof-spec 200)
        typed? @(resolve 'writ.spec-demo.ewd840-n-proof-spec/Typed?)]
    (is (= 200 (count xs)))
    (is (every? typed? xs))
    (is (< 3 (count (distinct (map #(count (:active %)) xs)))) "rings of several sizes")))
