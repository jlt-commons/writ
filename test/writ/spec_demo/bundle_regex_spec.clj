(ns writ.spec-demo.bundle-regex-spec
  "A spec whose refinement reads a regex: a bundle carries it."
  (:require [writ.spec :refer [spec ann refine law]]))

(spec writ.spec-demo.bundle-regex)

(refine Digits [s String] (boolean (re-matches #"[0-9]+" s)))

(ann size [Nat -> Nat])

(law size-counts-one-more
  (forall [n Nat] (= (size n) (inc n))))
