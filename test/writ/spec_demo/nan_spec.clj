(ns writ.spec-demo.nan-spec
  "Laws over values that may be NaN: with same, a NaN is the same as a
  NaN; with =, a law over them would be false."
  (:require [writ.spec :refer [spec ann law graph same refine]]))

(spec writ.spec-demo.nan {:require :proved})

(ann wrap [Any! -> (Vec Any!)])
(ann tag [Keyword Any! -> (Vec Any!)])

(refine X Any!)

(graph {:name passing})

(law a-wrap-holds-its-value
  (forall [x Any!] (same (wrap x) [:v x])))

(law a-tag-keeps-its-value
  (forall [k Keyword, x Any!] (same (tag k x) [k x])))

(law a-wrapped-nan-is-the-same-as-one (same (wrap ##NaN) [:v ##NaN]))

(law a-wrapped-nan-is-not-equal-to-one (not (= (wrap ##NaN) [:v ##NaN])))
