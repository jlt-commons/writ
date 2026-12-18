(ns writ.spec-demo.family-nan-spec
  "Law families over values that may hold a NaN (writ-c7d.123): an open record's other keys,
  a Double!.  Each law compares the values two calls build with same, so a NaN is the same as
  itself; with = each would be false of a NaN."
  (:require [writ.spec :refer [spec ann lawful inverse]]))

(spec writ.spec-demo.family-nan {})

(ann get-name [{:name String} -> String])
(ann set-name [{:name String} String -> {:name String}])
(ann pick [Double! Double! -> Double!])
(ann keep-it [Double! -> Double!])
(ann box [Double! -> (Vec Double!)])
(ann unbox [(Vec Double!) -> Double!])

(lawful [get-name set-name] :lens)
(lawful pick :semigroup)
(lawful keep-it :idempotent)
(inverse unbox box)
