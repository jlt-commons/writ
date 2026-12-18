(ns writ.spec-demo.family-nan-broken-spec
  "Family laws that are false, NaN or no NaN: same takes a NaN to be itself, not anything."
  (:require [writ.spec :refer [spec ann lawful inverse]]))

(spec writ.spec-demo.family-nan-broken {})

(ann get-name [{:name String} -> String])
(ann set-name-appending [{:name String} String -> {:name String}])
(ann box-scrubbed [Double! -> (Vec Double!)])
(ann unbox [(Vec Double!) -> Double!])

(lawful [get-name set-name-appending] :lens)
(inverse unbox box-scrubbed)
