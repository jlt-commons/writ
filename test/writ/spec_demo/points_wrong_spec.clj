(ns writ.spec-demo.points-wrong-spec
  "A record type that leaves out one of the defrecord's fields."
  (:require [writ.spec :refer [spec record-type ann]]))

(spec writ.spec-demo.points {:test false})

(record-type Point [x Int])

(ann shift [Point Int -> Point])
(ann mirror [Point -> Point])

