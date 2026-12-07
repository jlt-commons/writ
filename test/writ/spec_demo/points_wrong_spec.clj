(ns writ.spec-demo.points-wrong-spec
  "A record type that leaves out one of the defrecord's fields."
  (:require [writ.spec :refer [spec record ann graph]]))

(spec writ.spec-demo.points {:test false})

(record Point [x Int])

(ann shift [Point Int -> Point])
(ann mirror [Point -> Point])

(graph moving {:states {:at Point} :edges {:at {[shift Int] #{:at}}}})
