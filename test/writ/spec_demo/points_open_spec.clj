(ns writ.spec-demo.points-open-spec
  "A law true of a Point of its fields alone: mirror builds a fresh Point, so twice
  mirrored, a Point that holds another key (assoc p :z 1) is not itself.  A record type is
  open, so the law is false; the tester draws such a Point and refutes it."
  (:require [writ.spec :refer [spec record-type ann law]]))

(spec writ.spec-demo.points)

(record-type Point [x Int, y Int])

(ann shift [Point Int -> Point])
(ann mirror [Point -> Point])

(law mirror-twice-is-the-point
  (forall [p Point] (= p (mirror (mirror p)))))
