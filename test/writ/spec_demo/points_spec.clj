(ns writ.spec-demo.points-spec
  "A defrecord given field types: its values are built as Points, and a fn
  signed to return one must return a Point, not a map that looks like one."
  (:require [writ.spec :refer [spec record ann law graph]]))

(spec writ.spec-demo.points)

(record Point [x Int, y Int])

(ann shift [Point Int -> Point])
(ann mirror [Point -> Point])

(graph moving
  {:start  [:at (writ.spec-demo.points/->Point 0 0)]
   :states {:at Point}
   :edges  {:at {[shift Int] #{:at}, [mirror] #{:at}}}})

(law shift-moves-x
  (forall [p Point, d Int] (= (+ (:x p) d) (:x (shift p d)))))

(law shift-keeps-y
  (forall [p Point, d Int] (= (:y p) (:y (shift p d)))))

(law mirror-twice-is-the-point
  (forall [p Point] (= p (mirror (mirror p)))))

(law mirror-swaps
  (forall [p Point] (and (= (:x p) (:y (mirror p))) (= (:y p) (:x (mirror p))))))
