(ns writ.spec-demo.figures-spec
  "Multimethods read as one fn each: a method per dispatch value."
  (:require [writ.spec :refer [spec data ann law graph]]))

(spec writ.spec-demo.figures)

(data Shape (square Nat) (rect Nat Nat))
(data Expr (num Int) (add Expr Expr) (neg Expr))

(ann area [Shape -> Nat])
(ann scale [Shape Nat -> Shape])
(ann label [Shape -> String])
(ann size [Expr -> Nat])

(graph scaling {:states {:shape Shape} :edges {:shape {[scale Nat] #{:shape}}}})

(law a-square-is-its-side-squared
  (forall [n Nat] (= (* n n) (area [:square n]))))

(law a-rect-is-width-times-height
  (forall [w Nat, h Nat] (= (* w h) (area [:rect w h]))))

(law scaling-by-one-changes-nothing
  (forall [s Shape] (= s (scale s 1))))

(law a-rect-is-labelled-by-the-default
  (forall [w Nat, h Nat] (= "shape" (label [:rect w h]))))

(law a-sum-is-one-more-than-its-parts
  (forall [a Expr, b Expr] (= (size [:add a b]) (+ 1 (size a) (size b)))))

(law every-expression-has-a-size
  (forall [e Expr] (pos? (size e))))

(law scaling-multiplies-every-side
  (forall [s Shape, k Nat]
    (= (scale s k) (case (first s) :square [:square (* k (second s))] :rect [:rect (* k (nth s 1)) (* k (nth s 2))]))))
