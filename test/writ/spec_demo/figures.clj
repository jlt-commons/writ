(ns writ.spec-demo.figures
  "Closed multimethods over data types: a method per constructor, one
  dispatching on two arguments, one with a default, and one whose methods
  recur through the multimethod.")

(defmulti area first)
(defmethod area :square [[_ side]] (* side side))
(defmethod area :rect [[_ w h]] (* w h))

(defmulti scale (fn [s _] (first s)))
(defmethod scale :square [[_ side] k] [:square (* k side)])
(defmethod scale :rect [[_ w h] k] [:rect (* k w) (* k h)])

(defmulti label first)
(defmethod label :square [_] "square")
(defmethod label :default [_] "shape")

(defmulti size first)
(defmethod size :num [_] 1)
(defmethod size :add [[_ a b]] (+ 1 (size a) (size b)))
(defmethod size :neg [[_ a]] (inc (size a)))
