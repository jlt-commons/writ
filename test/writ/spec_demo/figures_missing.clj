(ns writ.spec-demo.figures-missing
  "area has no method for :rect: a Shape it is signed for.")

(defmulti area first)
(defmethod area :square [[_ side]] (* side side))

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
