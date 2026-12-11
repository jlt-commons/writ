(ns writ.spec-demo.recommend-arities-spec
  (:require [writ.spec :refer [spec ann graph recommends refine]]))

(spec writ.spec-demo.recommend-drop {:test false})

(ann walk [Items -> Items]
  {:ensures (fn [xs r] (= r xs))})

(defn multi-arity
  ([x] x)
  ([x y] y))

(recommends multi-arity [x]
  (some? x))

(defn variadic [x & xs]
  x)

(recommends variadic [x]
  (some? x))

(refine Items (List Nat))

(graph {:name walking})
