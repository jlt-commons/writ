(ns writ.spec-demo.recommend-arities-spec
  (:require [writ.spec :refer [spec ann graph recommends]]))

(spec writ.spec-demo.recommend-drop {:test false})

(ann walk [(List Nat) -> (List Nat)]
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

(graph walking
  {:states {:items (List Nat)}
   :edges {:items {[walk] #{:items}}}})
