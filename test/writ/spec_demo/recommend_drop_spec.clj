(ns writ.spec-demo.recommend-drop-spec
  (:require [writ.spec :refer [spec ann graph law recommends]]))

(spec writ.spec-demo.recommend-drop {:test false})

(ann walk [(List Nat) -> (List Nat)]
  {:ensures (fn [xs r] (= r xs))})

(defn drop-last* [xs]
  (if (seq xs) (vec (butlast xs)) nil))

(recommends drop-last* [xs]
  (seq xs))

(defn unused [x]
  x)

(recommends unused [x]
  false)

(defn throwing [x]
  x)

(recommends throwing [x]
  (throw (ex-info "predicate boom" {})))

(law valid-drop
  (forall [xs (List Nat)]
    (=> (seq xs)
        (= (count (drop-last* (walk xs))) (dec (count xs))))))

(law invalid-empty-recommendation
  (= (walk []) (drop-last* [])))

(law throwing-recommendation
  (= (walk [1]) [(throwing 1)]))

(graph walking
  {:states {:items (List Nat)}
   :edges {:items {[walk] #{:items}}}})
