(ns writ.spec-demo.unwritten-count-spec
  "The same, with a law that keeps every element."
  (:require [writ.spec :refer [spec ann law rejects]]))

(spec writ.spec-demo.unwritten-sort {:test false})

(ann isort [(List Nat) -> (List Nat)])

(defn ascending? [xs] (or (empty? xs) (apply <= xs)))

(law sorted (forall [xs] (ascending? (isort xs))))
(law keeps-every-element (forall [xs] (= (count xs) (count (isort xs)))))

(rejects isort (fn [xs] (sort (distinct xs))))
