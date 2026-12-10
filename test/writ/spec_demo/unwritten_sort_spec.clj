(ns writ.spec-demo.unwritten-sort-spec
  "A sort spec written before the sort: it says only that the result is
  in order, which a sort that drops duplicates also meets."
  (:require [writ.spec :refer [spec ann law rejects]]))

(spec {:test false})

(ann isort [(List Nat) -> (List Nat)])

(defn ascending? [xs] (or (empty? xs) (apply <= xs)))

(law sorted (forall [xs] (ascending? (isort xs))))

(rejects isort (fn [xs] (sort (distinct xs))))
