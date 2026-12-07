(ns writ.spec-demo.recommend-shapes-spec
  (:require [writ.spec :refer [spec recommends]]))

(spec writ.spec-demo.recommend-shapes {:test false})

(defn drop-last* [xs]
  (if (seq xs) (vec (butlast xs)) nil))

(recommends drop-last* [xs]
  (seq xs))
