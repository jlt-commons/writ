(ns writ.spec-demo.slug-cheat-spec
  "An assumption about the target itself: that would let the spec assume
  what it should check."
  (:require [clojure.string :as str]
            [writ.spec :refer [spec ann refine graph law assume]]))

(spec writ.spec-demo.slug)

(assume clean-is-idempotent (forall [s String] (= (clean (clean s)) (clean s))))

(ann clean [Raw -> Out])
(ann same-slug? [String String -> Bool])

(refine Out String)
(refine Raw String)

(graph {:name slugging})

(law a-string-has-its-own-slug
  (forall [s String] (same-slug? s s)))
