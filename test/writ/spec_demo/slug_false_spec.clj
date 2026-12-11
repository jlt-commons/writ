(ns writ.spec-demo.slug-false-spec
  "An assumption clojure.string does not keep."
  (:require [clojure.string :as str]
            [writ.spec :refer [spec ann refine graph law assume]]))

(spec writ.spec-demo.slug)

(assume trim-empties (forall [s String] (= "" (str/trim s))))

(ann clean [Raw -> Clean])
(ann same-slug? [String String -> Bool])

(refine Clean [s String] (= s (str/lower-case (str/trim s))))

(refine Raw String)

(graph {:name slugging})

(law cleaning-twice-is-cleaning-once
  (forall [s String] (= (clean (clean s)) (clean s))))

(law a-string-has-its-own-slug
  (forall [s String] (same-slug? s s)))

(law different-letters-differ
  (not (same-slug? "a" "b")))
