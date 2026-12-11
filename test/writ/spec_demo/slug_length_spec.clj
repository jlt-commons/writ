(ns writ.spec-demo.slug-length-spec
  "A law only whitespace breaks: trimming shortens a padded string."
  (:require [writ.spec :refer [spec ann graph law refine]]))

(spec writ.spec-demo.slug {:test false})

(ann clean [Raw -> Out])
(ann same-slug? [String String -> Bool])

(refine Out String)
(refine Raw String)

(graph {:name slugging})

(law cleaning-keeps-the-length
  (forall [s String] (= (count (clean s)) (count s))))
