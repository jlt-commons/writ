(ns writ.spec-demo.slug-indirect-spec
  "An assumption about the target through a helper of the spec's own."
  (:require [clojure.string :as str]
            [writ.spec-demo.slug :as slug]
            [writ.spec :refer [spec ann refine graph law assume]]))

(spec writ.spec-demo.slug)

(defn cl [s] (slug/clean s))

(assume cl-is-idempotent (forall [s String] (= (cl (cl s)) (cl s))))

(ann clean [Raw -> Out])
(ann same-slug? [String String -> Bool])

(refine Out String)
(refine Raw String)

(graph {:name slugging})

(law a-string-has-its-own-slug
  (forall [s String] (same-slug? s s)))
