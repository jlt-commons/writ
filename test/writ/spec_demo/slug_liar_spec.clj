(ns writ.spec-demo.slug-liar-spec
  "A signature for clojure.string/trim that it does not keep: the check
  runs the laws with trim wrapped, so the lie shows where trim returns.
  lower-case takes Any here, so the static check lets the lie through."
  (:require [clojure.string :as str]
            [writ.spec :refer [spec ann refine graph law assume]]))

(spec writ.spec-demo.slug)

(assume str/trim [String -> Nat])
(assume str/lower-case [Any -> String])

(ann clean [Raw -> Clean])
(ann same-slug? [String String -> Bool])

(refine Clean [s String] (= s (str/lower-case (str/trim s))))

(refine Raw String)

(graph {:name slugging})

(law a-string-has-its-own-slug
  (forall [s String] (same-slug? s s)))
