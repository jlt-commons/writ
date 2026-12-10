(ns writ.spec-demo.slug-liar-static-spec
  "A signature for clojure.string/trim that it does not keep, seen by the
  static check: the prelude types lower-case, which trim's Nat is passed."
  (:require [clojure.string :as str]
            [writ.spec :refer [spec ann refine law assume]]))

(spec writ.spec-demo.slug)

(assume str/trim [String -> Nat])

(ann clean [Raw -> Clean])
(ann same-slug? [String String -> Bool])

(refine Clean [s String] (= s (str/lower-case (str/trim s))))

(refine Raw String)

(law a-string-has-its-own-slug
  (forall [s String] (same-slug? s s)))
