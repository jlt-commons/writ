(ns writ.spec-demo.fx-drift-spec
  "fx-spec with effect sets the shell no longer keeps: serve-counted now
  counts, and stamp no longer only reads the clock."
  (:require [writ.spec-demo.fx-shell :as shell]
            [writ.spec-demo.pipeline :as p]
            [writ.spec :refer [spec ann law effects refine graph]]))

(spec writ.spec-demo.pipeline)

(ann normalize [String -> String])
(ann valid?    [String -> Bool])
(ann respond   [String -> (Tuple Keyword String)])
(ann handle [Raw -> Response])

(refine Raw String)
(refine Response (Tuple Keyword String))

(graph {:name request})

(effects shell/serve-counted #{:io})
(effects shell/stamp #{:time :io})

(law answers (forall [s String] (keyword? (first (handle s)))))
(law ok-exactly-when-short
  (forall [s String]
    (= (= :ok (first (handle s)))
       (<= 1 (count (clojure.string/lower-case (clojure.string/trim s))) 8))))
(law keeps-the-cleaned-input
  (forall [s String]
    (= (second (handle s)) (clojure.string/lower-case (clojure.string/trim s)))))
