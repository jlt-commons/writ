(ns writ.spec-demo.fx-spec
  "The pipeline's spec, with what each fn of its shell may do."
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

(effects shell/serve #{:io})
(effects shell/serve-counted #{:io :state})
(effects shell/stamp #{:time})
(effects shell/pick #{:random})
(effects shell/quiet #{})
(effects handle #{})

(law answers (forall [s String] (keyword? (first (handle s)))))
(law ok-exactly-when-short
  (forall [s String]
    (= (= :ok (first (handle s)))
       (<= 1 (count (clojure.string/lower-case (clojure.string/trim s))) 8))))
(law keeps-the-cleaned-input
  (forall [s String]
    (= (second (handle s)) (clojure.string/lower-case (clojure.string/trim s)))))
