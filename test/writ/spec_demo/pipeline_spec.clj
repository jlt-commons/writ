(ns writ.spec-demo.pipeline-spec
  "The contract for writ.spec-demo.pipeline. The laws say what a request
  gets back; the `calls` forms say how the layers fit together."
  (:require [clojure.string :as str]
            [writ.spec :refer [spec ann law calls graph refine]]))

(spec writ.spec-demo.pipeline)

(ann normalize [Raw -> Clean])
(ann valid? [Clean -> Valid])
(ann respond [Clean -> Response])
(ann handle [Raw -> Response])

(defn cleaned [s] (str/lower-case (str/trim s)))

;; what normalize hands on: trimmed and lower case already
(refine Clean [s String] (= s (cleaned s)))

(refine Raw String)
(refine Response (Tuple Keyword String))
(refine Valid Bool)

(graph {:name request})

(calls normalize [str/lower-case str/trim])
(calls valid?    [])
(calls respond   [valid?])
(calls handle    [normalize respond])

;; the request is normalized, the normalized request is what respond
;; answers, and its answer is handle's
(calls handle [s]
  [s normalize respond :result]
  [normalize :result])

(law handle-answers-with-the-cleaned-input
  (forall [s String] (= (second (handle s)) (cleaned s))))

(law ok-exactly-when-short
  (forall [s String]
    (= (= :ok (first (handle s))) (<= 1 (count (cleaned s)) 8))))
