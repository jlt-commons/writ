(ns writ.spec-demo.slug-user-spec
  (:require [writ.spec :refer [spec ann graph refine law]]
            [writ.spec-demo.slug :as slug]))

(spec writ.spec-demo.slug-user {:require :proved
                                :uses [writ.spec-demo.slug-spec]})

(ann answer [Raw -> Clean])

(refine Clean [s String] (= s (slug/clean s)))

(refine Raw String)

(graph {:name answering})

(law answering-is-idempotent
  (forall [s String] (= (answer (answer s)) (answer s))))

(law answering-thrice-is-idempotent
  (forall [s String] (= (answer (answer (answer s))) (answer s))))
