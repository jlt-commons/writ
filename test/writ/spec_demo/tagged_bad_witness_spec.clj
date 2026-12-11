(ns writ.spec-demo.tagged-bad-witness-spec
  (:require [writ.spec :refer [spec data ann refine graph law]]))

(spec writ.spec-demo.tagged)

(data Answer (Hit Any) (Miss))
(ann answer [Msg Any -> (Or Hit Miss)])
(refine Hits [a Answer] (= :Hit (first a)))
(refine Misses [a Answer] (= :Miss (first a)))

(refine Hit Hits)
(refine Miss Misses)
(refine Msg Any)

(graph {:name reply, :witnesses {[Msg Hit] [["ab" 1] "ab"]}})

(law a-tagged-message-hits (forall [v Any] (= (answer ["abcd" v] "abcd") [:Hit v])))
