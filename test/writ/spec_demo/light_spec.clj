(ns writ.spec-demo.light-spec
  (:require [writ.spec :refer [spec data ann law graph refine]]))

(spec writ.spec-demo.light)

(data Light Red Amber Green)

(ann tick [Showing -> Showing])

(refine Showing (Tuple Light Nat))

(graph light {})

(law a-light-holds-for-three-ticks
  (forall [n Nat] (= [[:Red] (inc n)] (tick [[:Red] n]))))
