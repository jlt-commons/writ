(ns writ.spec-demo.badge-desk-spec
  "A spec that nests badge, whose code breaks its :out promise.  What
  this spec says of hand-over holds over badge's interface, but rests on
  it, so badge's failing check fails this one too."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.badge-desk
  {:in  {:guest {:id Int, :name String}}
   :out {:handed {:label String}, :turned-away {:reason Keyword}}
   :test false})

(graph
  writ.spec-demo.badge {:printed hand-over, :refused :turned-away}
  hand-over            {:handed :handed})
