(ns writ.spec-demo.badge-spec
  "A behaviour spec whose code breaks the promise its :out makes: a
  badge's number is a string."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.badge
  "Find the guest a badge is for."
  {:in  {:guest {:id Int, :name String}}
   :out {:printed {:name String, :number String}
         :refused {:reason Keyword}}
   :test false})

(graph
  lookup {:found :printed, :unknown :refused})
