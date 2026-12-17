(ns writ.spec-demo.mirror-inv-broken-spec
  "The mirrors with an invariant at mirror-b a run breaks: a path of 50 or
  more reaches it.  The run shown is the one in which mirror-b answers."
  (:require [writ.spec :refer [spec graph invariant]]))

(spec writ.spec-demo.mirror
  {:in  {:path Int}
   :out {:served {:body String}
         :failed {:error Keyword}}})

(graph
  ask      {:ok (any mirror-a mirror-b), :bad :failed}
  mirror-a {:found :served, :missing :failed}
  mirror-b {:found :served, :missing :failed})

(invariant short-path {mirror-b (fn [s] (< (:path s) 50))})
