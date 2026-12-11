(ns writ.spec-demo.mirror-spec
  "`any` races two steps; the run goes on from the first to finish, by
  its own edges."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.mirror
  "Serve a file from the first mirror to answer."
  {:in  {:path Int}
   :out {:served {:body String}
         :failed {:error Keyword}}})

(graph
  ask      {:ok (any mirror-a mirror-b), :bad :failed}
  mirror-a {:found :served, :missing :failed}
  mirror-b {:found :served, :missing :failed})
