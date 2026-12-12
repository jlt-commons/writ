(ns writ.spec-demo.mirror-inv-spec
  "The mirrors' invariant, through an `any`: each mirror the race starts is
  given a path past the check, and a served file has a body."
  (:require [writ.spec :refer [spec graph invariant]]))

(spec writ.spec-demo.mirror
  {:in  {:path Int}
   :out {:served {:body String}
         :failed {:error Keyword}}})

(graph
  ask      {:ok (any mirror-a mirror-b), :bad :failed}
  mirror-a {:found :served, :missing :failed}
  mirror-b {:found :served, :missing :failed})

(invariant asked {mirror-a (fn [s] (int? (:path s)))
                  mirror-b (fn [s] (int? (:path s)))
                  :served (fn [r] (string? (:body r)))})
