(ns writ.spec-demo.mirror-mc-spec
  "The mirrors model checked through their race: an `any` goes on from
  whichever mirror answers first, so the search takes each as the winner."
  (:require [writ.spec :refer [spec graph invariant model-check]]))

(spec writ.spec-demo.mirror
  {:in  {:path (Or -1 2 3 200)}
   :out {:served {:body String}
         :failed {:error Keyword}}})

(graph
  ask      {:ok (any mirror-a mirror-b), :bad :failed}
  mirror-a {:found :served, :missing :failed}
  mirror-b {:found :served, :missing :failed})

(invariant asked {mirror-a (fn [s] (pos? (:path s)))
                  mirror-b (fn [s] (pos? (:path s)))
                  :served (fn [r] (string? (:body r)))})

(model-check {})
