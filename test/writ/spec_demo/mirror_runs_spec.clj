(ns writ.spec-demo.mirror-runs-spec
  "Patterns over the runs of a race: each holds whichever step any
  starts finishes first, and in every order the steps it starts may be
  started in."
  (:require [writ.spec :refer [spec graph never once]]))

(spec writ.spec-demo.mirror
  "Serve a file from the first mirror to answer."
  {:in  {:path Int}
   :out {:served {:body String}
         :failed {:error Keyword}}})

(graph
  ask      {:ok (any mirror-a mirror-b), :bad :failed}
  mirror-a {:found :served, :missing :failed}
  mirror-b {:found :served, :missing :failed})

;; no mirror is asked for a path below 1
(never (mirror-b (fn [s] (< (:path s) 1))))
;; a run that is served was served a body
(once (:served (fn [v] (string? (:body v)))) (after :mirror-a/found))
