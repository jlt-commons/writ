(ns writ.spec-demo.signup-runs-broken-spec
  "Properties over the runs of signup that the graph itself breaks: a
  static error names the run, whatever the values."
  (:require [writ.spec :refer [spec graph never once]]))

(spec writ.spec-demo.signup
  {:in  {:request {:user-id Int, :token String}}
   :out {:done Any, :error Any}
   :test false})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})

(never :error (after :validate-session/authorized))
(once fetch-profile)
