(ns writ.spec-demo.signup-runs-slip-spec
  "Properties over the runs of signup that the values break, one of each
  pattern: each law fails with the run that breaks it."
  (:require [writ.spec :refer [spec graph never always once before after leads-to]]))

(spec writ.spec-demo.signup
  "Sign a user up from an HTTP request."
  {:in  {:request {:user-id Int, :token String}}
   :out {:done Any, :error {:error Keyword}}
   :test false})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})

(never (fetch-profile (fn [s] (= 3 (:user-id s)))))
(always (fn [s] (pos? (:user-id s))) (after :parse-request/ok))
(once (:fetch-profile/found (fn [v] (= "Ada" (-> v :profile :name)))) (after (fetch-profile (fn [s] (contains? #{1 2} (:user-id s))))))
(before (validate-session (fn [s] (= 1 (:user-id s)))) fetch-profile)
(after (validate-session (fn [s] (pos? (:user-id s)))) :done)
(leads-to (fetch-profile (fn [s] (pos? (:user-id s)))) :done)
