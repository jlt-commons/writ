(ns writ.spec-demo.signup-runs-spec
  "Properties over the runs of signup, one of each pattern.  The graph
  alone keeps some; the values flowing decide the rest, as laws composed
  from :in."
  (:require [writ.spec :refer [spec graph never always once before after leads-to]]))

(spec writ.spec-demo.signup
  "Sign a user up from an HTTP request."
  {:in  {:request {:user-id Int, :token String}}
   :out {:done  {:profile {:id Int, :email String, :name String}}
         :error {:error Keyword}}})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})

;; kept by the graph
(before validate-session fetch-profile)
(never :error (after :fetch-profile/found))
(leads-to parse-request (or :done :error))

;; decided by the values
(never (fetch-profile (fn [s] (neg? (:user-id s)))))
(always (fn [s] (map? s)) (after :parse-request/ok))
(once :fetch-profile/found (after (validate-session (fn [s] (and (= 2 (:user-id s)) (seq (:token s)))))))
(before (validate-session (fn [s] (seq (:token s)))) fetch-profile (after parse-request))
(after (fetch-profile (fn [s] (= 1 (:user-id s)))) :done)
(leads-to (fetch-profile (fn [s] (= 2 (:user-id s)))) :done)
