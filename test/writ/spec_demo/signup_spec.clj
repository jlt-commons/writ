(ns writ.spec-demo.signup-spec
  "A behaviour spec that says more about its steps than their outcomes:
  what fetch-profile guarantees, when validate-session may authorize,
  what fetch-profile may change, and what holds entering it."
  (:require [writ.spec :refer [spec graph ensures when changes at]]))

(spec writ.spec-demo.signup
  "Sign a user up from an HTTP request."
  {:in  {:request {:user-id Int, :token String}}
   :out {:done  {:profile {:id Int, :email String, :name String}}
         :error {:error Keyword}}})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})

;; on :found, the profile is the requesting user's
(ensures fetch-profile {:found (fn [s s'] (= (:user-id s) (-> s' :profile :id)))})

;; a session is authorized only when it has a token
(when validate-session {:authorized (fn [s] (seq (:token s)))})

;; finding a profile adds it, and changes nothing else
(changes fetch-profile {:found [:profile]})

;; no request with a negative user id gets as far as the lookup
(at fetch-profile (fn [s] (not (neg? (:user-id s)))))
