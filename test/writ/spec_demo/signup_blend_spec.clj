(ns writ.spec-demo.signup-blend-spec
  "signup-blend against `changes`: writ cannot read fetch-profile's frame
  from its code, a merge of a record it builds elsewhere, so the cap is
  held by its law alone, which finds the token changed."
  (:require [writ.spec :refer [spec graph changes]]))

(spec writ.spec-demo.signup-blend
  "Sign a user up from an HTTP request."
  {:in  {:request {:user-id Int, :token String}}
   :out {:done Any, :error {:error Keyword}}})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})

(changes fetch-profile {:found [:profile]})
