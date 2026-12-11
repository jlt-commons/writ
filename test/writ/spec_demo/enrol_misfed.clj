(ns writ.spec-demo.enrol-misfed
  "Enrolling through the onboarding spec, fed wrong: `intake` renames the
  request before onboarding, whose :in takes :request, and `greet` reads
  an :account that onboarding's :done never carries.")

(defn intake [{:keys [request]}]
  [:ok {:req request}])

(defn greet [{:keys [account profile]}]
  (if account
    [:greeted {:email (:email profile)}]
    [:greeted {:email "nobody"}]))
