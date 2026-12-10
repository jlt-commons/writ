(ns writ.spec-demo.enrol
  "Enrolling a signed-up user on a course that Bob has already filled.")

(defn seat [{:keys [profile]}]
  (if (= "Bob" (:name profile))
    [:full {:reason :full}]
    [:seated {:email (:email profile)}]))
