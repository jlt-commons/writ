(ns writ.spec-demo.acct-lit
  "An account's status, a keyword of two, and closing an open account.")

(defn status [bal]
  (if (neg? bal) :overdrawn :open))

(defn close [a]
  (assoc a :status :closed))
