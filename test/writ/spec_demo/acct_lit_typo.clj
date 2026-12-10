(ns writ.spec-demo.acct-lit-typo
  "acct-lit with a misspelled status.")

(defn status [bal]
  (if (neg? bal) :overdrawn :opne))

(defn close [a]
  (assoc a :status :closed))
