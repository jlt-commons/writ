(ns writ.spec-demo.acct-lit-field
  "acct-lit with a misspelled closed status.")

(defn status [bal]
  (if (neg? bal) :overdrawn :open))

(defn close [a]
  (assoc a :status :clsoed))
