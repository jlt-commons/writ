(ns writ.spec-demo.door
  "A door that counts how often it has been opened.")

(defn open-door [d]
  (case (first d)
    :Shut [:Opened (inc (second d))]
    d))

(defn close-door [d]
  (case (first d)
    :Opened [:Shut (second d)]
    d))
