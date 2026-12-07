(ns writ.spec-demo.door-ajar
  "A close that leaves the door open.")

(defn open-door [d]
  (case (first d)
    :Shut [:Opened (inc (second d))]
    d))

(defn close-door [d]
  (case (first d)
    :Opened d
    d))
