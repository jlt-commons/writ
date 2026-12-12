(ns writ.spec-demo.ev-dynamic-driver
  "Drivers of ev-dynamic's first step that never name it in a call: one resolves it by its
  quoted name, one builds the name at run time.")

(defn go
  "Starts the counter through the var resolve finds."
  [x]
  ((resolve 'writ.spec-demo.ev-dynamic/start) x))

(defn by-name
  "Calls the fn of ev-dynamic named s."
  [s x]
  ((requiring-resolve (symbol "writ.spec-demo.ev-dynamic" s)) x))
