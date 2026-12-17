(ns writ.spec-demo.tip-jar
  "A tip jar: each tip is counted at once, in an atom, and added to the jar's sum by an
  agent, later, on the agent's thread.  Between a tip and its action running, the count is
  ahead of the jar.")

(def total
  "Every tip taken, counted at once."
  (atom 0))

(def jar
  "The jar's sum, which an agent adds each tip to, in the order they came."
  (agent 0))

(defn start [_] [:ready nil])

(defn open? [] (< @total 3))

(defn tip
  "Take a tip of n: count it now, and send the jar the sum to add."
  [v n]
  (swap! total + n)
  (send jar + n)
  v)
