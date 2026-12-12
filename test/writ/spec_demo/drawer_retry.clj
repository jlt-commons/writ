(ns writ.spec-demo.drawer-retry
  "A drawer that jams: `start` gives it three tries, and `poll` goes
  round, passing its input on as it was, until the tries run out.  The
  input comes round the same, but the tries do not.")

(def ^:private tries (atom 0))

(defn- start [o] (reset! tries 3) [:ok o])

(defn- poll [o]
  (if (pos? @tries)
    (do (swap! tries dec) [:again o])
    [:ok o]))
