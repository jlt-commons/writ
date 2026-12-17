(ns writ.spec-demo.ticker-forever
  "A counter the environment ticks up for ever: its states never run out.")

(defn- start [x] [:ok (assoc x :n 0)])
