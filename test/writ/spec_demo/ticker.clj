(ns writ.spec-demo.ticker
  "A counter the environment ticks up to three, then nothing moves it.")

(defn- start [x] [:ok (assoc x :n 0)])
