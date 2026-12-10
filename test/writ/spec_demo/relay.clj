(ns writ.spec-demo.relay
  "Routing a message to a queue.  The queue's tag is looked up, not
  written, so it cannot be read from the code.")

(def ^:private queues {1 :urgent, 2 :urgent})

(defn classify [msg]
  [(get queues (:priority msg) :normal) msg])

(defn deliver [msg]
  [:sent {:id (:id msg)}])
