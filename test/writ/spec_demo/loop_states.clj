(ns writ.spec-demo.loop-states
  "A loop that switches on a state keyword, counting the trips it spends
  busy.")

(defn busy-trips [n]
  (loop [i n state :idle k 0]
    (if (pos? i)
      (case state
        :idle (recur (dec i) :busy k)
        :busy (recur (dec i) :idle (inc k)))
      k)))
