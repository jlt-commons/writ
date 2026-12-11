(ns writ.spec-demo.gate-run
  "A coin gate as one step fn over its state, with no fn per step: `turn`
  takes the gate one step on; a caller turns it until it is done.")

(defn turn [{:keys [phase coins] :as s}]
  (cond
    (and (= :locked phase) (pos? coins)) (assoc s :phase :unlocked :coins (dec coins))
    (= :unlocked phase) (assoc s :phase :locked :pushes (inc (:pushes s)))
    :else (assoc s :phase :done)))
