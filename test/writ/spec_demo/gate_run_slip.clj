(ns writ.spec-demo.gate-run-slip
  "gate-run with a turn that lets an unlocked gate with no pushes yet stop
  at once, an edge the graph does not have.")

(defn turn [{:keys [phase coins pushes] :as s}]
  (cond
    (and (= :locked phase) (pos? coins)) (assoc s :phase :unlocked :coins (dec coins))
    (and (= :unlocked phase) (zero? pushes)) (assoc s :phase :done)
    (= :unlocked phase) (assoc s :phase :locked :pushes (inc pushes))
    :else (assoc s :phase :done)))
