(ns writ.spec-demo.quint-votes
  "A set of prevote records and one action, conj of a record into it: the smallest
  transition over quint Tendermint's message-set state (writ-c7d.171).")

(defn prevote
  "p prevotes v in round 0."
  [s p v]
  (update s :prevotes conj {:src p :round 0 :id v}))

(defn round-0? [s] (every? #(= 0 (:round %)) (:prevotes s)))

(defn- init [_] [:ready {:prevotes #{}}])
