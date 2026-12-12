(ns writ.spec-demo.ballot-keys-inv-spec
  "quint's ballot.qnt by induction: counted, strengthened by the keys of
  votes being the participants, is inductive.  Votes are keyed by
  participant names here, so the generator meets that strengthening
  often enough to test it."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.ballot :as ballot]))

(spec writ.spec-demo.ballot
  "Each participant votes once."
  {:in {} :out {}})

(graph
  init   {:ready system}
  system {:vote system})

(refine Participant (Or "alice" "bob" "carol"))

(ann system [{:votes (Map Participant Int), :count Int} -> Any])

(on system
  {:vote {:with {p (fn [s] (set (keys (:votes s))))}
          :when (fn [s {:keys [p]}] (ballot/can-vote? s p))
          :by   (fn [s {:keys [p]}] (ballot/vote s p))}})

(defn keys-are-participants [s] (= ballot/participants (set (keys (:votes s)))))

(invariant keys-ok {system (fn [s] (keys-are-participants s))})
(invariant counted {system (fn [s] (ballot/counted? s))} :by [keys-ok])
