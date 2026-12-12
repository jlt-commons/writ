(ns writ.spec-demo.ballot-inv-spec
  "quint's ballot.qnt by induction, `nondet p = votes.keys().oneOf()` a
  :with drawn from the state.  counted alone is not inductive: from a
  state whose votes hold a key that is no participant, a vote there
  counts with no participant voted (the point of integration-tests/
  veil.md: quint does not see p is a participant).  ballot-keys-inv-spec
  strengthens it."
  (:require [writ.spec :refer [spec graph on invariant ann]]
            [writ.spec-demo.ballot :as ballot]))

(spec writ.spec-demo.ballot
  "Each participant votes once."
  {:in {} :out {}})

(graph
  init   {:ready system}
  system {:vote system})

(ann system [{:votes (Map String Int), :count Int} -> Any])

(on system
  {:vote {:with {p (fn [s] (set (keys (:votes s))))}
          :when (fn [s {:keys [p]}] (ballot/can-vote? s p))
          :by   (fn [s {:keys [p]}] (ballot/vote s p))}})

(invariant counted {system (fn [s] (ballot/counted? s))})
