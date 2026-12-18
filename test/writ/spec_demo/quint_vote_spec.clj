(ns writ.spec-demo.quint-vote-spec
  "quint's examples/cosmwasm/zero-to-hero/vote.qnt, module state: step draws a sender and
  a poll id, then creates a poll (a question and a set of options drawn) or votes.
  alwaysAdmin holds over every state of its type, by induction.  The observations are in
  quint-vote-mc-spec."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.quint-vote :as v]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.quint-vote
  "A CosmWasm voting contract."
  {:in {} :out {}})

(def user-addrs #{"alice" "bob" "charlie" "eve"})
(def all-addrs (conj user-addrs v/admin))
(def options #{"o1" "o2" "o3"})

(refine Poll {:creator String :question String :options (Vec (Tuple String Int))})

(graph
  init     {:ready contract}
  contract {:exec-create-poll contract, :exec-vote contract})

(ann contract [{:config {:admin String} :polls (Map String Poll)
                :ballots (Map (Tuple String String) {:option String})} -> Any])

(on contract {:with {sender all-addrs poll-id #{"p1" "p2" "p3" "p4"}}}
  {:exec-create-poll {:with {question #{"q1" "q2" "q3" "q4"} opts (nd/powerset options)}
                      :when (fn [s {:keys [sender poll-id question opts]}] (v/can-create-poll? s sender poll-id question opts))
                      :by   (fn [s {:keys [sender poll-id question opts]}] (v/create-poll s sender poll-id question opts))}
   :exec-vote        {:with {option options}
                      :when (fn [s {:keys [sender poll-id option]}] (v/can-vote? s sender poll-id option))
                      :by   (fn [s {:keys [sender poll-id option]}] (v/vote s sender poll-id option))}})

(invariant always-admin {contract (fn [s] (not= v/none (get-in s [:config :admin])))})
