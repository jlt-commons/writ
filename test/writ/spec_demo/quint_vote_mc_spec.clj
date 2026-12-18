(ns writ.spec-demo.quint-vote-mc-spec
  "quint's examples/cosmwasm/zero-to-hero/vote.qnt, module state, with two users, one
  poll id, one question and two options: so small, its reachable states are all searched.
  alwaysAdmin holds in each; the observations ballotsMismatchPolls and someBallotNegative,
  the contract's bugs, are reached: a poll created again over one with ballots keeps the
  ballots, and a vote then takes back one the new poll never counted."
  (:require [writ.spec :refer [spec graph on invariant ann refine model-check]]
            [writ.spec-demo.quint-vote :as v]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.quint-vote
  "A CosmWasm voting contract."
  {:in {} :out {}})

(refine Poll {:creator String :question String :options (Vec (Tuple String Int))})

(graph
  init     {:ready contract}
  contract {:exec-create-poll contract, :exec-vote contract})

(ann contract [{:config {:admin String} :polls (Map String Poll)
                :ballots (Map (Tuple String String) {:option String})} -> Any])

(on contract {:with {sender #{"alice" "bob"} poll-id #{"p1"}}}
  {:exec-create-poll {:with {question #{"q1"} opts (nd/powerset #{"o1" "o2"})}
                      :when (fn [s {:keys [sender poll-id question opts]}] (v/can-create-poll? s sender poll-id question opts))
                      :by   (fn [s {:keys [sender poll-id question opts]}] (v/create-poll s sender poll-id question opts))}
   :exec-vote        {:with {option #{"o1" "o2"}}
                      :when (fn [s {:keys [sender poll-id option]}] (v/can-vote? s sender poll-id option))
                      :by   (fn [s {:keys [sender poll-id option]}] (v/vote s sender poll-id option))}})

(invariant always-admin {contract (fn [s] (not= v/none (get-in s [:config :admin])))})

(defn ballots-mismatch-polls?
  "the observation ballotsMismatchPolls: some poll counts an option other than its ballots
  do."
  [s]
  (not (every? (fn [[poll-id poll]]
                 (let [summed (frequencies (keep (fn [[[_ pid] b]] (when (= pid poll-id) (:option b))) (:ballots s)))]
                   (every? (fn [[k n]] (or (not (pos? n)) (= n (get summed k)))) (:options poll))))
               (:polls s))))

(defn some-ballot-negative?
  "the observation someBallotNegative."
  [s]
  (boolean (some (fn [poll] (some (fn [[_ n]] (neg? n)) (:options poll))) (vals (:polls s)))))

(model-check {})
