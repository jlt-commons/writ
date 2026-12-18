(ns writ.spec-demo.quint-vote
  "quint's examples/cosmwasm/zero-to-hero/vote.qnt (Apache-2.0, Copyright 2023 Informal
  Systems), the CosmWasm Zero to Hero voting contract.  A contract state is {:config
  {:admin addr} :polls {poll-id {:creator :question :options [[name count] ..]}} :ballots
  {[addr poll-id] {:option name}}}; execute_* return {:error :cs}, error \"\" when it
  succeeds.")

(def none
  "None, the address that is no address."
  "")

(defn- instantiate
  "instantiate."
  [cs info msg]
  (assoc cs :config {:admin (if (not= none (:admin msg)) (:admin msg) (:sender info))}))

(defn- execute-create-poll
  "execute_create_poll: a poll of at most 10 options, each counted 0, put in place of any
  poll of the same id."
  [cs info poll-id question options]
  (if (> (count options) 10)
    {:cs cs :error "TooManyOptions"}
    {:cs (assoc-in cs [:polls poll-id] {:creator (:sender info) :question question
                                        :options (mapv (fn [o] [o 0]) options)})
     :error ""}))

(defn- execute-vote
  "execute_vote: a ballot for vote, taking back the sender's ballot before, if any."
  [cs info poll-id vote]
  (if-not (contains? (:polls cs) poll-id)
    {:cs cs :error "Unauthorized"}
    (let [poll (get-in cs [:polls poll-id])
          k [(:sender info) poll-id]
          [options ballots]
          (if-not (contains? (:ballots cs) k)
            [(:options poll) (assoc (:ballots cs) k {:option vote})]
            (let [old (get-in cs [:ballots k :option])]
              [(mapv (fn [[n c]] (if (= n old) [n (dec c)] [n c])) (:options poll))
               (assoc (:ballots cs) k {:option vote})]))]
      (if (not-any? (fn [[n _]] (= n vote)) options)
        {:cs cs :error "Unauthorized"}
        {:cs (assoc cs :ballots ballots
                    :polls (assoc (:polls cs) poll-id
                                  (assoc poll :options (mapv (fn [[n c]] (if (= n vote) [n (inc c)] [n c])) options))))
         :error ""}))))

(defn- query-all-polls
  "query_all_polls."
  [cs]
  {:polls (vec (vals (:polls cs)))})

(defn- query-poll
  "query_poll."
  [cs poll-id]
  {:poll (if (contains? (:polls cs) poll-id) [(get-in cs [:polls poll-id])] [])})

(defn- query-vote
  "query_vote."
  [cs address poll-id]
  {:vote (if (contains? (:ballots cs) [address poll-id]) [(get-in cs [:ballots [address poll-id]])] [])})

(def admin "admin")

(defn- init
  "module state's `init`: the admin instantiates the contract."
  [_]
  [:ready (instantiate {:config {:admin none} :polls {} :ballots {}} {:sender admin} {:admin admin})])

(defn can-create-poll? [cs sender poll-id question options]
  (= "" (:error (execute-create-poll cs {:sender sender} poll-id question (vec (sort options))))))

(defn create-poll
  "exec_create_poll, the options a set listed in order, as quint folds it."
  [cs sender poll-id question options]
  (:cs (execute-create-poll cs {:sender sender} poll-id question (vec (sort options)))))

(defn can-vote? [cs sender poll-id option]
  (= "" (:error (execute-vote cs {:sender sender} poll-id option))))

(defn vote
  "exec_vote."
  [cs sender poll-id option]
  (:cs (execute-vote cs {:sender sender} poll-id option)))
