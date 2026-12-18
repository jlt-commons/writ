(ns writ.spec-demo.quint-lottery
  "quint's examples/solidity/icse23-fig7/lottery.qnt (Apache-2.0, Copyright 2023 Informal
  Systems), the lottery of Fig. 7 of Zhang et al., \"Demystifying Exploitable Bugs in Smart
  Contracts\" (ICSE'23), behind a mempool (module lotteryMempool).  A lottery is {:tickets
  {addr {id amount}} :winning-id :drawing-phase :owner}; a method returns [error state],
  error \"\" when it succeeds.  The state is {:lottery :mempool #{tx} :last-tx tx}.")

(defn- new-lottery
  "newLottery."
  [sender]
  {:tickets {} :winning-id 0 :drawing-phase false :owner sender})

(defn- only-owner [state addr] (if (= addr (:owner state)) "" "must be the owner"))

(defn- first-error
  "require/andRequire: the message of the first condition that fails, else \"\"."
  [& cond-msgs]
  (or (some (fn [[c msg]] (when-not c msg)) (partition 2 cond-msgs)) ""))

(defn- reset [state sender]
  (let [err (only-owner state sender)]
    (if (not= "" err) [err state] ["" (new-lottery (:owner state))])))

(defn- buy [state sender id amount]
  (let [err (first-error (= 0 (:winning-id state)) "already drawn"
                         (not (:drawing-phase state)) "drawing")]
    (if (not= "" err)
      [err state]
      (let [mine (get-in state [:tickets sender] {})]
        ["" (assoc-in state [:tickets sender] (assoc mine id (get mine id amount)))]))))

(defn- enter-drawing-phase [state sender]
  (let [err (only-owner state sender)]
    (if (not= "" err) [err state] ["" (assoc state :drawing-phase true)])))

(defn- draw [state _sender id]
  (let [err (first-error (= 0 (:winning-id state)) "already drawn"
                         (:drawing-phase state) "not drawing"
                         (not= id 0) "invalid winning number")]
    (if (not= "" err) [err state] ["" (assoc state :winning-id id)])))

(defn- claim-reward [state _sender]
  (if (= 0 (:winning-id state)) ["not drawn" state] ["" state]))

(defn- multi-buy
  "multiBuy: unlike buy, it does not check the drawing phase."
  [state sender ids amounts]
  (if (not= 0 (:winning-id state))
    ["already drawn" state]
    (let [mine (get-in state [:tickets sender] {})
          top-up (fn [id] (reduce + 0 (keep-indexed (fn [i x] (when (= x id) (nth amounts i))) ids)))]
      ["" (assoc-in state [:tickets sender]
                    (into {} (for [id (into (set (keys mine)) ids)] [id (+ (get mine id 0) (top-up id))])))])))

(def none-tx
  "NoneTx."
  {:kind "none" :status "none" :sender "" :id 0 :amount 0 :ids [] :amounts []})

(defn tx
  "ResetTx, BuyTx, EnterDrawingPhaseTx, DrawTx, ClaimRewardTx and MultiBuyTx: a pending tx
  of kind with the fields given."
  [kind sender & {:as fields}]
  (merge none-tx {:kind kind :status "pending" :sender sender} fields))

(defn- init
  "lotteryMempool's `init`: the owner drawn (the input)."
  [{:keys [sender]}]
  [:ready {:lottery (new-lottery sender) :mempool #{} :last-tx none-tx}])

(defn submit
  "submit: tx joins the mempool."
  [s t]
  (assoc s :mempool (conj (:mempool s) t) :last-tx t))

(defn- apply-tx [l t]
  (case (:kind t)
    "reset" (reset l (:sender t))
    "buy" (buy l (:sender t) (:id t) (:amount t))
    "enterDrawingPhase" (enter-drawing-phase l (:sender t))
    "draw" (draw l (:sender t) (:id t))
    "claimReward" (claim-reward l (:sender t))
    "multiBuy" (multi-buy l (:sender t) (:ids t) (:amounts t))))

(defn commit
  "commit: t leaves the mempool and runs; last-tx keeps its status, the error or
  \"success\"."
  [s t]
  (let [[err l] (apply-tx (:lottery s) t)]
    {:lottery l :mempool (disj (:mempool s) t) :last-tx (assoc t :status (if (not= "" err) err "success"))}))

(defn map-to-list
  "mapToList: the first n values of m, a map from 0, 1, ..."
  [m n]
  (mapv #(get m %) (range n)))
