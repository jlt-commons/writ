(ns writ.spec-demo.quint-lottery-spec
  "quint's examples/solidity/icse23-fig7/lottery.qnt, module lotteryMempool: step submits
  one of the six transactions or commits one from the mempool.  Its three tests,
  buyDrawTest, buyFailureTest and lotteryMultiBuyTest, run by writ.run; the last reaches
  the observation buyInDrawing, the paper's atomicity violation: bob front-runs the draw
  with a multiBuy of the winning id.  The tests submit amounts of 1000 and 2000, outside
  the step's AMOUNTS (0 to 10), calling submit directly; here every submit draws an amount
  from 0 to MAX_UINT, and the ids from IDS."
  (:require [writ.spec :refer [spec graph on]]
            [writ.spec-demo.quint-lottery :as l]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.quint-lottery
  "A lottery behind a mempool."
  {:in {:sender (Or "alice" "bob" "eve")} :out {}})

(def addrs #{"alice" "bob" "eve"})
(def ids (nd/interval 1 5))
(def amounts (nd/interval 0 (dec (reduce * (repeat 256 2N)))))

(graph
  init    {:ready mempool}
  mempool {:submit-reset mempool, :submit-enter-drawing-phase mempool, :submit-claim-reward mempool,
           :submit-draw mempool, :submit-buy mempool, :submit-multi-buy mempool, :commit mempool})

(on mempool
  {:submit-reset               {:with {sender addrs}
                                :by (fn [s {:keys [sender]}] (l/submit s (l/tx "reset" sender)))}
   :submit-enter-drawing-phase {:with {sender addrs}
                                :by (fn [s {:keys [sender]}] (l/submit s (l/tx "enterDrawingPhase" sender)))}
   :submit-claim-reward        {:with {sender addrs}
                                :by (fn [s {:keys [sender]}] (l/submit s (l/tx "claimReward" sender)))}
   :submit-draw                {:with {sender addrs id ids}
                                :by (fn [s {:keys [sender id]}] (l/submit s (l/tx "draw" sender :id id)))}
   :submit-buy                 {:with {sender addrs id ids amount amounts}
                                :by (fn [s {:keys [sender id amount]}] (l/submit s (l/tx "buy" sender :id id :amount amount)))}
   :submit-multi-buy           {:with {sender addrs
                                       id-map (nd/maps-of (nd/interval 0 3) ids)
                                       amount-map (nd/maps-of (nd/interval 0 3) amounts)
                                       n-tickets (nd/interval 0 3)}
                                :by (fn [s {:keys [sender id-map amount-map n-tickets]}]
                                      (l/submit s (l/tx "multiBuy" sender :ids (l/map-to-list id-map n-tickets)
                                                        :amounts (l/map-to-list amount-map n-tickets))))}
   :commit                     {:with {t (fn [s] (:mempool s))}
                                :by (fn [s {:keys [t]}] (l/commit s t))}})

(defn buy-in-drawing?
  "the observation buyInDrawing."
  [s]
  (let [owner (get-in s [:lottery :owner])
        winning (set (keep #(when (and (= "draw" (:kind %)) (= owner (:sender %))) (:id %)) (:mempool s)))
        last-tx (:last-tx s)]
    (boolean (and (get-in s [:lottery :drawing-phase])
                  (seq winning)
                  (= "success" (:status last-tx))
                  (contains? #{"buy" "multiBuy"} (:kind last-tx))
                  (some winning (:ids last-tx))))))
