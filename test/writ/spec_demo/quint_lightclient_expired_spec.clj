(ns writ.spec-demo.quint-lightclient-expired-spec
  "quint's examples/cosmos/lightclient/Lightclient.qnt at Lightclient_4_3_correct, as
  quint-lightclient-spec draws it: PositiveBeforeTrustedHeaderExpires, which the .qnt
  expects violated and Apalache finds so: the client succeeds and refClock then passes
  block 1's trusting period."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.quint-lightclient :as lc]))

(spec writ.spec-demo.quint-lightclient
  "The light client verifying to block 3 from block 1 against a correct primary."
  {:in {} :out {}})

(graph
  init   {:ready start}
  start  {:init-chain chosen}
  chosen {:init-clocks system}
  system {:next system, :done system})

(on start
  {:init-chain {:with {b (set (for [t2 lc/block-2-times v lc/validators]
                                {:blockchain (lc/blockchain t2 v) :faulty #{}}))}
                :by   (fn [_ {:keys [b]}] b)}})

(on chosen
  {:init-clocks {:with {c (fn [s] (lc/clocks (:blockchain s) (:time ((:blockchain s) lc/ultimate-height))))}
                 :by   (fn [s {:keys [c]}] (lc/lc-init (assoc s :ref-clock (:r c)) (:l c)))}})

(on system {:with {c (fn [s] (lc/clocks (:blockchain s) (:ref-clock s)))}}
  {:next {:with {nh lc/lc-heights}
          :when (fn [s {:keys [nh c]}] (some? (lc/next-state s nh c)))
          :by   (fn [s {:keys [nh c]}] (lc/next-state s nh c))}
   :done {:when (fn [s {:keys [c]}] (some? (lc/done-state s c)))
          :by   (fn [s {:keys [c]}] (lc/done-state s c))}})

(invariant positive-before-trusted-header-expires {system lc/positive-before-trusted-header-expires?})

(model-check {})
