(ns writ.spec-demo.quint-lightclient-failure-spec
  "quint's examples/cosmos/lightclient/Lightclient.qnt at Lightclient_4_3_correct, as
  quint-lightclient-spec draws it: the invariant candidates a run ending in failure breaks.
  NeverFinish, NeverFinishNegative (the .qnt: false), CorrectPrimaryAndTimeliness,
  SuccessOnCorrectPrimaryAndChainOfTrustLocal and Global, PrecisionInv and
  PrecisionBuggyInv (Apalache: violated) and NeverFinishNegativeWhenTrusted (the .qnt
  says it holds with a correct primary; it is violated here, as PrecisionInv is): the
  local clock, up to 3 ahead, no longer trusts block 1 when it fetches block 3, and the
  client fails while refClock still trusts block 1."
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

(invariant never-finish {system lc/never-finish?})
(invariant never-finish-negative {system lc/never-finish-negative?})
(invariant never-finish-negative-when-trusted {system lc/never-finish-negative-when-trusted?})
(invariant correct-primary-and-timeliness {system lc/correct-primary-and-timeliness?})
(invariant success-on-correct-primary-and-chain-of-trust-local {system lc/success-on-correct-primary-and-chain-of-trust-local?})
(invariant success-on-correct-primary-and-chain-of-trust-global {system lc/success-on-correct-primary-and-chain-of-trust-global?})
(invariant precision {system lc/precision-inv?})
(invariant precision-buggy {system lc/precision-buggy-inv?})

(model-check {})
