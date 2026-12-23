(ns writ.spec-demo.quint-lightclient-spec
  "quint's examples/cosmos/lightclient/Lightclient.qnt at Lightclient_4_3_correct, which
  quint's CI verifies with --init=Init --step=Next: its 19 invariant candidates, model
  checked.  The verdicts are those of the Apalache runs the TLA+ original's directory
  records for MC4_3_correct (cometbft spec/light-client/verification, 002bmc-apalache-ok.csv
  and 003bmc-apalache-error.csv), and of the .qnt's comments for the four NeverFinish*
  ones.  NeverFinishNegativeWhenTrusted, which the .qnt says holds with a correct primary,
  is violated at this instance: the local clock runs up to 3 ahead of refClock and trusts
  10 less, so block 1 fails locally while refClock still trusts it (PrecisionInv's
  counterexample, which Apalache finds).

  Init is taken in two moves, the blockchain and then the clocks.  Where the .qnt draws
  from Int and Nat and from every chain InitToHeight allows, this draws from finite sets
  that reach the same properties' values (writ.spec-demo.quint-lightclient's notes):
  - the clocks: `clocks`, one per truth vector of the spec's clock comparisons, the least
    refClock with it;
  - the chains: block 2 at times 5, 9, 14 and 1380, with each of the 7 validator shapes;
    block 3 and 4 at the least times allowed, Faulty {}.
  quint-lightclient-test checks that block 2 at every time from 2 to 1400 reaches no
  abstract state these do not (WRIT_SLOW for all 1399; the 39 classes otherwise), and that
  states alike in what the properties read give each property one value.
  VerifyToTargetLoop's current, oneOf(LightBlocks) constrained by FetchLightBlockInto, is
  the one block a correct primary allows, the chain's copy."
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

(invariant target-height-on-success {system lc/target-height-on-success-inv?})
(invariant correctness {system lc/correctness-inv?})
(invariant no-trust-on-faulty-block {system lc/no-trust-on-faulty-block-inv?})
(invariant stored-headers-are-verified-or-not-trusted {system lc/stored-headers-are-verified-or-not-trusted-inv?})
(invariant proof-of-chain-of-trust {system lc/proof-of-chain-of-trust-inv?})
(invariant no-failed-blocks-on-success {system lc/no-failed-blocks-on-success-inv?})
(invariant complexity {system lc/complexity?})
(invariant api-post {system lc/api-post-inv?})

(model-check {})
