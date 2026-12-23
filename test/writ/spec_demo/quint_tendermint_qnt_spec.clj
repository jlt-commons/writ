(ns writ.spec-demo.quint-tendermint-qnt-spec
  "quint's examples/cosmos/tendermint/Tendermint.qnt as written, every var kept and every
  nondet drawn from the set the .qnt draws it from, powersets and all: what a run given to
  writ.run is checked against.  Too wide to search (the evidence draws are powersets of the
  messages of a round); quint-tendermint-spec searches its projection.  Init draws the
  instance too: TendermintModels' n4_f1, n4_f2 and n5_f2, and n5_f2 with the TLA+
  original's evidence updates."
  (:require [writ.spec :refer [spec graph]]
            [writ.spec-demo.quint-tendermint :as t]))

(spec writ.spec-demo.quint-tendermint-qnt
  "One-shot Tendermint consensus, every var and draw as the .qnt has them."
  {:in {} :out {}})

(graph
  init   {:ready start}
  start  {:init system}
  system {:insert-proposal system, :upon-proposal-in-propose system,
          :upon-proposal-in-propose-and-prevote system, :upon-quorum-of-prevotes-any system,
          :upon-proposal-in-prevote-or-commit-and-prevote system, :upon-quorum-of-precommits-any system,
          :upon-proposal-in-precommit-no-decision system, :on-timeout-propose system,
          :on-quorum-of-nil-prevotes system, :on-round-catchup system})

(defmacro ^:private qnt-events
  "Init and Next of the .qnt, as the `on` forms of this graph.  Init draws the instance, one
  of `instances`, kept in the state as :instance, then its three sets of faulty messages;
  Next draws p from Corr, then each action's nondets from the sets the .qnt draws them
  from.  The expansion is data, read by writ as the spec's forms."
  []
  (let [t* (fn [f] (symbol "writ.spec-demo.quint-tendermint" (name f)))
        inst '(:instance s)
        ev (fn [f params draws]
             {:with (into {'p (list 'fn '[s] (list :corr inst))} draws)
              :when (list 'fn ['s {:keys (vec (cons 'p params))}]
                          (list 'some? (list* (t* f) inst 's 'p params)))
              :by (list 'fn ['s {:keys (vec (cons 'p params))}] (list* (t* f) inst 's 'p params))})
        at (fn [f] (list 'fn '[s] (list (t* f) inst)))
        valid* (list 'fn '[s] (list :valid-values inst))]
    (list 'do
          (list 'writ.spec/on 'start
                {:init {:with {'instance 'writ.spec-demo.quint-tendermint-qnt-spec/instances
                               'proposals (list 'fn '[_ {:keys [instance]}] (list 'powerset (list (t* 'faulty-proposals) 'instance)))
                               'prevotes (list 'fn '[_ {:keys [instance]}] (list 'powerset (list (t* 'faulty-pres) 'instance)))
                               'precommits (list 'fn '[_ {:keys [instance]}] (list 'powerset (list (t* 'faulty-pres) 'instance)))}
                        :by (list 'fn '[_ {:keys [instance proposals prevotes precommits]}]
                                  (list 'assoc (list (t* 'init-state) 'instance 'proposals 'prevotes 'precommits)
                                        :instance 'instance))}})
          (list 'writ.spec/on 'system
                {:insert-proposal (ev 'insert-proposal '[v] {'v valid*})
                 :upon-proposal-in-propose (ev 'upon-proposal-in-propose '[v] {'v (at 'values)})
                 :upon-proposal-in-propose-and-prevote
                 (ev 'upon-proposal-in-propose-and-prevote '[v vr] {'v (at 'values) 'vr (at 'rounds)})
                 :upon-quorum-of-prevotes-any
                 (ev 'upon-quorum-of-prevotes-any '[evidence]
                     {'evidence (list 'fn '[s {:keys [p]}] (list 'powerset (list (t* 'prevotes-now) 's 'p)))})
                 :upon-proposal-in-prevote-or-commit-and-prevote
                 (ev 'upon-proposal-in-prevote-or-commit-and-prevote '[v vr] {'v valid* 'vr (at 'rounds-or-nil)})
                 :upon-quorum-of-precommits-any
                 (ev 'upon-quorum-of-precommits-any '[evidence]
                     {'evidence (list 'fn '[s {:keys [p]}] (list 'powerset (list (t* 'precommits-now) 's 'p)))})
                 :upon-proposal-in-precommit-no-decision
                 (ev 'upon-proposal-in-precommit-no-decision '[v r vr] {'v valid* 'r (at 'rounds) 'vr (at 'rounds-or-nil)})
                 :on-timeout-propose (ev 'on-timeout-propose [] {})
                 :on-quorum-of-nil-prevotes (ev 'on-quorum-of-nil-prevotes [] {})
                 :on-round-catchup
                 (ev 'on-round-catchup '[r ev-propose ev-prevote ev-precommit]
                     {'r (list 'fn '[s {:keys [p]}] (list (t* 'rounds-above) inst 's 'p))
                      'ev-propose (list 'fn '[s {:keys [r]}] (list 'powerset (list 'get-in 's [:msgs-propose 'r])))
                      'ev-prevote (list 'fn '[s {:keys [r]}] (list 'powerset (list 'get-in 's [:msgs-prevote 'r])))
                      'ev-precommit (list 'fn '[s {:keys [r]}] (list 'powerset (list 'get-in 's [:msgs-precommit 'r])))})}))))

(def instances
  "TendermintModels' three instances, and n5_f2 with the TLA+ original's evidence updates."
  #{t/n4-f1 t/n4-f2 t/n5-f2 t/n5-f2-tla})

(qnt-events)
