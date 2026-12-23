(ns writ.spec-demo.quint-tendermint-qnt
  "The target of quint-tendermint-qnt-spec, Tendermint.qnt with every var and draw as the
  .qnt has them: its first step.  The actions are writ.spec-demo.quint-tendermint's.")

(defn- init
  "The behaviour spec's first step: ready, to Init."
  [_]
  [:ready {}])
