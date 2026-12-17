(ns writ.lean.clj-model.reasons
  "Why a law is not kernel-checked: the reasons writ.lean.clj-model.laws gives, each with the
   phrase the check's report shows for it (writ.spec.report). Data only, so the report reads
   it without loading the kernel route.")

(def reasons
  "reason → what it means, as the report says it."
  {:unsupported-type "a type the model has no codec for"
   :unsupported-form "a form the translator refuses"
   :script-failed "the model's script did not prove it"
   :open-record "a record type is open, and the proof did not show it whatever other keys a record holds"
   :budget "out of heartbeats: the budget, counted, ran out"
   :timeout "stopped by the wall-clock safety stop"
   :out-of-scope "a kind of law not taken to the kernel"
   :axioms "an axiom beyond propext, Quot.sound and Classical.choice"
   :throws "it uses throws?, and the script proved it neither throws-free nor in throw mode"
   :not-proved "only tested by writ, and only proved laws were asked for"
   :not-attempted "neither proved nor tested by writ"
   :error "an error: the route failed, or a source file did not read"})
