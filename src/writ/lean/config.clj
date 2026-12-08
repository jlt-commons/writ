(ns writ.lean.config
  "Limits of the meta layer: reduction depth and the bounds of instance
  synthesis.

  Ported from Ansatz's src/ansatz/config.clj (Apache 2.0).  See NOTICE.")

(def ^:dynamic *default-fuel*
  "Step budget of a kernel check started by the meta layer."
  20000000)

(def ^:dynamic *max-whnf-depth*
  "Maximum nesting of the meta layer's whnf."
  512)

(def ^:dynamic *synth-max-result-size*
  "Lean's synthInstance.maxSize: the most instances an answer may use
  (answers of this size or more are dropped)."
  128)

(def ^:dynamic *synth-max-steps*
  "The resource bound of one instance-synthesis problem, in generate and
  resume steps of the tabled resolution (Ansatz's counterpart of Lean's
  synthInstance.maxHeartbeats).  Exceeding it is an error, as in Lean."
  10000)
