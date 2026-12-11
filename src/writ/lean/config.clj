(ns writ.lean.config
  "Limits of the meta layer (reduction depth, the bounds of instance
  synthesis) and the switches of the surface elaborator.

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

(def ^:dynamic *deadline*
  "A System/nanoTime past which the meta layer gives up: nil for none. Checked
  (`check-deadline!`) before each tactic and each meta-layer whnf, so a proof
  search over budget ends with an ex-info of :kind :writ.lean/budget. A kernel
  check already started runs to its end."
  nil)

(defn check-deadline!
  "Throw {:kind :writ.lean/budget} when `*deadline*` has passed."
  []
  (when-let [d *deadline*]
    (when (> (System/nanoTime) d)
      (throw (ex-info "the proof's time budget ran out" {:kind :writ.lean/budget})))))

(defn off-the-clock
  "f's value, run with no deadline; the deadline is then moved on by the time f took, so work
  that is not the proof's own (a model's lemmas, made once for every check) is not charged to
  its budget."
  [f]
  (if-let [d *deadline*]
    (let [t0 (System/nanoTime)
          v (binding [*deadline* nil] (f))]
      (set! *deadline* (+ d (- (System/nanoTime) t0)))
      v)
    (f)))

;; --- the surface elaborator ----------------------------------------------------------

(def ^:dynamic *lean-matchers*
  "Retain named, kernel-checked matchers during supported definition elaboration.
  False selects expression-only elaboration with matcher values inlined; all
  match expressions use the same Meta.Match compiler."
  true)

(def ^:dynamic *clj-surface*
  "Clojure surface mode for a/defn bodies: Clojure spellings either keep
  clojure.core's meaning or are refused.  `a/defn ^:lean` binds it false for a
  body written in Lean style; a namespace with `:ansatz/lean` metadata does so
  for every a/defn in it (see `lean-namespace?`), and `^{:lean false}` on a name
  opts that definition back in.  Types, propositions, theorem statements and
  tactic terms are never in this mode."
  true)

(defn lean-namespace?
  "True when namespace `ns` (a Namespace or a symbol) carries `:ansatz/lean`
  metadata: its a/defn bodies are then written in Lean style, as if each name
  had `^:lean`."
  [ns]
  (boolean (:ansatz/lean (meta (the-ns ns)))))

(def ^:dynamic *lean-structural-matchers*
  "Compile recursive matches with `brecOn` and generated matchers."
  true)
