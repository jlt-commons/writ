(ns writ.lean.config
  "Limits of the meta layer (reduction depth, the bounds of instance
  synthesis) and the switches of the surface elaborator.

  Ported from Ansatz's src/ansatz/config.clj (Apache 2.0).  See NOTICE."
  (:require [writ.kernel.reduce :as kr]))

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
  "A System/nanoTime past which the meta layer gives up: nil for none. Bind it with
  `with-deadline`, which hands it to the kernel too (writ.kernel.reduce/*deadline*, Lean's
  maxHeartbeats passed to Kernel.addDecl). Checked (`check-deadline!`) before each tactic and
  each meta-layer whnf, and polled by the heartbeats (`check-system!`) of whnf's steps,
  is-def-eq, simp's steps and omega's work, so a proof search over budget ends with an
  ex-info of :kind :writ.lean/budget; the kernel's own heartbeats end a check over budget
  with {:kernel/error :deadline} (`budget-error?` is true of both)."
  nil)

(defn check-deadline!
  "Throw {:kind :writ.lean/budget} when `*deadline*` has passed."
  []
  (when-let [d *deadline*]
    (when (> (System/nanoTime) d)
      (throw (ex-info "the proof's time budget ran out" {:kind :writ.lean/budget})))))

(def ^:private heartbeats
  "The meta layer's heartbeat count (Lean's IO.heartbeats). Unsynchronised: it only spaces
  out the clock reads."
  (volatile! 0))

(def ^:private passed
  "The last deadline found past, or nil: until the deadline changes every heartbeat throws, so
  a search that catches each alternative's failure is stopped at its next heartbeat."
  (volatile! nil))

(defn check-system!
  "Lean's Core.checkSystem: count a heartbeat and, every 1024th, `check-deadline!`; once the
  deadline is found past, every heartbeat throws until it changes. Cheap enough for the inner
  loops of reduction and search; with no deadline it reads one var."
  []
  (when-let [d *deadline*]
    (let [n (vswap! heartbeats unchecked-inc)]
      (cond
        (= d @passed) (check-deadline!)
        (zero? (bit-and n 1023)) (do (vreset! passed nil)
                                     (when (> (System/nanoTime) d)
                                       (vreset! passed d)
                                       (check-deadline!)))))))

(defn budget-error?
  "Is t the meta layer's or the kernel's budget error?"
  [t]
  (let [d (ex-data t)]
    (or (= :writ.lean/budget (:kind d)) (= :deadline (:kernel/error d)))))

(defmacro with-deadline
  "body with deadline d (a System/nanoTime) bound for the meta layer and the kernel alike; a
  nil d keeps the deadline in force."
  [d & body]
  `(let [d# (or ~d *deadline*)]
     (binding [*deadline* d#
               writ.kernel.reduce/*deadline* d#]
       ~@body)))

(defn off-the-clock
  "f's value, run with no deadline; the deadline is then moved on by the time f took, so work
  that is not the proof's own (a model's lemmas, made once for every check) is not charged to
  its budget. The kernel's deadline is moved with it. Past the deadline f is not started: the
  budget error is thrown, as by `check-deadline!`."
  [f]
  (if-let [d *deadline*]
    (let [_ (check-deadline!)
          t0 (System/nanoTime)
          v (binding [*deadline* nil kr/*deadline* nil] (f))
          d' (+ d (- (System/nanoTime) t0))]
      (set! *deadline* d')
      (when (thread-bound? #'kr/*deadline*) (set! kr/*deadline* d'))
      v)
    (f)))

(defn off-clock-ns
  "How far work off the clock (`off-the-clock`) has moved deadline d on, in nanoseconds: the
  time of that work, not charged to the budget. 0 when no deadline is bound."
  [d]
  (if-let [d' *deadline*] (- d' d) 0))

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
