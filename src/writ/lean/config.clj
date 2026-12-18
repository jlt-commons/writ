(ns writ.lean.config
  "Limits of the meta layer (reduction depth, the bounds of instance
  synthesis) and the switches of the surface elaborator.

  Ported from Ansatz's src/ansatz/config.clj (Apache 2.0).  See NOTICE."
  (:require [writ.kernel.budget :as kb]))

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

(def ^:dynamic *max-heartbeats*
  "The default budget of a law's check, or a spec's system's (Lean's maxHeartbeats), in
  heartbeats: the meta layer's (`check-system!`, `check-deadline!`) and the kernel's
  (writ.kernel.budget/check-system!) together. Counted, not timed, so a check that fits on one
  machine fits on every other. A step over a large term costs in proportion to its size
  (writ.kernel.budget/charge!). The slowest law the suite checks spends about 6.2 million
  (docs/trusted-base.md), most under 3 million."
  10000000)

(def ^:dynamic *timeout-ms*
  "The default wall-clock safety stop of a law's check, or a spec's system's, in milliseconds:
  it stops work the heartbeats do not count. Reached, the law is :not-checked with reason
  :timeout, which, unlike :budget, depends on the machine."
  600000)

(def ^:dynamic *deadline*
  "A System/nanoTime past which the meta layer gives up: nil for none. The wall-clock safety
  stop beside the heartbeat budget (writ.kernel.budget/*heartbeats*, which the meta layer and
  the kernel share). Bind both with `with-limits`, or the deadline alone with `with-deadline`;
  either hands the kernel its part (writ.kernel.budget/*deadline*, as Lean passes maxHeartbeats
  to Kernel.addDecl). Checked (`check-deadline!`) before each tactic and each meta-layer whnf,
  and polled by the heartbeats (`check-system!`) of whnf's steps, is-def-eq, simp's steps and
  omega's work, so a proof search past either limit ends with an ex-info of :kind
  :writ.lean/budget (:limit :heartbeats or :wall-clock); the kernel's own heartbeats end a
  check past them with {:kernel/error :heartbeats} or {:kernel/error :deadline}
  (`budget-error?` is true of all of them, `stop-limit` tells which limit it was)."
  nil)

(defn- stopped [limit]
  (ex-info (if (= :heartbeats limit)
             "the proof's heartbeat budget ran out"
             "the proof's time limit ran out")
           {:kind :writ.lean/budget :limit limit}))

(defn- beat!
  "Spend one heartbeat of the budget, if one is bound; throw once it is spent."
  []
  (when-let [hb kb/*heartbeats*]
    (when (neg? (vswap! hb unchecked-dec))
      (throw (stopped :heartbeats)))))

(defn- check-limits!
  "Throw {:kind :writ.lean/budget} when the heartbeats are spent or `*deadline*` has passed;
  spends none."
  []
  (when-let [hb kb/*heartbeats*]
    (when (neg? @hb) (throw (stopped :heartbeats))))
  (when-let [d *deadline*]
    (when (> (System/nanoTime) d)
      (throw (stopped :wall-clock)))))

(defn check-deadline!
  "A heartbeat (`check-system!`'s), and a look at the clock: throw {:kind :writ.lean/budget}
  once the heartbeats are spent or `*deadline*` has passed."
  []
  (beat!)
  (check-limits!))

(def ^:private heartbeats
  "The meta layer's heartbeat count (Lean's IO.heartbeats), which spaces out the clock reads.
  Unsynchronised: it only spaces them out."
  (volatile! 0))

(def ^:private passed
  "The last deadline found past, or nil: until the deadline changes every heartbeat throws, so
  a search that catches each alternative's failure is stopped at its next heartbeat."
  (volatile! nil))

(defn check-system!
  "Lean's Core.checkSystem: spend a heartbeat of the budget (writ.kernel.budget/*heartbeats*),
  throwing once it is spent; on every 1024th, read the clock (`check-deadline!`'s); once the
  deadline is found past, every heartbeat throws until it changes. Cheap enough for the inner
  loops of reduction and search; with no limits it reads two vars."
  []
  (beat!)
  (when-let [d *deadline*]
    (let [n (vswap! heartbeats unchecked-inc)]
      (cond
        (= d @passed) (throw (stopped :wall-clock))
        (zero? (bit-and n 1023)) (do (vreset! passed nil)
                                     (when (> (System/nanoTime) d)
                                       (vreset! passed d)
                                       (throw (stopped :wall-clock))))))))

(defn stop-limit
  "Which limit stopped t: :heartbeats (the budget), :wall-clock (the safety stop), or nil when
  t is no budget error."
  [t]
  (let [d (ex-data t)]
    (cond (= :writ.lean/budget (:kind d)) (:limit d :wall-clock)
          (= :heartbeats (:kernel/error d)) :heartbeats
          (= :deadline (:kernel/error d)) :wall-clock)))

(defn budget-error?
  "Is t the meta layer's or the kernel's budget error: its heartbeats spent, or its deadline
  passed?"
  [t]
  (some? (stop-limit t)))

(defmacro with-deadline
  "body with deadline d (a System/nanoTime) bound for the meta layer and the kernel alike; a
  nil d keeps the deadline in force, binding nothing, so work off the clock in body
  (`off-the-clock`) moves the deadline it is under rather than a copy dropped on the way out."
  [d & body]
  `(let [f# (fn [] ~@body)]
     (if-let [d# ~d]
       (binding [*deadline* d#
                 writ.kernel.budget/*deadline* d#]
         (f#))
       (f#))))

(defmacro with-limits
  "body under a budget of `heartbeats` (a volatile of the heartbeats left, which the meta layer
  and the kernel share and spend) and a deadline d, the wall-clock safety stop (a
  System/nanoTime; nil keeps the one in force)."
  [heartbeats d & body]
  `(binding [writ.kernel.budget/*heartbeats* ~heartbeats]
     (with-deadline ~d ~@body)))

(defn heartbeats-left
  "A budget of n heartbeats, for `with-limits`."
  [n]
  (volatile! (long n)))

(defn heartbeats-spent
  "How many heartbeats of budget hb (`heartbeats-left`'s, of n) were spent. Past n, each
  heartbeat throws and counts, so what is beyond n is the work tried after the budget ran out."
  [hb n]
  (- (long n) @hb))

(defn limits
  "The heartbeat budget and the wall-clock safety stop of kernel options opts (a law's, or a
  spec's system's): [max-heartbeats timeout-ms], by default `*max-heartbeats*` and
  `*timeout-ms*`. :budget-ms, the time budget they replaced, is refused rather than ignored."
  [opts]
  (when (contains? opts :budget-ms)
    (throw (ex-info (str ":budget-ms is gone: the kernel's budget is counted, :max-heartbeats"
                         " (default " *max-heartbeats* "), and :timeout-ms is a wall-clock"
                         " safety stop (default " *timeout-ms* ")")
                    {:writ/error true :opts opts})))
  [(:max-heartbeats opts *max-heartbeats*) (:timeout-ms opts *timeout-ms*)])

(defn off-the-clock
  "f's value, run with no deadline and no heartbeat budget; the deadline is then moved on by
  the time f took, so work that is not the proof's own (a model's lemmas, made once for every
  check) is not charged to its budget, in heartbeats or in time. The kernel's limits go with
  the meta layer's. Past either limit f is not started: the budget error is thrown, as by
  `check-deadline!`. It spends no heartbeat itself, so a proof that finds the work done
  spends the same as one that does it."
  [f]
  (if (or *deadline* kb/*heartbeats*)
    (let [_ (check-limits!)
          d *deadline*
          t0 (System/nanoTime)
          v (binding [*deadline* nil kb/*deadline* nil kb/*heartbeats* nil] (f))]
      (when d
        (let [d' (+ d (- (System/nanoTime) t0))]
          (set! *deadline* d')
          (when (thread-bound? #'kb/*deadline*) (set! kb/*deadline* d'))))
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
