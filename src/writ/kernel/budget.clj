(ns writ.kernel.budget
  "A check's budget, Lean's maxHeartbeats: a count of heartbeats the kernel and the meta layer
  (writ.lean.config) spend together, and a wall-clock safety stop beside it.

  A heartbeat is spent by each step (`check-system!`: the kernel's whnf, def-eq and infer
  steps, the meta layer's), and by each traversal of a term in proportion to its size
  (`charge!`: writ.kernel.expr's instantiation, abstraction, lifting, universe instantiation
  and structural equality), as Lean's heartbeats count the allocations a check makes. So a
  step over a large term costs more than one over a small term, and the budget stops a check
  at the same point on any machine whatever the size of the terms it works on.

  Ported from the heartbeats of Lean 4's kernel (Kernel.Environment.addDecl's maxHeartbeat
  and check_system; Apache 2.0, Microsoft Corporation). See NOTICE.")

(set! *warn-on-reflection* true)

(def ^:dynamic *heartbeats*
  "Lean's maxHeartbeats for the kernel (Kernel.Environment.addDecl's maxHeartbeat): nil, the
  default, for none, else a volatile of the heartbeats left. Every check-system! spends one,
  and every large traversal (`charge!`) one per `nodes-per-heartbeat` nodes it walked; past the
  last the check throws {:kernel/error :heartbeats}, and so does every heartbeat after. The
  caller binds it around a check (writ.lean.config/with-limits, which shares it with the meta
  layer), so the budget is counted, not timed: a check stops at the same point on any machine."
  nil)

(def ^:dynamic *deadline*
  "A System/nanoTime past which a check stops: nil, the default, for none. A safety stop on
  wall-clock time beside the heartbeat budget (*heartbeats*), for work the heartbeats do not
  count; the caller binds it around a check. Polled by check-system!."
  nil)

(def ^:const nodes-per-heartbeat
  "How many nodes of a term a traversal walks for one heartbeat (`charge!`). A traversal of
  fewer spends none: a step over a small term is a heartbeat of its own (check-system!), and
  only a term past this size makes the step cost more. Calibrated against the suite so no
  law's verdict under the default budget changes: the law whose terms are largest,
  account-spec's account:open:withdraw:refused, spends 29% more (4.79M heartbeats in steps,
  6.16M in all), most others a few percent (docs/trusted-base.md, writ-3b9)."
  64)

(defn- out-of-heartbeats []
  (ex-info "the kernel's heartbeat budget ran out" {:kernel/error :heartbeats}))

(def ^:private heartbeats
  "The heartbeat count across checkers, which spaces out the clock reads. Unsynchronised: it
  only spaces them out."
  (volatile! 0))

(def ^:private passed
  "The last deadline found past, or nil: until the deadline changes, every heartbeat throws, so
  a caller that catches a check's failure and starts another is stopped at once."
  (volatile! nil))

(defn check-system!
  "Lean's check_system: spend one heartbeat of `*heartbeats*`, throwing {:kernel/error
  :heartbeats} once they are spent; on every 1024th heartbeat, past `*deadline*`, throw
  {:kernel/error :deadline}, and on every one after that until the deadline changes. Either
  way the check ends without a verdict, so nothing is admitted. Called wherever Lean's kernel
  calls check_system (whnf, is_def_eq_core, infer_type_core): here through
  writ.kernel.reduce/check-fuel! and infer."
  []
  (when-let [hb *heartbeats*]
    (when (neg? (vswap! hb unchecked-dec))
      (throw (out-of-heartbeats))))
  (let [n (vswap! heartbeats unchecked-inc)
        p @passed]
    (when (or p (zero? (bit-and n 1023)))
      (let [d *deadline*]
        (cond
          (nil? d) (vreset! passed nil)
          (= d p) (throw (ex-info "the kernel's time limit ran out" {:kernel/error :deadline}))
          :else (do (when p (vreset! passed nil))
                    (when (and (zero? (bit-and n 1023)) (> (System/nanoTime) d))
                      (vreset! passed d)
                      (throw (ex-info "the kernel's time limit ran out" {:kernel/error :deadline})))))))))

(defn charge!
  "Spend the heartbeats of a traversal that walked n nodes of a term: one per
  `nodes-per-heartbeat`, none below that. Throws {:kernel/error :heartbeats} once the budget is
  spent, as check-system! does; with no budget bound it does nothing. The count is of nodes,
  not time, so the same traversal spends the same heartbeats on any machine."
  [^long n]
  (when (>= n nodes-per-heartbeat)
    (when-let [hb *heartbeats*]
      (when (neg? (vswap! hb - (quot n nodes-per-heartbeat)))
        (throw (out-of-heartbeats))))))
