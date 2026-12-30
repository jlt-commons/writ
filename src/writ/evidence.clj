(ns writ.evidence
  "One evidence, law-kind, requirement, and reason model for writ (writ-x9d.9).

  Consolidates:
  - Per-law `:evidence` sets, subsets of `#{:test :writ-proof :kernel}`;
  - Requirement levels `:kernel`, `:total`, `:proved`, `:tested` and their
    satisfaction / weakening semantics;
  - Explicit law `:kind` taxonomy replacing ad-hoc flag inference (such as
    sniffing `:keeps-requires` from `:guard-law` + absent `:graph`/`:step-of`);
  - One shared reason vocabulary across writ's prover, kernel route
    (`writ.lean.clj-model.laws`), and spec outcomes."
  (:require [clojure.set :as set]))

;; ── Evidence kinds ──────────────────────────────────────────────────────────────────────

(def evidence-kinds
  "The kinds of positive evidence a law may carry:
   - :test       generated trials (or runtime check) passed
   - :writ-proof proved by writ's prover, closed evaluation, or witness
   - :kernel     checked by writ's Lean kernel (standard axioms only)"
  #{:test :writ-proof :kernel})

;; ── Explicit law kinds ──────────────────────────────────────────────────────────────────

(def law-kinds
  "Every explicit kind of law a writ check runs:
   - :law             a user-written law (including lawful/inverse/fails)
   - :example         a user-written (example f [args] out)
   - :lemma           a proof-namespace lemma
   - :ensures         a signed fn's :ensures contract law (f:ensures)
   - :totality        a signed fn's totality law (f:total)
   - :keeps-requires  a component :requires preservation law (f:keeps-requires)
   - :termination     a deferred recursion or loop termination obligation
   - :graph-edge      a state-graph edge landing / frame / model / refused law
   - :graph-step      a state-graph step reachability witness (exists)
   - :graph-guard     a state-graph guard / case-disjointness law
   - :behaviour       a behaviour-graph step, edge, route, or interface law
   - :behaviour-guard a behaviour-graph guard or nested-interface law
   - :invariant       a behaviour-graph invariant obligation
   - :certificate     a model-check certificate law (decided by evaluation)
   - :spec-fact       a spec-only fact (no target code called; vacuous proof allowed)
   - :temporal        a behaviour-graph temporal / liveness / action obligation"
  #{:law :example :lemma :ensures :totality :keeps-requires :termination
    :graph-edge :graph-step :graph-guard :behaviour :behaviour-guard
    :invariant :certificate :spec-fact :temporal})

(def ^:private guard-law-kinds
  #{:keeps-requires :termination :graph-guard :behaviour-guard :spec-fact})

(def ^:private own-law-kinds
  #{:lemma :totality :keeps-requires :termination :graph-guard :behaviour-guard
    :certificate :spec-fact})

(defn law-kind
  "Explicit `:kind` of law or result map `x`.
   Every law producer in writ sets `:kind` explicitly; for bare synthetic test
   maps without `:kind`, only direct self-named markers (`:lemma`, `:totality`,
   `:termination`, `:certificate`, `:spec-fact`, `:example`) are read,
   defaulting to `:law`. Never infers `:keeps-requires` or other kinds from
   negative flag combinations."
  [x]
  (or (:kind x)
      (cond
        (:lemma x) :lemma
        (:totality x) :totality
        (:termination x) :termination
        (:certificate x) :certificate
        (:spec-fact x) :spec-fact
        (:example x) :example
        :else :law)))

(defn lemma? [x] (= :lemma (law-kind x)))
(defn totality? [x] (= :totality (law-kind x)))
(defn termination? [x] (= :termination (law-kind x)))
(defn keeps-requires? [x] (= :keeps-requires (law-kind x)))
(defn certificate? [x] (= :certificate (law-kind x)))
(defn spec-fact? [x] (= :spec-fact (law-kind x)))
(defn example? [x] (= :example (law-kind x)))
(defn graph-step? [x] (= :graph-step (law-kind x)))

(defn guard-law?
  "True when law `x` is a guard / spec-side law (not a direct target contract
   law for adequacy crediting or variable wrapping)."
  [x]
  (contains? guard-law-kinds (law-kind x)))

(defn own-law?
  "True when law `x` is exempt from the vacuity checks requiring a law to call
   target code and not be provable without the implementation."
  [x]
  (contains? own-law-kinds (law-kind x)))

(defn allow-vacuous?
  "True when the prover may prove law `x` without unfolding target code."
  [x]
  (boolean (or (termination? x) (spec-fact? x) (:vacuous-ok x))))

;; ── Per-law evidence sets ───────────────────────────────────────────────────────────────

(defn normalize-evidence
  "Normalize an `:evidence` value into a subset of `evidence-kinds`.
   Accepts current sets as well as legacy keywords (`:proof`, `:test`) from
   earlier persisted records."
  [ev]
  (cond
    (set? ev) (set/intersection ev evidence-kinds)
    (= :proof ev) #{:writ-proof}
    (= :test ev) #{:test}
    (= :writ-proof ev) #{:writ-proof}
    (= :kernel ev) #{:kernel}
    :else #{}))

(defn kernel-assumes
  "What the kernel's check of law result `r` assumed that the law does not say (its :kernel
   entry's :assumes), or nil."
  [r]
  (get-in r [:kernel :assumes]))

(defn- kernel-outcome?
  "True when law result `r`'s :kernel entry says the kernel checked the law as it is written,
   under no assumption of its own."
  [r]
  (and (= :kernel-checked (get-in r [:kernel :status])) (not (kernel-assumes r))))

(defn kernel-checked?
  "True when law result `r`, as it is written, was checked by writ's Lean kernel. One
   checked under an assumption is a theorem of less than the law, and is not."
  [r]
  (boolean (if (:kernel r)
             (kernel-outcome? r)
             (contains? (normalize-evidence (:evidence r)) :kernel))))

(defn kernel-status
  "The status the kernel gave law result `r`, :not-checked when what it checked rests on an
   assumption of its own, or nil when the kernel did not run."
  [r]
  (when-let [st (get-in r [:kernel :status])]
    (if (kernel-assumes r) :not-checked st)))

(defn writ-proved?
  "True when law result `r` has `:writ-proof` evidence."
  [r]
  (let [ev (:evidence r)]
    (boolean (if (set? ev)
               (contains? ev :writ-proof)
               (or (= :proof ev)
                   (= :proved (:status r))
                   (and (not (termination? r))
                        (contains? #{:evaluated :witnessed} (:status r))))))))

(defn proved?
  "True when law result `r` has proof evidence (`:writ-proof` or `:kernel`)."
  [r]
  (or (writ-proved? r) (kernel-checked? r)))

(defn tested-only?
  "True when law result `r` has `:test` evidence and no `:writ-proof`."
  [r]
  (let [ev (normalize-evidence (:evidence r))]
    (and (contains? ev :test) (not (contains? ev :writ-proof)))))

(defn- passed-trials? [r]
  (let [trials (or (:trials r) 0)
        discarded (or (:discarded r) 0)]
    (and (pos? trials) (< discarded trials))))

(defn evidence-of
  "Compute the per-law `:evidence` set (a subset of `#{:test :writ-proof :kernel}`)
   for law result `r`. A failed, vacuous, or inconclusive law holds `#{}`; one the kernel
   checked only under an assumption (`kernel-assumes`) has no `:kernel` evidence."
  [r]
  (let [st (:status r)]
    (if (contains? #{:failed :vacuous :inconclusive} st)
      #{}
      (let [term? (termination? r)
            prior (normalize-evidence (:evidence r))
            tested? (or (= :tested st)
                        (passed-trials? r)
                        (contains? prior :test)
                        (and term? (contains? #{:evaluated :witnessed} st))
                        (and (= :unproved st) (not (:proof r)) (not (contains? prior :writ-proof))))
            writ-proved? (or (= :proved st)
                             (contains? prior :writ-proof)
                             (and (not term?) (contains? #{:evaluated :witnessed} st))
                             (and (= :unproved st) (some? (:proof r))))
            kernel? (kernel-checked? r)]
        (cond-> #{}
          tested? (conj :test)
          writ-proved? (conj :writ-proof)
          kernel? (conj :kernel))))))

;; ── Requirement levels ──────────────────────────────────────────────────────────────────

(def levels
  "What a law's evidence may be required to meet, strongest first:
   - :kernel  every law must be checked by writ's Lean kernel
   - :total   every law (each signed fn's totality included) must be proved
   - :proved  every law (other than signed fns' totality) must be proved
   - :tested  testing suffices"
  [:kernel :total :proved :tested])

(def require-rank
  "Strength ordering of requirement levels for attestation comparison."
  {:kernel 3 :total 2 :proved 2 :tested 1})

(defn valid-level? [lv]
  (boolean (some #{lv} levels)))

(defn check-level!
  "Throw a Writ error unless `lv` is a valid `:require` level."
  [where lv]
  (when-not (valid-level? lv)
    (throw (ex-info (str "Writ: " where ": :require must be :kernel, :total, :proved or :tested, had: "
                         (pr-str lv))
                    {:writ/error true}))))

(defn require-lowered?
  "True when requirement level `new-req` is strictly weaker than `old-req`."
  [old-req new-req]
  (< (get require-rank new-req 0) (get require-rank old-req 0)))

(defn evidence-weakened?
  "True when `new-ev` drops evidence strength that `old-ev` had:
   dropping `:kernel`, dropping `:writ-proof`, or dropping `:test` to empty."
  [old-ev new-ev]
  (let [old (normalize-evidence old-ev)
        new (normalize-evidence new-ev)]
    (boolean
      (or (and (contains? old :kernel) (not (contains? new :kernel)))
          (and (contains? old :writ-proof) (not (contains? new :writ-proof)))
          (and (contains? old :test) (empty? new))))))

(defn required-level
  "The effective requirement level for law `r` given its own options map
   `law-opts` (defaulting to `r` itself) and the spec/check default `spec-level`."
  ([r spec-level] (required-level r r spec-level))
  ([r law-opts spec-level]
   (let [own (:require law-opts)]
     (cond
       ;; a termination law's default :proved is a floor, not a ceiling under :kernel
       (and (termination? r) (= :proved own) (= :kernel spec-level)) :kernel
       own own
       (totality? r) (case spec-level
                       :kernel :kernel
                       :total :proved
                       :tested)
       (= :total spec-level) :proved
       :else spec-level))))

(defn needs-kernel?
  "True when `spec-level` or any law in `laws` requires `:kernel` evidence."
  [spec-level laws]
  (boolean (or (= :kernel spec-level)
               (some #(= :kernel (get-in % [:opts :require])) laws))))

(defn satisfied?
  "True when evidence set `ev` satisfies requirement `need` for law result `r`."
  [need ev r]
  (let [ev (normalize-evidence ev)]
    (case need
      :tested true
      (:proved :total) (or (contains? ev :writ-proof)
                           (and (totality? r) (contains? ev :kernel)))
      :kernel (contains? ev :kernel)
      false)))

(defn kernel-required?
  "True when a bundle's `:kernel :required` must include law result `r` under
   spec requirement `spec-level`."
  [r spec-level]
  (let [ev (normalize-evidence (:evidence r))
        need (required-level r spec-level)]
    (and (contains? ev :kernel)
         (or (= :kernel need)
             (and (totality? r)
                  (= :proved need)
                  (not (contains? ev :writ-proof)))))))

;; ── Shared reason vocabulary ────────────────────────────────────────────────────────────

(def reasons
  "One shared vocabulary of why a law was not proved or not kernel-checked,
   across writ's prover, kernel route (`writ.lean.clj-model.laws`), and
   spec outcomes."
  {:unsupported-type "a type the model has no codec for"
   :unsupported-form "a form outside the model"
   :script-failed "the model's script did not prove it"
   :no-proof "no proof found"
   :open-record "a record type is open, and the proof did not show it whatever other keys a record holds"
   :assumed "checked only under an assumption the law does not state"
   :budget "out of budget: heartbeats, steps, or fuel ran out"
   :timeout "stopped by the wall-clock safety stop"
   :out-of-scope "a kind of law not taken to the kernel"
   :axioms "an axiom beyond propext, Quot.sound and Classical.choice"
   :throws "it uses throws?, and the script proved it neither throws-free nor in throw mode"
   :vacuous "the proof does not use the code"
   :rejected "the proof checker rejected the proof"
   :not-proved "only tested by writ, and only proved laws were asked for"
   :not-attempted "not attempted"
   :commit-conflict "the session changed while checking the law"
   :error "an error: the route failed, or a source file did not read"})

(defn valid-reason?
  "True when `k` is a reason keyword in the shared vocabulary."
  [k]
  (contains? reasons k))

(defn reason-text
  "Human-readable phrase for reason keyword `k` (falling back to its name)."
  [k]
  (or (get reasons k)
      (when (keyword? k) (name k))
      (str k)))

(defn unmet-reason
  "The shared reason keyword explaining why law result `r` failed to meet
   requirement `need`: the kernel's reason for `:kernel`, else the prover's
   reason code or `:not-attempted`."
  [need r]
  (if (= :kernel need)
    (let [kr (get-in r [:kernel :reason])]
      (cond
        (kernel-assumes r) :assumed
        (valid-reason? kr) kr
        (some? kr) :error
        :else :not-attempted))
    (or (:unproved-reason r)
        (if (:unproved r) :no-proof :not-attempted))))
