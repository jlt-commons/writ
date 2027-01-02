(ns writ.lean.core
  "The declaration front end: a/defn, a/mutual, a/theorem, a/inductive,
  a/structure, a/class and a/unif-hint elaborate surface s-expressions into
  kernel declarations and add them to the current environment
  (writ.lean.state/lean-env).  Every declaration goes through the kernel
  (writ.lean.env/check-constant, add-inductive); nothing is added unchecked.

  A recursive a/defn is compiled as Lean's structural recursion: the body is
  elaborated with the function as a local, then recursive calls are replaced
  through the `below` dictionary of `brecOn` (writ.lean.elab.structural).
  Its equation lemmas (`f.eq_<i>`, `f.eq_def`) are reserved names realized
  on first request (writ.lean.elab.eqns), as in Lean.

  Left out from Ansatz's ansatz.core: Clojure code generation and runtime
  values (a/defn defines a Var holding the kernel name, not a compiled fn),
  ^:partial and a/foreign (trusted axioms for the runtime), csimp, malli
  signatures, proof caching, stores, bundles, sessions and the REPL.
  Well-founded recursion is not ported (writ.lean.wf).

  a/theorem runs Ansatz's tactic dispatcher (run-tactic, the builtin
  table, register-tactic!) over writ.lean.tactic.*; simp, omega, decide
  and ac_rfl are resolved on first use.  The Mathlib tactics of Ansatz's
  table (trans over le_trans, norm_num, linarith, nlinarith, ring,
  positivity, gcongr, grind) are left out.

  Ported from Ansatz's src/ansatz/core.clj (Apache 2.0).  See NOTICE."
  (:refer-clojure :exclude [defn class])
  (:require [clojure.string :as str]
            [writ.kernel.tc :as ktc]
            [writ.lean.config :as config]
            [writ.lean.eqns :as eqns]
            [writ.lean.elab.eqns :as elab-eqns]
            [writ.lean.elab.structural :as structural]
            [writ.lean.elab.structural-eqns :as structural-eqns]
            [writ.lean.elab.structural-smart-unfolding :as sunfold]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.inductive :as inductive]
            [writ.lean.level :as lvl]
            [writ.lean.meta :as meta]
            [writ.lean.meta.constructions.injective :as injective]
            [writ.lean.meta.constructions.util :as u]
            [writ.lean.meta.rec-ext :as rec-ext]
            [writ.lean.meta.structure :as meta-structure]
            [writ.lean.name :as name]
            [writ.lean.reduce :as red]
            [writ.lean.state :as state]
            [writ.lean.attrs :as attrs]
            [writ.lean.surface.clj-obligations :as obligations]
            [writ.lean.surface.diagnostics :as diagnostics]
            [writ.lean.surface.elaborate :as elab]
            [writ.lean.surface.ingest :as ingest]
            [writ.lean.surface.list-literal :as list-literal]
            [writ.lean.surface.match :as surface-match]
            [writ.lean.tactic.basic :as basic]
            [writ.lean.tactic.extract :as extract]
            [writ.lean.tactic.instance :as instance]
            [writ.lean.tactic.proof :as proof]
            [writ.lean.tc :as tc]
            [writ.lean.wf :as wf]))

(def ^:dynamic *verbose*
  "Print a line per admitted declaration and equation."
  false)

;; --- the session ------------------------------------------------------------------------

(def ^:dynamic ansatz-env
  "The current environment, as an atom (writ.lean.state/lean-env)."
  state/lean-env)

(def ^:dynamic structure-registry ingest/structure-registry)

(clojure.core/defn init!
  "Make env (default: writ's Init, admitted by the kernel, with Lean's bundled Init
  metadata) the current environment.  Returns it."
  ([] (init! ((requiring-resolve 'writ.lean.attrs/with-bundled-metadata)
              @@(requiring-resolve 'writ.kernel.init-env/env))))
  ([environment]
   (reset! ansatz-env environment)))

(clojure.core/defn env []
  (or @ansatz-env (throw (ex-info "Call (writ.lean.core/init!) first" {}))))

(clojure.core/defn realize-const!
  "The declaration named `n` in the current env, realizing a reserved equation name first
  (`f.eq_<i>`, `f.eq_def`, `f.eq_unfold`, a matcher's `m.eq_<i>`), as Lean resolves a name in a
  command.  nil when there is no such declaration."
  [n]
  (let [s (str n)]
    (or (env/lookup (env) (name/from-string s))
        (do (swap! ansatz-env #(or (:env (elab-eqns/realize-reserved-name* % s)) %))
            (env/lookup (env) (name/from-string s))))))

(clojure.core/defn instance-index
  "The current env's instance table."
  []
  (or (some-> @ansatz-env (env/get-extension :instances nil)) {}))

(def ^:private max-commit-tries
  "How many times `atomically` runs a build whose commit another thread's change beat."
  16)

(clojure.core/defn- changed-entries
  "The entries of map m' not in m, or changed from it."
  [m m']
  (into {} (remove (fn [[k v]] (identical? v (get m k ::none)))) m'))

(clojure.core/defn atomically
  "Run f, a build of several declarations, on a private copy of the session (its env and
  structure registry) and commit the copy at once when f returns, as a Lean command adds its
  declarations to the env it returns only when it succeeds: when f throws, the session is left
  as it was, none of f's declarations in it. The env is persistent, so the copy costs nothing.

  The commit is a compare-and-set of the session's env against the one f started from,
  synchronized on the session atom with the initial snapshot and structure-registry merge so a
  concurrent session reset cannot publish between env and registry updates. When another thread
  changed the session meanwhile, f runs again on the changed env, so a commit never drops a
  declaration made alongside it; restoring a saved env on failure would. A build inside a build
  stages on the outer one's copy and commits with it. Returns f's value."
  [f]
  (let [session state/lean-env
        structs ingest/structure-registry]
    (loop [tries 1]
      (let [[base structs-base] (locking session [@session @structs])
            staged (atom base)
            staged-structs (atom structs-base)
            v (binding [state/lean-env staged
                        ansatz-env staged
                        ingest/structure-registry staged-structs
                        structure-registry staged-structs]
                (f))
            committed? (locking session
                         (when (compare-and-set! session base @staged)
                           (swap! structs merge (changed-entries structs-base @staged-structs))
                           true))]
        (cond
          committed? v

          (< tries max-commit-tries) (recur (inc tries))

          :else
          (throw (ex-info (str "the session changed under a build " max-commit-tries " times; it is not committed")
                          {:kind :commit-conflict})))))))

(def ^:private session-lock (Object.))

(clojure.core/defn- atomic-definition
  "Run compile-fn; on failure restore the env it may have changed."
  [compile-fn]
  (locking session-lock
    (let [before-env @ansatz-env]
      (try
        ;; a reserved name the definition's elaboration realizes (Lean realizeConst) joins the
        ;; session env, which a failure below rolls back
        (binding [elab-eqns/*on-realized* #(swap! ansatz-env elab-eqns/add-realized-decls %)]
          (compile-fn))
        (catch Exception t
          (reset! ansatz-env before-env)
          (throw t))))))

(clojure.core/defn- warn-if-uses-sorry!
  "Lean's warnIfUsesSorry (AddDecl.lean)."
  [decl-name & exprs]
  (when (some #(and % (e/uses-const? % (name/from-string "sorryAx"))) exprs)
    (binding [*out* *err*]
      (println (str "warning: declaration uses `sorry`: " decl-name)))))

(clojure.core/defn- const-names
  "The constant names `x` mentions, into the volatile set `acc`."
  [acc x]
  ;; seen by identity, as Lean's for_each caches by pointer: a set of terms hashed and
  ;; compared structurally made this most of collect-axioms
  (let [seen (java.util.IdentityHashMap.)]
    (letfn [(go [x]
              (when-not (.containsKey seen x)
                (.put seen x true)
                (case (e/tag x)
                  :const (vswap! acc conj (e/const-name x))
                  :app (do (go (e/app-fn x)) (go (e/app-arg x)))
                  :lam (do (go (e/lam-type x)) (go (e/lam-body x)))
                  :forall (do (go (e/forall-type x)) (go (e/forall-body x)))
                  :let (do (go (e/let-type x)) (go (e/let-value x)) (go (e/let-body x)))
                  :mdata (go (e/mdata-expr x))
                  :proj (go (e/proj-struct x))
                  nil)))]
      (go x))))

(def ^:private ^java.util.IdentityHashMap direct-deps-cache
  ;; declaration → the constants its type, value and constructors name: a declaration is
  ;; immutable, so walking its terms once serves every later collect-axioms (a law's
  ;; theorems reach the same model and, for a model check, the same reachable set)
  (java.util.IdentityHashMap.))

(def ^:dynamic *declaration-scope*
  "nil, or a scope (declaration-scope) whose declarations the caches of collect-axioms keep
  apart from the process's. A check binds one: its models and theorems, with their proof
  terms, are then kept while the check runs and dropped with it, where the process-wide
  caches kept every check's declarations live until 200,000 of them, gigabytes over a run
  of specs (writ-c7d.164). The declarations the scope calls stable (Init and the model, which
  every check shares) are kept process-wide, so a check does not walk their closure again."
  nil)

(clojure.core/defn declaration-scope
  "A scope for *declaration-scope*: `stable?` tells a declaration every check shares, which the
  process-wide caches may keep, from one of the check's own."
  [stable?]
  {:stable? stable? :direct (java.util.IdentityHashMap.) :axioms (java.util.IdentityHashMap.)})

(clojure.core/defn- cache-get
  "ci's entry in the process-wide cache `global` or in the scope's cache k."
  [^java.util.IdentityHashMap global k ci]
  (or (.get global ci)
      (when-let [s *declaration-scope*] (.get ^java.util.IdentityHashMap (get s k) ci))))

(clojure.core/defn- cache-put!
  "ci's entry v, put in the process-wide cache `global` unless a scope is bound that does not
  call ci stable, then in the scope's cache k."
  [^java.util.IdentityHashMap global k ci v]
  (let [s *declaration-scope*]
    (if (or (nil? s) ((:stable? s) ci))
      (.put global ci v)
      (.put ^java.util.IdentityHashMap (get s k) ci v))))

(clojure.core/defn- direct-deps [ci]
  (locking direct-deps-cache
    (or (cache-get direct-deps-cache :direct ci)
        (let [acc (volatile! #{})]
          (when (:type ci) (const-names acc (:type ci)))
          (when (and (#{:def :thm :opaque} (:kind ci)) (:value ci)) (const-names acc (:value ci)))
          (when (= :induct (:kind ci)) (vswap! acc into (:ctors ci)))
          (when (> (.size direct-deps-cache) 200000) (.clear direct-deps-cache))
          (cache-put! direct-deps-cache :direct ci @acc)
          @acc))))

(def ^:private ^java.util.IdentityHashMap axioms-cache
  ;; declaration → [the axioms its closure rests on, as name strings; [name declaration] for
  ;; each name it mentions, as the environment it was found in resolved it].  A declaration
  ;; object can sit in environments that resolve the names it mentions differently (lemmas
  ;; are copied into each check's environment), so an entry answers only where every name
  ;; it mentions resolves to the same declarations, each of those an entry that answers
  ;; there too.  Without it every theorem walked Init's closure again, most of a small
  ;; law's time (writ-c7d.147)
  (java.util.IdentityHashMap.))

(def ^:private ^java.util.ArrayList global-answers-in
  ;; Process-wide default backing *answers-in*.
  (java.util.ArrayList.))

(def ^:dynamic *answers-in*
  "[environment ok] for the last few environments asked about, ok an IdentityHashMap from
  a declaration to the axioms-cache entry found to answer in that environment: a law asks
  about each of its theorems in the same environment. Dynamic so a scoped session
  (writ.lean.clj-model.laws/in-own-session) binds a fresh ArrayList of its own and drops it
  afterwards instead of retaining private environments process-wide."
  global-answers-in)

(clojure.core/defn- answers-in-env
  "The ok map of `environment` (by identity) in *answers-in*, made when it has none."
  ^java.util.IdentityHashMap [environment]
  (let [^java.util.ArrayList ans *answers-in*]
    (or (some (fn [[e ok]] (when (identical? e environment) ok)) ans)
        (let [ok (java.util.IdentityHashMap.)]
          (when (>= (.size ans) 8) (.remove ans 0))
          (.add ans [environment ok])
          ok))))

(clojure.core/defn- closure-axioms
  "The axioms `ci` rests on, through every declaration it names in `environment`, kept in
  axioms-cache.  Tarjan's walk: the declarations of a cycle (an inductive and its
  constructors) get the cycle's set together."
  [environment ci]
  (let [index (java.util.IdentityHashMap.), low (java.util.IdentityHashMap.)
        acc (java.util.IdentityHashMap.), deps (java.util.IdentityHashMap.)
        stack (java.util.ArrayList.), on-stack (java.util.IdentityHashMap.), counter (volatile! 0)
        ok (answers-in-env environment)]
    (letfn [(answers? [ci added]
              (let [entry (cache-get axioms-cache :axioms ci)]
                (and entry
                     (or (identical? entry (.get ok ci))
                         (do (.put ok ci entry) (.add ^java.util.ArrayList added ci)
                             (every? (fn [[d dci]] (and (identical? (env/lookup environment d) dci) (answers? dci added)))
                                     (second entry)))))))
            (cached [ci]
              (let [added (java.util.ArrayList.)]
                (if (answers? ci added)
                  (first (cache-get axioms-cache :axioms ci))
                  (do (doseq [m added] (.remove ok m)) nil))))
            (visit [ci]
              (let [i (vswap! counter inc)
                    ds (mapv (fn [d] [d (env/lookup! environment d)]) (direct-deps ci))]
                (.put index ci i) (.put low ci i) (.add stack ci) (.put on-stack ci true) (.put deps ci ds)
                (.put acc ci (if (= :axiom (:kind ci)) #{(name/->string (:name ci))} #{}))
                (doseq [[_ dci] ds]
                  (if-let [ax (cached dci)]
                    (.put acc ci (into (.get acc ci) ax))
                    (cond
                      (not (.containsKey index dci))
                      (do (visit dci)
                          (if-let [ax (cached dci)]
                            (.put acc ci (into (.get acc ci) ax))
                            (.put low ci (min (long (.get low ci)) (long (.get low dci))))))
                      (.containsKey on-stack dci) (.put low ci (min (long (.get low ci)) (long (.get index dci)))))))
                (when (== (long (.get low ci)) (long (.get index ci)))
                  ;; ci roots a cycle: its members are the stack above it
                  (let [members (loop [ms []]
                                  (let [m (.remove stack (dec (.size stack)))]
                                    (.remove on-stack m)
                                    (if (identical? m ci) (conj ms m) (recur (conj ms m)))))
                        axioms (reduce into #{} (map #(.get acc %) members))]
                    (doseq [m members]
                      (let [entry [axioms (.get deps m)]]
                        (cache-put! axioms-cache :axioms m entry)
                        (.put ok m entry)))))))]
      (or (cached ci)
          (do (visit ci) (cached ci))))))

(clojure.core/defn collect-axioms
  "Lean's CollectAxioms.collect (`#print axioms`): the axioms the constant `n` (string or
  symbol) depends on, through types, values and constructors, as sorted name strings.  A proof
  that used `sorry` lists `sorryAx`."
  ([n] (collect-axioms (env) n))
  ([environment n]
   (locking axioms-cache
     (when (> (.size axioms-cache) 200000)
       (.clear axioms-cache)
       (.clear global-answers-in)
       (when-not (identical? *answers-in* global-answers-in)
         (.clear ^java.util.ArrayList *answers-in*)))
     (vec (sort (closure-axioms environment (env/lookup! environment (name/from-string (str n)))))))))

(clojure.core/defn cached-declarations
  "The declarations the process-wide caches of collect-axioms hold."
  []
  (locking axioms-cache
    (locking direct-deps-cache
      (vec (concat (.keySet axioms-cache) (.keySet direct-deps-cache))))))

(clojure.core/defn- index-of [coll x]
  (let [v (vec coll)]
    (or (first (keep-indexed (fn [i y] (when (= x y) i)) v)) -1)))

(clojure.core/defn- kernel-check
  "x's type, x fully checked by the kernel in environment."
  [environment x]
  (ktc/check (ktc/mk-tc environment {:fuel config/*default-fuel*}) x))

;; --- signatures ---------------------------------------------------------------------------

(def binder-type ingest/binder-type)
(def metadata-params? ingest/metadata-params?)
(def parse-params ingest/parse-params)
(def elab-signature wf/elab-signature)
(def wf-guess-measure wf/wf-guess-measure)
(def wf-derive-sizeof! wf/wf-derive-sizeof!)

(clojure.core/defn define-verified-wf
  [fn-name params ret-type-form body-form measure-form]
  (atomic-definition
   #(wf/define-verified-wf fn-name params ret-type-form body-form measure-form)))

;; --- tactics (step 3) ----------------------------------------------------------------------

(clojure.core/defn- tactic-fn
  "The tactic-layer function `sym`, resolved on first use: simp, omega, decide and ac are loaded
  when a proof first runs them."
  [sym]
  (or (try (requiring-resolve sym) (catch Exception _ nil))
      (throw (ex-info (str "tactic function unavailable: " sym)
                      {:kind :tactics-unavailable :fn sym}))))

(defonce ^{:doc "Open tactic registry. Maps symbol → (fn [ps args] → ps')."} tactic-registry (atom {}))
(defonce ^{:doc "Persistent simproc registry. Vector of (fn [st expr] → result|nil)."} simproc-registry (atom []))

(declare run-tactic)

;; ============================================================
;; Extensible registries (Lean 4's @[tactic], @[simproc], elab_rules)
;; ============================================================

(clojure.core/defn register-tactic!
  "Register a custom tactic. The function receives (ps args) and must return a new proof state.

   Example:
     (a/register-tactic! 'my-tac
       (fn [ps args]
         (let [goal (writ.lean.tactic.proof/current-goal ps)
               st   (writ.lean.tc/mk-tc-state (a/env))]
           ;; Full access to kernel: tc/infer-type, tc/cached-whnf, tc/is-def-eq
           ;; Full access to proof state: proof/current-goal, proof/assign-mvar
           ...)))

   Then use in proofs:
     (a/theorem foo [...] prop (my-tac arg1 arg2))"
  [name f]
  (swap! tactic-registry assoc name f))

(clojure.core/defn register-elaborator!
  "Register a custom surface form (lean4 macro_rules-shaped): f receives the argument FORMS
   and returns a replacement surface form, which the elaborator then elaborates — syntax →
   syntax, composing with every surface feature.

   Example:
     (a/register-elaborator! 'double (fn [args] (list '+ (first args) (first args))))
     (a/defn ^Nat f [^Nat x] (double x))"
  [name f]
  (swap! ingest/elaborator-registry assoc name f))

(clojure.core/defn register-simproc!
  "Register a persistent simplification procedure for simp.

   The function receives (st expr) where st is a tc-state and expr is the
   expression to simplify. Return {:expr simplified :proof eq-proof} or nil.

   Example:
     (a/register-simproc! 'my-domain/eval
       (fn [st expr]
         (when (my-domain-expr? expr)
           {:expr (evaluate expr) :proof (build-eq-proof expr)})))"
  [_name f]
  (swap! simproc-registry conj f))

(declare latest-local-id-by-name)

(clojure.core/defn- simp-term-arg
  "Lean Elab/Tactic/Simp.lean elabSimpTheorem: elaborate the term without an expected type,
   then abstract the metavariables that remain (`abstractMVars`), so `(Nat.add_zero _)` is the
   lemma `fun x => Nat.add_zero x` with one parameter."
  [ps lctx form]
  (let [{:keys [expr meta-mctx]}
        (elab/elaborate-in-context-collecting
         (:env ps) lctx form nil
         {:initial-meta-mctx (:meta-mctx ps)
          :next-id-start (max 1000000 (:next-id ps 1))})
        expr (meta/zonk-expr meta-mctx expr)]
    (if (empty? (meta/collect-expr-mvars expr))
      expr
      (let [st (assoc (tc/attach-lctx (tc/mk-tc-state (:env ps)) lctx)
                      ;; fresh ids for the binders abstractMVars introduces (abstracted away again)
                      :next-id (atom (+ 2000000000 (:next-id ps 1))))
            {:keys [param-names expr]} (meta/abstract-mvars meta-mctx st expr)]
        (when (seq param-names)
          (throw (ex-info "Elaboration error: simp argument leaves universe levels undetermined"
                          {:kind :elab-error :form form :levels param-names})))
        expr))))

(clojure.core/defn- simp-arg-units
  "Lean Init/Tactics.lean:694-705: `simpLemma := (simpPre <|> simpPost)? (\"← \" <|> \"<- \")? term`,
   `simpErase := \"-\" term:max`. Group a surface argument list into
   {:arg x :post bool :inv bool :modified? bool} / {:erase x} units: `↓`/`↑` then `←`/`<-`
   prefix the next argument; `- x` erases, and so does `-x` unless `literal?` says the symbol
   `-x` itself names something."
  [args literal?]
  (loop [args (seq args) post true inv false modified? false units []]
    (if-not args
      (do (when modified?
            (throw (ex-info "Elaboration error: simp: a `↓`, `↑` or `←` modifier needs an argument"
                            {:kind :elab-error})))
          units)
      (let [a (first args)]
        (cond
          (and (not modified?) (= '- a))
          (if-let [x (second args)]
            (recur (nnext args) true false false (conj units {:erase x}))
            (throw (ex-info "Elaboration error: simp: `-` needs a name" {:kind :elab-error})))
          (and (not modified?) (symbol? a) (nil? (namespace a))
               (> (count (name a)) 1) (clojure.string/starts-with? (name a) "-")
               (not (literal? a)))
          (recur (next args) true false false (conj units {:erase (symbol (subs (name a) 1))}))
          (and (#{'↓ '↑} a) (not modified?))
          (recur (next args) (= '↑ a) inv true units)
          (and (#{'← '<-} a) (not inv))
          (recur (next args) post true true units)
          :else
          (recur (next args) true false false
                 (conj units {:arg a :post post :inv inv :modified? modified?})))))))

(clojure.core/defn- simp-lemma-args
  "Resolve a surface `(simp …)` argument list into simp's lemma vector. A bare symbol stays a
   symbol (env name resolution / @[simp]-set merge). A COMPOUND form — `(WSemiring.mul_zero m)`,
   `(h x)` — is elaborated in the current goal's context into a proof TERM (a kernel Expr),
   which simp/simp accepts directly (it infers the term's type and extracts its rewrite rule). This
   is what lets a bundled typeclass axiom be applied to its instance and fed to simp thinly —
   `simp [(WSemiring.mul_add m) …]` — the way Lean's `simp [m.mul_add]` does.
   Modifiers follow Lean's simp argument syntax (simp-arg-units): `↓ x` (pre), `← x` (inverse),
   `-x` (erase); see writ.lean.tactic.simp/elab-simp-args for the entry shapes produced."
  ([ps args] (simp-lemma-args ps args {}))
  ([ps args {:keys [erase-local?]}]
   (let [;; Accept both `(simp a b)` (flat) and `(simp [a b])` (a single vector) — the latter is the
        ;; common surface form; without flattening, the whole vector would be treated as one arg and
        ;; (mis)elaborated as a term, throwing (and under all_goals that throw is swallowed → the
        ;; tactic silently no-ops).
         args (if (and (= 1 (count args)) (vector? (first args))) (first args) args)
         g (proof/current-goal ps)
         lctx (:lctx g)
        ;; Lean's `simp [*]`: every Prop hypothesis of the goal is a rewrite rule
         prop-hyps (fn []
                     (let [st (tc/attach-lctx (tc/mk-tc-state (:env ps)) lctx)]
                       (keep (fn [[id d]]
                               (when (and (= :local (:tag d))
                                          (try (let [s (tc/cached-whnf st (tc/infer-type st (:type d)))]
                                                 (and (e/sort? s) (= lvl/zero (e/sort-level s))))
                                               (catch clojure.lang.ExceptionInfo _ false)))
                                 (e/fvar id)))
                             (sort-by key lctx))))
         known-name? (fn [a]
                       (or (env/lookup (:env ps) (name/from-string (str a)))
                           ((tactic-fn 'writ.lean.tactic.simp/builtin-simproc?) a)))
        ;; Elab/Tactic/Simp.lean:353-374: wrap a resolved entry with its phase and direction.
         with-origin (fn [x post inv]
                       (cond
                         (not (instance? writ.kernel.expr.Expr x)) ((tactic-fn 'writ.lean.tactic.simp/name-arg-entry) (:env ps) x post inv)
                         (and post (not inv)) x
                         :else {:term x :post post :inv inv}))
        ;; Elab/Tactic/Simp.lean:284-299: a local argument must be a proposition (a let
        ;; declaration cannot be refolded by `←`).
         check-local! (fn [a fid inv]
                        (let [d (get lctx fid)
                              st (tc/attach-lctx (tc/mk-tc-state (:env ps)) lctx)
                              prop? (try (let [s (tc/cached-whnf st (tc/infer-type st (:type d)))]
                                           (and (e/sort? s) (= lvl/zero (e/sort-level s))))
                                         (catch clojure.lang.ExceptionInfo _ true))]
                          (when (and inv (not prop?))
                            (throw (ex-info (str "Elaboration error: simp: "
                                                 (if (:value d)
                                                   (str "Invalid `←` modifier: `" a "` is a let-declaration name to be unfolded")
                                                   (str "Invalid argument: Variable `" a "` is not a proposition or let-declaration")))
                                            {:kind :elab-error :name (str a)})))))
         literal? (fn [a] (or (latest-local-id-by-name lctx a) (known-name? a)
                              ((tactic-fn 'writ.lean.attrs/simp-set) (:env ps) a)))]
     (:out
      (reduce
       (fn [{:keys [star?] :as acc} {:keys [arg post inv erase modified?] :as unit}]
         (if (contains? unit :erase)
          ;; Elab/Tactic/Simp.lean:332-349 simpErase: a local only when locals may be erased —
          ;; `simp_all`, or once `*` added the hypotheses (:430 `eraseLocal || starArg`) —
          ;; otherwise a global declaration (or simproc).
           (let [a erase
                 fid (when (and (symbol? a) (or erase-local? star?)) (latest-local-id-by-name lctx a))]
             (update acc :out conj
                     (cond
                       fid {:erase-fvar fid}
                       (and (symbol? a) (known-name? a)) {:erase (str a)}
                       :else (throw (ex-info (str "Elaboration error: Unknown constant: " a)
                                             {:kind :elab-error :name (str a)})))))
           (let [a arg
                 out
                 (cond
                   (= '* a) (cond
                              modified?
                              (throw (ex-info "Elaboration error: simp: `*` takes no modifier"
                                              {:kind :elab-error}))
                                     ;; simp_all already uses every hypothesis (ignoreStarArg,
                                     ;; Elab/Tactic/Simp.lean:808)
                              erase-local? []
                                     ;; Lean adds the hypotheses with their `.fvar` origins
                              :else (mapv (fn [h] {:term h :post true :inv false :star true}) (prop-hyps)))
                          ;; Lean resolveSimpIdTheorem?: a name that is no local and no constant but
                          ;; a simp set (`register_simp_attr`, writ.lean.attrs/simp-set) means its members.
                   (and (symbol? a) (not (latest-local-id-by-name lctx a))
                        (not (env/lookup (:env ps) (name/from-string (str a))))
                        ((tactic-fn 'writ.lean.attrs/simp-set) (:env ps) a))
                   (if inv
                            ;; Elab/Tactic/Simp.lean:368-370 (Lean 4.36)
                     (throw (ex-info "Elaboration error: simp: Invalid `←` modifier: Cannot be used on a simp extension"
                                     {:kind :elab-error :name (str a)}))
                            ;; Lean pushes the set's own SimpTheorems (Elab/Tactic/Simp.lean:462-466):
                            ;; its members keep their origins and their own erasures; a `↓` on the
                            ;; set itself is ignored (:367-371)
                     [{:simp-set (str a)}])
                          ;; A symbol naming a local hypothesis (newest wins, as Lean's name lookup) is that
                          ;; hypothesis — `simp [h]` rewrites with `h`. Otherwise it is a lemma/def NAME
                          ;; (resolved by simp). This is the ONE canonical way to name things in the tactic DSL.
                   (symbol? a) (if-let [fid (latest-local-id-by-name lctx a)]
                                 (do (check-local! a fid inv)
                                     [(with-origin (e/fvar fid) post inv)])
                                 (do
                                          ;; Lean Elab/Tactic/Simp.lean elabSimpArg resolves
                                          ;; identifiers before constructing the simp context.
                                          ;; Older Init exports derive these Lean declarations on demand.
                                   (when-not (known-name? a)
                                     (throw (ex-info (str "Elaboration error: Unknown constant: " a)
                                                     {:kind :elab-error :name (str a)})))
                                   [(with-origin a post inv)]))
                          ;; A string is NOT a name — the surface elaborator turns it into a `String` literal
                          ;; (a value), which is useless as a simp lemma and silently makes simp a no-op. This
                          ;; is a footgun (esp. for programmatically-built tactics that stringify const names):
                          ;; reject it loudly so the mistake fails fast. Write the name as a symbol.
                   (string? a)
                   (throw (ex-info (str "simp: lemma argument must be a name (symbol) or a proof term, "
                                        "got the string " (pr-str a) " — write it as a symbol, e.g. "
                                        "(simp [" a "]) not (simp [" (pr-str a) "]).")
                                   {:kind :tactic-error :arg a}))
                          ;; Anything else (a compound form) elaborates to a proof term in the goal context.
                   :else [((tactic-fn 'writ.lean.tactic.simp/term-arg-entry) (:env ps) (simp-term-arg ps (:lctx g) a) post inv)])]
             (-> acc (update :out into out) (assoc :star? (or star? (= '* a)))))))
       {:out [] :star? false}
       (simp-arg-units args literal?))))))

(clojure.core/defn- simp-location
  ;; Lean Elab/Tactic/Simp.lean simpLocation/dsimpLocation resolve every name
  ;; before simpGoal/dsimpGoal processes hypotheses, followed by the target.
  [ps args locs opts]
  (let [g (or (proof/current-goal ps)
              (throw (ex-info "Tactic error: No goals" {:kind :tactic-error})))
        ;; Lean mkSimpContext elaborates arguments before simpLocation/dsimpLocation, once:
        ;; its erasure warnings are reported once for all locations.
        lemma-args (simp-lemma-args ps args)
        _ ((tactic-fn 'writ.lean.tactic.simp/report-simp-arg-warnings!) (:env ps) lemma-args opts)
        wildcard? (= ['*] (vec locs))
        target? (or (nil? locs) wildcard? (some #{'⊢} locs))
        ids (if wildcard?
              ((tactic-fn 'writ.lean.tactic.simp/get-nondep-prop-hyps) ps)
              (mapv (fn [loc]
                      (or (latest-local-id-by-name (:lctx g) loc)
                          (throw (ex-info (str "Tactic error: simp at: no hypothesis named " loc)
                                          {:kind :tactic-error :name loc}))))
                    (remove #{'⊢} locs)))]
    (if (:dsimp? opts)
      ((tactic-fn 'writ.lean.tactic.simp/dsimp-goal) ps ids target?)
      ((tactic-fn 'writ.lean.tactic.simp/simp-goal) ps lemma-args opts ids target?))))

(clojure.core/defn- unfold-location
  ;; Lean Elab/Tactic/Unfold.lean evalUnfold: each name in turn, at the location by
  ;; Elab/Tactic/Location.lean withLocation. Named hypotheses are resolved when reached
  ;; (an earlier unfold replaces them); `*` tries the target, then every hypothesis from the
  ;; newest, and fails only when nothing unfolded.
  [ps names locs]
  (when (empty? names)
    (throw (ex-info "Tactic error: unfold: expected at least one declaration" {:kind :tactic-error})))
  (let [attempt (fn [f ps] (try [(f ps) true] (catch clojure.lang.ExceptionInfo _ [ps false])))]
    (reduce
     (fn [ps nm]
       (let [nm (str nm)]
         (cond
           (nil? locs) (basic/unfold-in-goal ps nm)

           (= ['*] (vec locs))
           (let [[ps worked] (attempt #(basic/unfold-in-goal % nm) ps)]
             (if-let [g (proof/current-goal ps)]
               (let [ids (reverse (keep (fn [[id d]] (when (= :local (:tag d)) id)) (:lctx g)))
                     [ps worked]
                     (reduce (fn [[ps worked] id]
                               (if (contains? (:lctx (proof/current-goal ps)) id)
                                 (let [[ps ok] (attempt #(basic/unfold-local-decl % id nm) ps)]
                                   [ps (or worked ok)])
                                 [ps worked]))
                             [ps worked] ids)]
                 (when-not worked
                   (throw (ex-info (str "Tactic error: unfold: did not unfold '" nm "'")
                                   {:kind :tactic-error :declaration nm})))
                 ps)
               ps))

           :else
           (let [ps (reduce (fn [ps h]
                              (let [g (proof/current-goal ps)
                                    id (or (latest-local-id-by-name (:lctx g) h)
                                           (throw (ex-info (str "Tactic error: unfold at: no hypothesis named " h)
                                                           {:kind :tactic-error :name h})))]
                                (basic/unfold-local-decl ps id nm)))
                            ps (remove #{'⊢} locs))]
             (if (some #{'⊢} locs) (basic/unfold-in-goal ps nm) ps)))))
     ps names)))

(clojure.core/defn- elab-apply-arg
  "Lean Elab/Tactic/ElabTerm.lean elabTermForApply: suppress implicit insertion
   for identifiers; postpone term and universe holes until result-type matching.
   `postpone?` is Lean's `mayPostpone`: default instances wait until the caller has
   matched the term against the goal (`basic/synthesize-pending-instances`)."
  ([ps lctx arg] (elab-apply-arg ps lctx arg false))
  ([ps lctx arg postpone?]
   (let [hyp-fid (when (symbol? arg)
                   (latest-local-id-by-name lctx arg))]
     (if hyp-fid
       [ps (e/fvar hyp-fid)]
       (let [form (if (and (symbol? arg)
                           (not (clojure.string/starts-with? (str arg) "?"))
                           (not= '_ arg))
                    (symbol (str "@" arg)) arg)
             {:keys [expr meta-mctx]}
             (elab/elaborate-in-context-collecting
              (:env ps) lctx form nil
              {:initial-meta-mctx (:meta-mctx ps)
               :next-id-start (max 1000000 (:next-id ps 1))
               :postpone-defaults? postpone?})
             next-id (inc (reduce max (:next-id ps 1)
                                  (concat (keys (:decls meta-mctx))
                                          (keys (:level-depth meta-mctx)))))]
         [(assoc ps :meta-mctx meta-mctx :next-id next-id) expr])))))

(clojure.core/defn- do-rewrite-one
  "Lean Elab/Tactic/Rewrite.lean withRWRulesSeq: local identifiers take
   precedence; definition identifiers try their equation theorems in order."
  [ps reverse? spec hyp-id cfg]
  (let [g (proof/current-goal ps)
        hyp-fid (when (symbol? spec)
                  (latest-local-id-by-name (:lctx g) spec))
        equations (when (and (symbol? spec) (not hyp-fid))
                    (eqns/get-eqns-for? (:env ps) (name/from-string (str spec))))
        rewrite-one (fn [spec]
                      (let [fresh-start (:next-id ps)
                            [ps term] (if hyp-fid [ps (e/fvar hyp-fid)]
                                          (elab-apply-arg ps (:lctx g) spec))]
                        (basic/rewrite-lemma ps term reverse? hyp-id fresh-start cfg)))]
    (if-not (some? equations)
      (rewrite-one spec)
      (loop [remaining equations]
        (if-let [equation (first remaining)]
          (let [attempt (try {:state (binding [meta/*transparency* :reducible]
                                       (rewrite-one (symbol (name/->string equation))))}
                             (catch clojure.lang.ExceptionInfo ex
                               (if (= :tactic-error (:kind (ex-data ex)))
                                 {:error ex} (throw ex))))]
            (if-let [state (:state attempt)] state (recur (next remaining))))
          (throw (ex-info (str "Tactic error: failed to rewrite using equation theorems for " spec)
                          {:kind :tactic-error :definition spec})))))))

(declare latest-local-id-by-name)

(clojure.core/defn- do-rewrite
  "Lean Elab/Tactic/Rewrite.lean evalRewriteSeq and Location.lean withLocation:
   each rule runs at each selected local, then the target; wildcard skips mismatches."
  [ps args]
  (let [[cfg args] (if (map? (first args)) [(first args) (rest args)] [{} args])
        cfg (basic/check-rewrite-config cfg)
        [rules location] (split-with #(not= 'at %) args)
        locs (when (seq location) (vec (rest location)))
        _ (when (and location (seq location) (empty? locs))
            (throw (ex-info "Tactic error: rewrite: empty location" {:kind :tactic-error})))
        toks (if (vector? (first rules)) (seq (first rules)) (seq rules))
        at-rule
        (fn [ps reverse? spec]
          (let [at-local (fn [ps loc]
                           (let [fid (latest-local-id-by-name (:lctx (proof/current-goal ps)) loc)]
                             (when-not fid
                               (throw (ex-info (str "Tactic error: rewrite: unknown local " loc)
                                               {:kind :tactic-error})))
                             (do-rewrite-one ps reverse? spec fid cfg)))]
            (if (= ['*] locs)
              (let [attempt (fn [ps f]
                              (try [(f ps) true]
                                   (catch clojure.lang.ExceptionInfo ex
                                     (if (= :tactic-error (:kind (ex-data ex))) [ps false] (throw ex)))))
                    ids (mapv key (reverse (red/lctx-decls (:lctx (proof/current-goal ps)))))
                    [ps worked?] (attempt ps #(do-rewrite-one % reverse? spec nil cfg))
                    [ps worked?] (reduce (fn [[ps worked?] fid]
                                           (let [[ps ok?] (attempt ps #(do-rewrite-one % reverse? spec fid cfg))]
                                             [ps (or worked? ok?)]))
                                         [ps worked?] ids)]
                (when-not worked?
                  (throw (ex-info "Tactic error: rewrite: no matching occurrence" {:kind :tactic-error})))
                ps)
              (let [ps (reduce at-local ps (remove #{'⊢ '|-} locs))]
                (if (or (nil? locs) (some #{'⊢ '|-} locs))
                  (do-rewrite-one ps reverse? spec nil cfg) ps)))))]
    (loop [ps ps toks toks]
      (if-not (seq toks) ps
              (let [rev? (boolean (#{'<- '←} (first toks)))
                    spec (if rev? (second toks) (first toks))]
                (recur (at-rule ps rev? spec) (if rev? (drop 2 toks) (rest toks))))))))

(clojure.core/defn- latest-local-id-by-name
  [lctx local-name]
  (:id (red/find-from-user-name? lctx local-name)))

(clojure.core/defn- get-case-goal
  "Lean BuiltinTactic.lean getCaseGoals/findTag?: exact, suffix, then prefix."
  [ps tag]
  (let [gs (:goals ps)
        tagged (fn [id] (some-> (proof/mvar-user-name ps id) name/->string))
        tag (some-> tag str)
        gid (if tag
              (or (some #(when (= tag (tagged %)) %) gs)
                  (some #(when (some-> (tagged %) (clojure.string/ends-with? (str "." tag))) %) gs)
                  (some #(when (some-> (tagged %) (clojure.string/starts-with? (str tag "."))) %) gs))
              (first gs))]
    (or gid (throw (ex-info (str "Tactic error: case tag not found: " tag) {:kind :tactic-error})))))

(clojure.core/defn- rename-branch-locals
  "Lean RenameInaccessibles.lean renameInaccessibles (rename_i, case tag x…)."
  [ps gid fields names]
  (when (> (count names) (count fields))
    (throw (ex-info "Tactic error: too many variable names provided" {:kind :tactic-error})))
  (let [lctx (reduce (fn [ctx [fid nm]]
                       (if (or (nil? fid) (= '_ nm)) ctx
                           (-> ctx (assoc-in [fid :name] (name/binder nm))
                               (assoc-in [fid :inaccessible] false)
                               (update fid dissoc :user-name-scope))))
                     (proof/mvar-lctx ps gid) (map vector fields names))]
    (update ps :meta-mctx meta/set-expr-mvar-lctx gid lctx)))

(clojure.core/defn- eval-case
  "Lean BuiltinTactic.lean evalCase: select a tag, rename trailing inaccessibles,
   and close it. Local :inaccessible flags represent macro-scope differences."
  [ps tag names body]
  (let [gs (:goals ps)
        gid (get-case-goal ps tag)
        fields (mapv key (filter (comp :inaccessible val)
                                 (sort-by key (proof/mvar-lctx ps gid))))
        ps (-> (rename-branch-locals ps gid (take-last (count names) fields) names)
               (assoc :goals [gid])
               (proof/set-mvar-user-name gid (name/anonymous)))
        ps (reduce run-tactic ps body)]
    (when (seq (:goals ps))
      (throw (ex-info "Tactic error: case body did not close its goals" {:kind :tactic-error})))
    (assoc ps :goals (filterv #(and (not= gid %) (not (proof/mvar-assigned? ps %))) gs))))

(clojure.core/defn- eval-case'
  "Lean Elab/Tactic/BuiltinTactic.lean evalCase': keep residual goals, restoring
   the selected tag when exactly one remains (Lean v4.33.1)."
  [ps tag names body]
  (let [ps (proof/prune-solved-goals ps)
        gid (get-case-goal ps tag)
        tail (filterv #(not= gid %) (:goals ps))
        tag (proof/mvar-user-name ps gid)
        fields (mapv key (filter (comp :inaccessible val)
                                 (sort-by key (proof/mvar-lctx ps gid))))
        ps (-> (rename-branch-locals ps gid (take-last (count names) fields) names)
               (assoc :goals [gid]))
        ps (proof/prune-solved-goals (reduce run-tactic ps body))
        ps (if (= 1 (count (:goals ps)))
             (proof/set-mvar-user-name ps (first (:goals ps)) tag) ps)]
    (proof/prune-solved-goals (update ps :goals into tail))))

(clojure.core/defn- eval-trace-state
  "Lean Elab/Tactic/BuiltinTactic.lean evalTraceState (v4.33.1)."
  [ps]
  (println (proof/format-goals (proof/prune-solved-goals ps)))
  ps)

(clojure.core/defn- eval-alts
  "Lean Elab/Tactic/Induction.lean evalAlts.applyAltStx: cases names explicit
   fields in order; @ includes implicit fields. Induction retains its IH order."
  [ps alts tail original-fids]
  (let [ps (reduce (fn [ps alt]
                     (let [[pattern & body] alt
                           [tag & names] (if (sequential? pattern) pattern [pattern])
                           ;; Clojure reads @step as (clojure.core/deref step).
                           ;; This is Lean's alternative explicit modifier.
                           explicit? (and (sequential? tag) (= 2 (count tag))
                                          (contains? #{'clojure.core/deref 'deref} (first tag)))
                           tag (if explicit? (second tag) tag)
                           tag (if (nil? tag) "nil" tag)
                           gid (get-case-goal ps tag)
                           branch (some #(when (= gid (:goal-id %)) %)
                                        (::basic/case-branches (meta ps)))
                           fields (if branch
                                    ;; Lean evalAlts.applyAltStx names explicit fields
                                    ;; unless @ is supplied. Eliminated explicit fields
                                    ;; still consume a name, preserving older locals.
                                    (let [ctor (env/lookup! (:env ps) (:ctor-name branch))
                                          infos (loop [ty (:type ctor) i 0 out []]
                                                  (if (e/forall? ty)
                                                    (recur (e/forall-body ty) (inc i)
                                                           (if (>= i (:num-params ctor))
                                                             (conj out (e/forall-info ty)) out)) out))]
                                      (mapv (fn [[_ fid]]
                                              (when (and fid (not (contains? original-fids fid))
                                                         (get-in (proof/mvar-lctx ps gid) [fid :inaccessible])) fid))
                                            (filter (fn [[info _]] (or explicit? (= :default info)))
                                                    (map vector infos (:field-fvars branch)))))
                                    (mapv key (filter (fn [[fid d]]
                                                        (and (:inaccessible d)
                                                             (not (contains? original-fids fid))))
                                                      (sort-by (fn [[fid d]] [(boolean (:is-ih d)) fid])
                                                               (proof/mvar-lctx ps gid)))))
                           _ (when (> (count names) (count fields))
                               (throw (ex-info (str "Tactic error: Too many variable names provided at alternative `"
                                                    tag "`: " (count names) " provided, but "
                                                    (count fields) " expected")
                                               {:kind :tactic-error :alternative tag
                                                :provided (count names) :expected (count fields)})))
                           ps (rename-branch-locals ps gid (take (count names) fields) names)]
                       (eval-case ps tag [] body)))
                   ps alts)]
    (when (some #(not (contains? (set tail) %)) (:goals ps))
      (throw (ex-info "Tactic error: missing constructor alternatives" {:kind :tactic-error})))
    ps))

(clojure.core/defn- intro-inaccessible [ps]
  ;; Lean Meta/Tactic/Intro.lean intro1 (vs intro1P): hygienic local names.
  (let [nm (str "a✝" (:next-id ps))
        ps (basic/intro ps nm)
        g (proof/current-goal ps)
        fid (latest-local-id-by-name (:lctx g) nm)]
    (update ps :meta-mctx meta/set-expr-mvar-lctx (:id g)
            (assoc-in (:lctx g) [fid :inaccessible] true))))

(clojure.core/defn- intro-names [ps names]
  (reduce (fn [ps nm]
            (if (= '_ nm) (intro-inaccessible ps) (basic/intro ps (str nm))))
          ps names))

(clojure.core/defn- term-arg
  "The one term of `apply`/`exact`/`refine`: Lean parses `apply f a b` as `apply (f a b)`,
   so `(apply f a b)` is `(apply (f a b))` — not `f` with the rest ignored."
  [args]
  (if (next args) (apply list args) (first args)))

(def ^:private builtin-tactics
  {'rfl        (fn [ps _] (basic/rfl ps))
   'assumption (fn [ps _] (basic/assumption ps))
   'constructor (fn [ps _] (basic/constructor ps))
   'exfalso   (fn [ps _] (basic/exfalso ps))
   'contradiction (fn [ps _] (basic/contradiction ps))
   'left      (fn [ps _] (basic/left ps))
   'right     (fn [ps _] (basic/right ps))
   'exact?    (fn [ps _] (basic/exact? ps))
   'exact     (fn [ps args]
                (basic/exact-form ps (term-arg args)))
   ;; Init/Tactics.lean: macro "sorry" : tactic => `(tactic| exact sorry);
   ;; `admit` is a synonym for `sorry`.
   'sorry     (fn [ps _] (basic/exact-form ps 'sorry))
   'admit     (fn [ps _] (basic/exact-form ps 'sorry))
   'refine    (fn [ps args]
                (basic/refine ps (term-arg args)))
   'refine'   (fn [ps args]
                (basic/refine-prime ps (term-arg args)))
   'specialize (fn [ps args]
                 ;; Lean spelling `specialize h a b` and the applied form
                 ;; `specialize (h a b)` both mean: elaborate `(h a b)`.
                 (basic/specialize ps (if (next args)
                                        (apply list args)
                                        (first args))))
   'change    (fn [ps args]
                (let [new-type (first args)]
                  (if (= 'at (second args))
                    (let [locs (vec (drop 2 args))]
                      (when (empty? locs)
                        (throw (ex-info "change: expected at least one local name after `at`"
                                        {:kind :tactic-error :args args})))
                      (reduce (fn [ps loc]
                                (let [g (proof/current-goal ps)
                                      fid (latest-local-id-by-name (:lctx g) loc)]
                                  (when-not fid
                                    (throw (ex-info (str "change: unknown local '" loc "'")
                                                    {:kind :tactic-error :local loc})))
                                  (basic/change-local ps fid new-type)))
                              ps
                              locs))
                    (basic/change ps new-type))))
   'show      (fn [ps args]
                (basic/show ps (first args)))
   'omega     (fn [ps _] ((tactic-fn 'writ.lean.tactic.omega/omega) ps))
   'ac_rfl    (fn [ps _] ((tactic-fn 'writ.lean.tactic.ac/ac-rfl) ps))
      'have      (fn [ps args]
                ;; (have name type)             — introduce `name : type` as a proof subgoal.
                ;; (have name type proof)       — existing compact Ansatz spelling of Lean
                ;;                                `have name : type := proof`.
                ;; (have name type := proof)    — Lean-like explicit-type spelling.
                ;; (have name := proof)         — Lean-like inferred-type spelling.
                (let [hyp-name (str (first args))
                      argc (count args)]
                  (cond
                    (and (= argc 3) (= ':= (second args)))
                    (basic/have-infer-tac ps hyp-name (nth args 2))

                    (and (= argc 4) (= ':= (nth args 2)))
                    (let [g (proof/current-goal ps)
                          hyp-type (elab/elaborate-in-context (:env ps) (:lctx g) (second args) nil {:type-position true})]
                      (basic/exact-form (basic/have-tac ps hyp-name hyp-type) (nth args 3)))

                    (>= argc 2)
                    (let [g (proof/current-goal ps)
                          hyp-type (elab/elaborate-in-context (:env ps) (:lctx g) (second args) nil {:type-position true})
                          ps' (basic/have-tac ps hyp-name hyp-type)]
                      (if (>= argc 3)
                        ;; have-tac made the type-subgoal the current goal (sub1 first); close it with the
                        ;; proof term, leaving the body goal current.
                        (basic/exact-form ps' (nth args 2))
                        ps'))

                    :else
                    (throw (ex-info "have: expected (have name type), (have name type proof), or (have name := proof)"
                                    {:kind :tactic-error :args args})))))
   'replace   (fn [ps args]
                ;; Lean-style `replace`: `have` the new declaration, then try to clear the old local
                ;; with the same user-facing name from the body goal.
                (let [hyp-name (str (first args))
                      argc (count args)
                      g (proof/current-goal ps)
                      old-fid (latest-local-id-by-name (:lctx g) hyp-name)]
                  (cond
                    (and (= argc 3) (= ':= (second args)))
                    (basic/replace-infer-tac ps old-fid hyp-name (nth args 2))

                    (and (= argc 4) (= ':= (nth args 2)))
                    (let [hyp-type (elab/elaborate-in-context (:env ps) (:lctx g) (second args) nil {:type-position true})]
                      (basic/replace-tac ps old-fid hyp-name hyp-type (nth args 3)))

                    (>= argc 2)
                    (let [hyp-type (elab/elaborate-in-context (:env ps) (:lctx g) (second args) nil {:type-position true})]
                      (if (>= argc 3)
                        (basic/replace-tac ps old-fid hyp-name hyp-type (nth args 2))
                        (basic/replace-tac ps old-fid hyp-name hyp-type)))

                    :else
                    (throw (ex-info "replace: expected (replace name type), (replace name type proof), or (replace name := proof)"
                                    {:kind :tactic-error :args args})))))
   ;; Lean 4 `simp only [...]` / `simp_all only [...]`: a leading `only` token strips the default
   ;; @[simp] corpus, using ONLY the given lemmas (+ reflexive-closer builtins). See simp/simp opts.
   'simp      (fn [ps args]
                ;; Lean SimpArith.lean adds +arith to simp's simproc config.
                ;; Omega reconstructs closed proofs, not normalization equalities;
                ;; keep this known gap explicit until arithmetic simprocs exist.
                (when (some #{'+arith} args)
                  (throw (ex-info "Tactic error: simp +arith: arithmetic normalization simprocs are not implemented"
                                  {:kind :tactic-error :config '+arith})))
                (let [only? (= 'only (first args))
                      args (if only? (rest args) args)
                      [args locs] (split-with #(not= 'at %) args)]
                  (if (seq locs)
                    (simp-location ps args (rest locs) {:only? only?})
                    (let [lemma-args (simp-lemma-args ps args)]
                      ((tactic-fn 'writ.lean.tactic.simp/report-simp-arg-warnings!) (:env ps) lemma-args {:only? only?})
                      ((tactic-fn 'writ.lean.tactic.simp/simp) ps lemma-args {:only? only?})))))
   'simp_all  (fn [ps args]
                (let [only? (= 'only (first args))
                      args  (if only? (rest args) args)
                      _ (when (some #{'at} args)
                          (throw (ex-info "Tactic error: simp_all does not accept locations" {:kind :tactic-error})))]
                  (cond
                    ;; Elab/Tactic/Simp.lean:808 simp_all: eraseLocal := true, `*` ignored
                    (seq args)
                    ;; reported once, before any round can close the goal
                    (let [lemma-args (simp-lemma-args ps args {:erase-local? true})]
                      ((tactic-fn 'writ.lean.tactic.simp/report-simp-arg-warnings!) (:env ps) lemma-args {:only? only?})
                      ((tactic-fn 'writ.lean.tactic.simp/simp-all) ps lemma-args {:only? only?}))
                    only?      ((tactic-fn 'writ.lean.tactic.simp/simp-all) ps [] {:only? true})
                    :else      ((tactic-fn 'writ.lean.tactic.simp/simp-all) ps))))
   'dsimp     (fn [ps args]
                (let [only? (= 'only (first args))
                      args (if only? (rest args) args)
                      [args locs] (split-with #(not= 'at %) args)]
                  (simp-location ps args (when (seq locs) (rest locs)) {:dsimp? true :only? only?})))
   'intro     (fn [ps args] (if (seq args) (intro-names ps args) (intro-inaccessible ps)))
   'intros    (fn [ps args]
                (if (seq args) (intro-names ps args)
                    (loop [ps ps]
                      (let [g (proof/current-goal ps)]
                        (if (and g (e/forall? (#'basic/whnf-in-goal ps (:lctx g) (:type g))))
                          (recur (intro-inaccessible ps)) ps)))))
   'rename_i  (fn [ps names]
                ;; Lean RenameInaccessibles.lean renameInaccessibles: consume the
                ;; newest inaccessible or shadowed locals, with names in context order.
                (let [g (or (proof/current-goal ps)
                            (throw (ex-info "Tactic error: No goals" {:kind :tactic-error})))
                      [fields _] (reduce (fn [[ids seen] [fid d]]
                                           [(cond-> ids
                                              (or (:inaccessible d) (contains? seen (red/user-name-key d)))
                                              (conj fid))
                                            (conj seen (red/user-name-key d))])
                                         [[] #{}] (reverse (sort-by key (:lctx g))))]
                  (if (every? #{'_} names) ps
                      (rename-branch-locals ps (:id g)
                                            (reverse (take (count names) fields)) names))))
   ;; Lean evalApplyLikeTactic: elaborate postponing default instances, apply, then
   ;; synthesizeSyntheticMVarsNoPostponing — `(apply (Exists.intro 0))` on an Int goal
   ;; gives the numeral Int, not the Nat default.
   'apply     (fn [ps args]
                (let [g (proof/current-goal ps)
                      from-id (max 1000000 (:next-id ps 1))
                      [ps' term] (elab-apply-arg ps (:lctx g) (term-arg args) true)]
                  (basic/synthesize-pending-instances (basic/apply-tac ps' term) from-id (:lctx g))))
   ;; Lean 4 `funext` tactic (Init/NotationExtra.lean): a macro over `apply funext; intro`. Proves a
   ;; function-equality goal `f = g` by function extensionality (∀x, f x = g x → f = g):
   ;;   (funext)        => repeat (apply funext; intro)        — peel all function binders
   ;;   (funext x)      => apply funext; intro x
   ;;   (funext x y …)  => apply funext; intro x; funext y …
   'funext    (fn [ps args]
                (if (seq args)
                  (reduce (fn [ps x] (basic/intros (basic/apply-funext ps) [(str x)])) ps args)
                  (loop [ps ps i 0]
                    (if (>= i 64) ps
                        (if-let [ps' (try (basic/intro (basic/apply-funext ps)) (catch Exception _ nil))]
                          (recur ps' (inc i)) ps)))))
   ;; Lean 4's two tactics, faithfully split (Init/Tactics.lean rwSeq — `rw` ≡ `rewrite; try (with_reducible rfl)`):
   ;;   (rewrite h) / (rewrite <- lemma) / (rewrite (lemma a b)) — rewrite ONLY, leaves the goal.
   ;;   (rw …)                                                   — rewrite, then `try (with_reducible rfl)`.
   'rewrite   (fn [ps args] (do-rewrite ps args))
   'rw        (fn [ps args]
                ;; Init/Tactics.lean rwSeq: `rewrite …; try (with_reducible rfl)`. The closing
                ;; reflexivity unfolds only reducible definitions, so a goal such as
                ;; `65536 + (n - 65536) = n` stays open, as in Lean.
                (let [ps' (do-rewrite ps args)]
                  (if (seq (:goals ps'))
                    (basic/try-tac ps' #(binding [meta/*transparency* :reducible] (basic/rfl %)))
                    ps')))
   ;; Init/Tactics.lean `with_reducible tacs`: run the tactics at reducible transparency
   ;; (meta/*transparency*, which `rfl` and the meta-level unifier follow)
   'with_reducible (fn [ps args]
                     (binding [meta/*transparency* :reducible] (reduce run-tactic ps args)))
   'rcases    (fn [ps args]
                (let [[term & pats] args
                      pat (if (= 'with (first pats)) (second pats) (first pats))
                      g (proof/current-goal ps)
                      expr (elab/elaborate-in-context (:env ps) (:lctx g) term)]
                  (basic/rcases-term ps expr pat)))
   'obtain    (fn [ps args]
                ;; Lean RCases.lean evalObtain: type ascription supplies the
                ;; expected type before destructing the supplied value.
                (let [[pat & args] args
                      typed? (= :- (first args))
                      ty (when typed? (second args))
                      args (if typed? (drop 2 args) args)]
                  (when-not (and (= := (first args)) (= 2 (count args)))
                    (throw (ex-info "Tactic error: obtain: expected pattern [:- type] := term"
                                    {:kind :tactic-error :args args})))
                  ;; RCases.lean evalObtain/generalizeExceptFVar: keep a local
                  ;; target itself, so cases substitutes its constructor in the goal.
                  (let [g (proof/current-goal ps)
                        ty (when typed?
                             (elab/elaborate-in-context (:env ps) (:lctx g) ty nil {:type-position true}))
                        term (elab/elaborate-in-context (:env ps) (:lctx g) (second args) ty)]
                    (basic/rcases-term ps term pat))))
   'trivial   (fn trivial [ps _]
                ;; Init/Tactics.lean trivial macro alternatives (last rule first).
                (let [attempt (fn [f]
                                (try (f ps)
                                     (catch clojure.lang.ExceptionInfo ex
                                       (if (= :tactic-error (:kind (ex-data ex))) nil
                                           (throw ex)))))
                      apply-name (fn [ps nm]
                                   (basic/apply-tac ps (e/const' (name/from-string nm) [])))]
                  (or (attempt #(let [ps (apply-name % "And.intro")
                                      outer (vec (rest (:goals %)))
                                      gs (remove (set outer) (:goals ps))
                                      ps (reduce (fn [ps gid]
                                                   (trivial (assoc ps :goals [gid]) nil)) ps gs)]
                                  (assoc ps :goals outer)))
                      (attempt #(apply-name % "True.intro"))
                      (attempt #(let [g (proof/current-goal %)
                                      env (:env %)
                                      st (tc/attach-lctx (tc/mk-tc-state env) (:lctx g))
                                      prop (:type g)
                                      dec (e/app (e/const' (name/from-string "Decidable") []) prop)
                                      inst (instance/synthesize* st env (instance/index-for env) dec 0)
                                      bt (e/const' (name/from-string "Bool.true") [])]
                                  ;; Decide in the local context (decide/decide
                                  ;; currently synthesizes in an empty context).
                                  (when-not (and inst
                                                 (tc/is-def-eq st
                                                               (e/app* (e/const' (name/from-string "Decidable.decide") []) prop inst)
                                                               bt))
                                    (throw (ex-info "Tactic error: trivial: decide failed"
                                                    {:kind :tactic-error})))
                                  (basic/exact %
                                               (e/app* (e/const' (name/from-string "of_decide_eq_true") []) prop inst
                                                       (e/app* (e/const' (name/from-string "Eq.refl") [(lvl/succ lvl/zero)])
                                                               (e/const' (name/from-string "Bool") []) bt)))))
                      (attempt basic/contradiction)
                      (attempt basic/rfl)
                      (attempt basic/assumption)
                      (throw (ex-info "Tactic error: trivial failed" {:kind :tactic-error})))))
   'cases     (fn [ps args]
                ;; (cases h)      — case-split on hypothesis `h` (by name)
                ;; (cases hp e)   — faithful `cases hp : e`: substitute inductive discriminant `e`,
                ;;                  adding `hp : e = ctor …` per branch (Lean's idiom)
                (let [[args alts] (split-with #(not= :with %) args)
                      rest-args (rest args)
                      tail (vec (rest (:goals ps)))
                      original-fids (set (keys (:lctx (proof/current-goal ps))))
                      result
                      (if (seq rest-args)
                        (let [hname (str (first args))
                              g (proof/current-goal ps)
                              cond-expr (elab/elaborate-in-context (:env ps) (:lctx g) (first rest-args))]
                          (basic/cases-eq ps cond-expr hname))
                        (let [nm (str (first args))
                              fid (latest-local-id-by-name (:lctx (proof/current-goal ps)) nm)]
                          (basic/cases ps fid)))]
                  (if (seq alts) (eval-alts result (rest alts) tail original-fids) result)))
   'generalize (fn [ps args]
                 ;; (generalize x h e) — Lean's `generalize h : e = x`: abstract term `e` in the goal
                 ;; as fresh var `x` (+ hyp `h : e = x`), so `cases`/`induction` can split a NESTED
                 ;; scrutinee (the RAWREC case).
                 (let [xname (str (first args))
                       hname (str (second args))
                       g (proof/current-goal ps)
                       e-expr (elab/elaborate-in-context (:env ps) (:lctx g) (nth args 2))]
                   (basic/generalize ps e-expr xname hname)))
   'induction (fn [ps args]
                ;; (induction x) or (induction x generalizing acc …) — Lean's `generalizing`:
                ;; revert the named hyps INTO the goal first (so the induction motive becomes
                ;; ∀ acc…, P x and the IH is the ∀-quantified `∀ acc…, P tail` foldl proofs need),
                ;; do induction on x, then re-intro acc… in every resulting case.
                (let [[args alts] (split-with #(not= :with %) args)
                      tail (vec (rest (:goals ps)))
                      original-fids (set (keys (:lctx (proof/current-goal ps))))
                      find-fid (fn [ps nm]
                                 (latest-local-id-by-name (:lctx (proof/current-goal ps)) nm))
                      gen? (= 'generalizing (second args))
                      gen-syms (when gen? (vec (drop 2 args)))
                      gen-ids (mapv (fn [sym]
                                      (or (find-fid ps (str sym))
                                          (throw (ex-info "Tactic error: unknown generalizing variable"
                                                          {:kind :tactic-error :variable sym})))) gen-syms)
                      ps (basic/induction ps (find-fid ps (str (first args))) gen-ids)]
                  (if (seq alts) (eval-alts ps (rest alts) tail original-fids) ps)))
   'whnf      (fn [ps _args] (basic/whnf-goal ps))
   'delta     (fn [ps args]
                (basic/delta-in-goal ps (mapv str args)))
   'unfold    (fn [ps args]
                (let [[names locs] (split-with #(not= 'at %) args)]
                  (unfold-location ps names (when (seq locs) (rest locs)))))
   'by_cases  (fn [ps args]
                (let [[hname form] (if (= ':- (second args))
                                     [(str (first args)) (nth args 2)]
                                     [nil (first args)])
                      g (proof/current-goal ps)
                      expr (elab/elaborate-in-context (:env ps) (:lctx g) form)
                      st (tc/attach-lctx (tc/mk-tc-state (:env ps)) (:lctx g))
                      ty (tc/infer-type st expr)]
                  (if (tc/is-def-eq st ty (e/const' (name/from-string "Bool") []))
                    (basic/by-cases ps expr (or hname "hc"))
                    (basic/by-cases-prop ps expr (or hname "h")))))
   ;; Combinators — these receive inner tactic forms as s-expressions
   'try       (fn [ps args]
                ;; (try (tactic args)) — try the inner tactic; on failure, leave state unchanged
                (basic/try-tac ps (fn [ps'] (reduce run-tactic ps' args))))
   'all_goals (fn [ps args]
                ;; (all_goals (tactic args)) — apply inner tactic to every open goal
                (basic/all-goals ps (fn [ps'] (reduce run-tactic ps' args))))
   'any_goals (fn [ps args] (basic/any-goals ps #(reduce run-tactic % args)))
   ;; Init/Tactics.lean `repeat seq` = first | (seq; repeat seq) | skip: run the tactic sequence
   ;; until it fails (bounded, and stopping when it no longer changes the goals)
   'repeat    (fn [ps args] (basic/repeat-tac ps #(reduce run-tactic % args)))
   'trace_state (fn [ps _args] (eval-trace-state ps))
   'case'     (fn [ps args]
                (let [[pattern & body] args
                      [tag & names] (if (sequential? pattern) pattern [pattern])]
                  (eval-case' ps (if (nil? tag) "nil" tag) names body)))
   'case      (fn [ps args]
                (let [[pattern & body] args
                      [tag & names] (if (sequential? pattern) pattern [pattern])]
                  (eval-case ps (if (nil? tag) "nil" tag) names body)))
   'next      (fn [ps args]
                (let [names (if (vector? (first args)) (first args) [])
                      body (if (vector? (first args)) (rest args) args)]
                  (eval-case ps nil names body)))
   'first     (fn [ps args]
                ;; (first (tac1 args) (tac2 args) ...) — try each tactic in order
                (apply basic/first-tac ps
                       (map (fn [tac-form] (fn [ps'] (run-tactic ps' tac-form))) args)))
   'and_then  (fn [ps args]
                ;; (and_then (tac1 args) (tac2 args) ...) — run tac1, then apply remaining tactics to all goals
                ;; Semantics of Lean 4's <;> operator
                (let [tail (vec (rest (:goals ps)))
                      ps' (run-tactic (assoc ps :goals (vec (take 1 (:goals ps)))) (first args))
                      ps' (basic/all-goals ps' #(reduce run-tactic % (rest args)))]
                  (update ps' :goals into (remove #(proof/mvar-assigned? ps' %) tail))))
   (symbol "<;>") (fn [ps args] (run-tactic ps (cons 'and_then args)))
   ;; Decision procedures
   'decide    (fn [ps _args]
                ((tactic-fn 'writ.lean.tactic.decide/decide) ps))
                        'solve_by_elim (fn [ps args]
                    ;; Lean 4 `solve_by_elim [lemmas]`: backtracking apply over the hypotheses PLUS
                    ;; the given lemma set. We resolve each lemma arg to a TERM the way `apply` does
                    ;; (bare symbol → `@`-explicit elaboration; compound form → elaborate in context),
                    ;; then hand the term vector to basic/solve-by-elim as extra apply-candidates.
                    ;; Closes e.g. the `induction h` (List.Perm) cases by applying the Perm
                    ;; constructors (nil/cons/swap/trans) + assumption on the IHs.
                    (let [g (proof/current-goal ps)
                          flat (if (and (= 1 (count args)) (vector? (first args))) (first args) args)
                          [ps' lemmas] (reduce (fn [[p acc] a]
                                                 (let [[p' t] (elab-apply-arg p (:lctx g) a)]
                                                   [p' (conj acc t)]))
                                               [ps []] flat)]
                      (if (seq lemmas)
                        (basic/solve-by-elim ps' 6 lemmas)
                        (basic/solve-by-elim ps'))))
   'split_ifs (fn [ps _args] (basic/split-ifs ps))
   'split     (fn [ps args]
                ;; Lean Elab/Tactic/Split.lean evalSplit accepts one location.
                (cond
                  (empty? args) (basic/split-tac ps)
                  (and (= 'at (first args)) (= 2 (count args)))
                  (cond
                    (= '* (second args)) (basic/split-at-wildcard ps)
                    (#{'⊢ '|-} (second args)) (basic/split-tac ps)
                    :else (let [fid (latest-local-id-by-name (:lctx (proof/current-goal ps)) (second args))]
                            (when-not fid
                              (throw (ex-info "Tactic error: split: unknown hypothesis" {:kind :tactic-error})))
                            (basic/split-local-decl ps fid)))
                  :else (throw (ex-info "Tactic error: split: expected a single location" {:kind :tactic-error}))))
   'clear     (fn [ps args]
                (let [fid (latest-local-id-by-name (:lctx (proof/current-goal ps)) (first args))]
                  (basic/clear ps fid)))
   'revert    (fn [ps args]
                (let [fid (latest-local-id-by-name (:lctx (proof/current-goal ps)) (first args))]
                  (basic/revert ps fid)))
   'subst     (fn [ps args]
                ;; (subst h) — Lean's `subst h`: given `h : x = e` / `e = x`, eliminate the variable.
                (reduce (fn [ps arg]
                          (let [fid (latest-local-id-by-name (:lctx (proof/current-goal ps)) (str arg))]
                            (basic/subst ps fid)))
                        ps args))
   'subst_vars (fn [ps _args]
                 ;; (subst_vars) — Lean's `subst_vars`: subst every variable-equality hypothesis.
                 (basic/subst-vars ps))})

;; Initialize registry with built-in tactics
(when (empty? @tactic-registry)
  (reset! tactic-registry builtin-tactics))

(declare run-tactic)

(clojure.core/defn- run-tactic-reporting
  "A top-level tactic step. Lean reports a failing tactic with the goals it ran on, so the
   error carries them (message and :goal-state); nested failures inside combinators such as
   `first`/`try` are left to those combinators."
  [ps tac]
  (try
    (run-tactic ps tac)
    (catch clojure.lang.ExceptionInfo ex
      (if (or (:goal-state (ex-data ex)) (proof/solved? ps))
        (throw ex)
        (let [goals (proof/format-goals ps)]
          (throw (ex-info (str (ex-message ex) "\n" goals)
                          (assoc (ex-data ex) :goal-state goals :failed-tactic tac) ex)))))
    ;; Lean's maxRecDepth (Core.lean throwMaxRecDepthAt): a runtime exception, which `try` and
    ;; `first` do not catch (try-tac catches Exception only), reported with its message and the
    ;; goals. Jolt signals it as a StackOverflowError (JOLT_STACK_LIMIT).
    (catch StackOverflowError ex
      (let [goals (proof/format-goals ps)]
        (throw (ex-info (str "maximum recursion depth has been reached\n" goals)
                        {:kind :tactic-error :limit :max-rec-depth :goal-state goals :failed-tactic tac}
                        ex))))))

(def ^:private equation-tactics
  "Tactics whose definition arguments request the definition's equations (Lean: simp/dsimp args →
   mkSimpEntryOfDeclToUnfold → getEqnsFor?; rw → getEqnsFor?; grind [f] → getEqnsFor?)."
  '#{simp simp_all dsimp rewrite rw grind})

(clojure.core/defn- realize-tactic-equations
  "Realize the equations a tactic requests into the proof's env before it runs (Lean realizes a
   reserved equation name on first use, ReservedNameAction / getEqnsFor?): the lazily realized
   definitions named as arguments of an equation-consuming tactic (getEqnsFor?), the unfold
   equation of a recursive definition `unfold` names (getUnfoldEqnFor?), and every reserved name
   the tactic mentions (`f.eq_<i>`, `f.eq_def`, `f.eq_unfold`, a matcher's `m.eq_<i>`). The new
   declarations are recorded in `:realized-decls`, so a matcher split that restarts from the
   session env carries them over; they reach the session env with the proof."
  [ps tac]
  (if-not (seq? tac)
    ps
    (let [syms (filter #(or (symbol? %) (string? %)) (tree-seq coll? seq (rest tac)))
          ps (elab-eqns/realize-requested
              ps (if (contains? equation-tactics (first tac))
                   syms
                   (filter #(re-find #"\.(eq_\d+|eq_def|eq_unfold|splitter)$" (str %)) syms)))]
      ;; Lean `unfold f` (Meta.unfold): getUnfoldEqnFor? f, `f.eq_def` of a recursive definition
      (if (= 'unfold (first tac))
        (elab-eqns/realize-unfold-requested ps syms)
        ps))))

(clojure.core/defn- with-realized
  "`ps'` with the declarations its tactic's elaborations realized (`cis`, Lean realizeConst into
   the command's env): in its env and in `:realized-decls`."
  [ps' cis]
  (if (empty? cis)
    ps'
    (-> ps'
        (update :env elab-eqns/add-realized-decls cis)
        (update :realized-decls (fnil into []) (map :name cis)))))

(clojure.core/defn simp-expr-in-goal
  "simp of the expression `x` (a term of the current goal's context) with the arguments of a
   `(simp …)` form, `args`: [x' proof] with proof : x = x' (nil when definitional), or nil
   when simp leaves x as it is (writ.lean.tactic.simp/simp-expr-in-goal)."
  [ps args x]
  ((tactic-fn 'writ.lean.tactic.simp/simp-expr-in-goal) ps (simp-lemma-args ps args) x))

(clojure.core/defn run-tactic [ps tac]
  (config/check-deadline!)
  (try
    (let [registry @tactic-registry
          ps (realize-tactic-equations ps tac)
          realized (atom [])
          ps' (binding [elab-eqns/*on-realized* #(swap! realized into %)]
                (if (symbol? tac)
                  (if-let [f (get registry tac)] (f ps nil)
                          (throw (ex-info (str "Unknown tactic: " tac) {:kind :tactic-error :available (keys registry)})))
                  (let [[name & args] tac]
                    (if-let [f (get registry name)] (f ps (vec args))
                            (throw (ex-info (str "Unknown tactic: " name) {:kind :tactic-error :available (keys registry)}))))))]
      (with-realized ps' @realized))
    (catch clojure.lang.ExceptionInfo ex
      ;; Elaborating a tactic argument can fail before its meta operation runs.
      ;; Lean reports these as tactic failures too (e.g. any_goals (exact h)).
      (if (= :elab-error (:kind (ex-data ex)))
        (throw (ex-info (str "Tactic error: " (ex-message ex))
                        (assoc (ex-data ex) :kind :tactic-error) ex))
        (throw ex)))))

(clojure.core/defn prove-theorem
  "Prove a theorem by tactics and add it to the env (kernel-checked).  Returns nil.
  `prop-form` is a surface statement over `params`, or a closed kernel goal with `params` the
  binder names to intro.  Optional ctx {:env} proves in that env and returns the new env."
  ([thm-name params prop-form tactic-forms]
   (prove-theorem thm-name params prop-form tactic-forms nil))
  ([thm-name params prop-form tactic-forms ctx]
   (let [environment (if ctx (:env ctx) (env))
         expr-goal? (instance? writ.kernel.expr.Expr prop-form)
         pairs (when-not expr-goal? (parse-params params))
         realized (atom [])
         goal-type (if expr-goal? prop-form
                       (binding [elab-eqns/*on-realized* #(swap! realized into %)]
                         (:type-ansatz (elab-signature environment pairs prop-form))))
         environment (elab-eqns/add-realized-decls environment @realized)
         intro-names (if expr-goal? (mapv str params) (mapv (comp str first) pairs))
         cname (name/from-string (str thm-name))
         [ps _] (proof/start-proof environment goal-type)
         ps (if (seq intro-names) (basic/intros ps intro-names) ps)
         ps (reduce run-tactic-reporting ps tactic-forms)]
     (when-not (proof/solved? ps)
       (let [diagnostic (diagnostics/first-instance-diagnostic (:env ps) (:meta-mctx ps) (:goals ps))]
         (throw (ex-info (or (:message diagnostic) (str "Proof incomplete\n" (proof/format-goals ps)))
                         (merge {:ps ps} diagnostic)))))
     ;; checked once, by the kernel admitting it (Lean's addDecl): extract/verify's strict check
     ;; of the same term against the same type was all of add-decl's work over again, half of
     ;; the heartbeats of ewd840-n's rank obligations (writ-c7d.156)
     (let [term (extract/extract ps)
           ci (env/mk-thm cname [] goal-type term)
           result (env/check-constant (:env ps) ci)]
       (warn-if-uses-sorry! thm-name goal-type term)
       (when *verbose* (println "✓" thm-name "proved"))
       (if ctx result (do (reset! ansatz-env result) nil))))))

(clojure.core/defn prove-law
  "Like `prove-theorem`, but RETURNS `[goal-type proof-term]` and does NOT install — for callers that
   register the law themselves (e.g. `(mk-thm name [] goal proof)`). Lets a
   hand-built `[goal proof]` proof migrate to the thin tactic surface without touching the
   registration plumbing. `params`+`prop-form` are surface forms (or `prop-form` a precomputed Expr
   goal with `params` = binder names); `tactic-forms` is the tactic block. Verifies before returning."
  [params prop-form tactic-forms]
  (let [env (env)
        expr-goal? (instance? writ.kernel.expr.Expr prop-form)
        pairs (when-not expr-goal? (parse-params params))
        goal-type (if expr-goal? prop-form (:type-ansatz (elab-signature env pairs prop-form)))
        [ps _] (proof/start-proof env goal-type)
        intro-names (if expr-goal? (mapv str params) (mapv (comp str first) pairs))
        ps (if (seq intro-names) (basic/intros ps intro-names) ps)
        ps (reduce run-tactic-reporting ps tactic-forms)]
    (when-not (proof/solved? ps)
      (let [mctx (:meta-mctx ps)
            diagnostic (diagnostics/first-instance-diagnostic (:env ps) mctx (:goals ps))]
        (throw (ex-info (or (:message diagnostic)
                            (str "Proof incomplete\n" (proof/format-goals ps)))
                        (merge {:ps ps} diagnostic)))))
    (extract/verify ps)
    [goal-type (extract/extract ps)]))

(def ^:dynamic *install-ledger*
  "When bound to an atom, install-theorem! conj's {:name :status [:error]} per call."
  nil)

(clojure.core/defn has-constant?
  "Is constant `s` (string or symbol) in the current env?"
  [s]
  (some? (env/lookup (env) (name/from-string (str s)))))

(clojure.core/defn- record-install! [nm status err]
  (when *install-ledger*
    (swap! *install-ledger* conj (cond-> {:name nm :status status}
                                   err (assoc :error (ex-message err)))))
  status)

(clojure.core/defn install-theorem!
  "Idempotent theorem registration that re-raises a failed proof (unless :lenient? true, which
  records it in *install-ledger* and returns :failed).  Returns :present, :admitted or :failed."
  [thm-name params prop-form tactic-forms & {:keys [lenient?]}]
  (let [nm (str thm-name)]
    (if (has-constant? nm)
      (record-install! nm :present nil)
      (if lenient?
        (try (prove-theorem thm-name params prop-form tactic-forms)
             (record-install! nm :admitted nil)
             (catch Exception e (record-install! nm :failed e)))
        (do (prove-theorem thm-name params prop-form tactic-forms)
            (record-install! nm :admitted nil))))))

;; --- definitions ------------------------------------------------------------------------

(clojure.core/defn- build-telescope-fvar
  "fvar-first body elaboration: params become fvars in the lctx, the body elaborates with full
  inference (instances, levels, match), then the fvars are abstracted back into the lambda
  telescope.  With opts, returns {:env :self-fvar-id :expr}; without, the expr."
  ([environment pairs ret-type-form body-form]
   (:expr (build-telescope-fvar environment pairs ret-type-form body-form nil)))
  ([environment pairs ret-type-form body-form opts]
   (let [n (count pairs)
         fids (mapv inc (range n))
         ;; param types in an accumulating context (a dependent telescope); Lean
         ;; Elab/Binders.lean elabBinderViews uses elabType for annotations
         ptypes (loop [i 0 lctx {} acc []]
                  (if (= i n) acc
                      (let [p (nth pairs i)
                            pt (elab/elaborate-in-context environment lctx (second p) nil {:type-position true})]
                        (recur (inc i)
                               (assoc lctx (nth fids i) {:name (name/binder (first p)) :type pt :tag :local})
                               (conj acc pt)))))
         ;; a Subtype-typed param is used as its carrier: references elaborate as Subtype.val
         subtype-val (fn [fid pt]
                       (let [[h as] (e/get-app-fn-args pt)]
                         (when (and (e/const? h) (= "Subtype" (name/->string (e/const-name h)))
                                    (= 2 (count as)))
                           (e/app* (e/const' (name/from-string "Subtype.val")
                                             (vec (e/const-levels h)))
                                   (nth as 0) (nth as 1) (e/fvar fid)))))
         lctx (into {} (map (fn [fid p pt]
                              [fid (cond-> {:name (name/binder (first p)) :type pt :tag :local}
                                     (subtype-val fid pt) (assoc :as-term (subtype-val fid pt)))])
                            fids pairs ptypes))
         ;; Lean elaborates recursive predefinitions with the recursive name in the local
         ;; context; Structural.replaceRecApps removes it before admission
         self-id (when (:self-name opts) (inc n))
         lctx (if self-id
                (assoc lctx self-id {:name (name/binder (:self-name opts))
                                     :type (:self-type opts) :tag :local})
                lctx)
         ;; a mutual block: every function of the block is a local ([id name type])
         lctx (reduce (fn [lctx [id nm t]] (assoc lctx id {:name (name/binder nm) :type t :tag :local}))
                      lctx (:selves opts))
         expected (when (and opts ret-type-form (not= '_ ret-type-form))
                    (elab/elaborate-in-context environment lctx ret-type-form nil {:type-position true}))
         body-result (if opts
                       (elab/elaborate-in-context-with-env
                        environment lctx body-form expected
                        (assoc opts :definition-body body-form :definition-ret expected
                               :clj-surface? config/*clj-surface*))
                       {:env environment
                        :expr (elab/elaborate-in-context environment lctx body-form nil
                                                         {:clj-surface? config/*clj-surface*})})
         ;; Clojure faithfulness obligations (Nat `-` that may go below 0) are discharged under
         ;; the parameters and the guards in scope, and their marks removed
         body-expr (if (and config/*clj-surface* (obligations/has-obligations? (:expr body-result)))
                     (obligations/discharge (:env body-result) (:expr body-result)
                                            (cond-> (into (mapv (fn [fid pt] [fid pt]) fids ptypes)
                                                          (map (fn [[id _ t]] [id t]) (:selves opts)))
                                              self-id (conj [self-id (:self-type opts)])))
                     (:expr body-result))
         ;; abstract-many maps V[k] → bvar (len-1-k): pass fids in param order
         body-bvar (e/abstract-many body-expr fids)]
     {:env (:env body-result)
      :self-fvar-id self-id
      :expr (loop [i (dec n) acc body-bvar]
              (if (< i 0) acc
                  (let [[pn _ binfo] (nth pairs i)]
                    ;; a dependent param type may mention earlier binders: abstract them
                    (recur (dec i) (e/lam (str pn)
                                          (e/abstract-many (nth ptypes i) (subvec fids 0 i))
                                          acc (or binfo :default))))))})))

(clojure.core/defn- mentions-const?
  "Does expr reference the constant named nm anywhere?"
  [expr nm]
  (case (e/tag expr)
    :const  (= (e/const-name expr) nm)
    :app    (or (mentions-const? (e/app-fn expr) nm) (mentions-const? (e/app-arg expr) nm))
    :lam    (or (mentions-const? (e/lam-type expr) nm) (mentions-const? (e/lam-body expr) nm))
    :forall (or (mentions-const? (e/forall-type expr) nm) (mentions-const? (e/forall-body expr) nm))
    :let    (or (mentions-const? (e/let-type expr) nm) (mentions-const? (e/let-value expr) nm)
                (mentions-const? (e/let-body expr) nm))
    :proj   (mentions-const? (e/proj-struct expr) nm)
    false))

(declare define-verified-impl define-verified)

(clojure.core/defn- hoist-loops!
  "Desugar general (loop [x e1 …] body) forms in an a/defn body into synthesized helper
  functions: the loop becomes (helper e1 … encl…), `recur` a self-call, and the helper goes
  through the same verified pipeline.  Loop vars and the loop result are assumed Nat; enclosing
  params the body mentions become extra helper params.  Innermost loops hoist first.  A helper
  that cannot be defined leaves the loop form for the elaborator."
  [fn-name param-syms body-form]
  (letfn [(subst-recur [form helper-sym extra-args]
            (cond
              (and (seq? form) (= 'recur (first form)))
              (list* helper-sym (concat (map #(subst-recur % helper-sym extra-args) (rest form))
                                        extra-args))
              (seq? form) (apply list (map #(subst-recur % helper-sym extra-args) form))
              (vector? form) (mapv #(subst-recur % helper-sym extra-args) form)
              :else form))
          (occurs? [sym form]
            (cond (= sym form) true
                  (or (seq? form) (vector? form)) (boolean (some #(occurs? sym %) form))
                  :else false))
          (walk [form]
            (cond
              (and (seq? form) (= 'loop (first form)) (vector? (second form)) (= 3 (count form)))
              (let [bindings (second form)
                    lbody (walk (nth form 2))
                    loop-vars (vec (take-nth 2 bindings))
                    inits (mapv walk (take-nth 2 (rest bindings)))
                    encl (vec (for [p param-syms
                                    :when (and (not (some #{p} loop-vars)) (occurs? p lbody))]
                                p))
                    helper-sym (gensym (str fn-name "-loop"))
                    helper-params (vec (mapcat (fn [v] [v :- 'Nat]) (concat loop-vars encl)))
                    helper-body (subst-recur lbody helper-sym encl)]
                (try
                  (define-verified helper-sym helper-params 'Nat helper-body)
                  (list* helper-sym (concat inits encl))
                  (catch clojure.lang.ExceptionInfo ex
                    (if (#{:elab-error :non-structural-recursion
                           :termination-decrease-failed :termination-wf-encode-failed}
                         (:kind (ex-data ex)))
                      (do (when *verbose*
                            (println (str "  loop hoisting unavailable (" (ex-message ex) ")")))
                          form)
                      (throw ex)))))
              (seq? form) (apply list (map walk form))
              (vector? form) (mapv walk form)
              :else form))]
    (walk body-form)))

(clojure.core/defn- expand-explicit-ih
  "Translate the older `ih_field` shorthand into a recursive call before elaboration; Lean
  elaborates recursive names in predefinitions and Structural.replaceRecApps obtains the
  induction hypothesis from `below`."
  [environment fn-name param-names body-form]
  (let [has-ih? (some #(and (symbol? %) (str/starts-with? (name %) "ih_"))
                      (tree-seq coll? seq body-form))]
    (if-not has-ih?
      body-form
      (letfn [(binder-symbols [form]
                (set (filter symbol? (tree-seq coll? seq form))))
              (rewrite-rhs [form ih-fields rec-pos shadowed]
                (cond
                  (and (symbol? form) (contains? ih-fields form)
                       (not (contains? shadowed form)))
                  (list* fn-name (assoc param-names rec-pos (get ih-fields form)))
                  (and (seq? form) (= 'quote (first form))) form
                  (and (seq? form) (= 'let (first form)) (vector? (second form)))
                  (let [[bindings scoped]
                        (reduce (fn [[out scoped] [binder value]]
                                  [(conj out binder (rewrite-rhs value ih-fields rec-pos scoped))
                                   (into scoped (binder-symbols binder))])
                                [[] shadowed] (partition 2 (second form)))]
                    (apply list 'let (vec bindings)
                           (map #(rewrite-rhs % ih-fields rec-pos scoped) (drop 2 form))))
                  (and (seq? form) (= 'fn (first form)) (vector? (second form)))
                  (apply list 'fn (second form)
                         (map #(rewrite-rhs % ih-fields rec-pos
                                            (into shadowed (binder-symbols (second form))))
                              (drop 2 form)))
                  (and (seq? form) (#{'match 'match-as} (first form)))
                  (let [explicit? (= 'match-as (first form))
                        prefix (if explicit? 4 2)
                        arms (drop prefix form)
                        rewritten (if explicit?
                                    (map (fn [alt]
                                           (let [[_ fields body] (surface-match/explicit-arm alt)]
                                             (apply list (concat (butlast alt)
                                                                 [(rewrite-rhs body ih-fields rec-pos
                                                                               (into shadowed (binder-symbols fields)))]))))
                                         arms)
                                    (mapcat (fn [[pat rhs]]
                                              [pat (rewrite-rhs rhs ih-fields rec-pos
                                                                (into shadowed (binder-symbols pat)))])
                                            (surface-match/flat-arms arms)))]
                    (apply list (first form)
                           (rewrite-rhs (second form) ih-fields rec-pos shadowed)
                           (concat (when explicit? (take 2 (drop 2 form))) rewritten)))
                  (seq? form) (apply list (map #(rewrite-rhs % ih-fields rec-pos shadowed) form))
                  (vector? form) (mapv #(rewrite-rhs % ih-fields rec-pos shadowed) form)
                  :else form))
              (rewrite-leading [form]
                (cond
                  (and (seq? form) (= 'let (first form)) (= 3 (count form)))
                  (list 'let (second form) (rewrite-leading (nth form 2)))
                  (and (seq? form) (= 'match-as (first form))
                       (<= 0 (index-of param-names (second form))))
                  (let [rec-pos (index-of param-names (second form))
                        type-form (nth form 2)
                        ind-name (str (if (seq? type-form) (first type-form) type-form))
                        alts (map (fn [alt]
                                    (let [[ctor fields body] (surface-match/explicit-arm alt)
                                          ctor-name (name/from-string
                                                     (let [c (str (or ctor 'nil))]
                                                       (if (str/starts-with? c (str ind-name ".")) c (str ind-name "." c))))
                                          ci (env/lookup environment ctor-name)
                                          ;; the matcher's own field-consumption rules decide
                                          ;; which written name is which field
                                          ih-fields
                                          (when (and ci fields)
                                            (into {} (map (fn [[field-name binder]]
                                                            [(symbol (str "ih_" field-name)) binder])
                                                          (surface-match/written-field-names
                                                           environment ctor-name fields))))]
                                      (apply list (concat (butlast alt)
                                                          [(rewrite-rhs body ih-fields rec-pos
                                                                        (binder-symbols fields))]))))
                                  (drop 4 form))]
                    (apply list (concat (take 4 form) alts)))
                  :else form))]
        (rewrite-leading body-form)))))

(clojure.core/defn define-verified
  "Define a verified function from a parameter vector, return type form and body form.
  Recursion must be structural (Lean's brecOn compilation).  Loop forms are hoisted into helper
  functions first.  Returns the kernel name (a string)."
  [fn-name params ret-type-form body-form]
  (atomic-definition
   (fn []
     (let [param-names (mapv first (parse-params params))
           body-form (list-literal/shallow-spines body-form)
           body-form (hoist-loops! fn-name param-names body-form)
           body-form (expand-explicit-ih (env) fn-name param-names body-form)]
       (try
         (define-verified-impl fn-name params ret-type-form body-form)
         (catch clojure.lang.ExceptionInfo e
           (if (= ::redirect-wf (:kind (ex-data e)))
             (define-verified-wf fn-name params ret-type-form body-form (:measure (ex-data e)))
             (throw e))))))))

;; --- recursor-elaborated definitions' equations ----------------------------------------------

(clojure.core/defn- recursor-app-info [environment head args]
  ;; Lean Meta/Match/MatcherInfo.lean isMatcherAppCore? accepts >= arity;
  ;; Eqns.lean findMatchToSplit? reads discriminants at their recorded positions.
  (when (and (e/const? head)
             (str/ends-with? (name/->string (e/const-name head)) ".rec"))
    (when-let [ci (env/lookup environment (e/const-name head))]
      (when (env/recursor? ci)
        (let [major-pos (+ (:num-params ci) (:num-motives ci) (:num-minors ci) (:num-indices ci))
              arity (inc major-pos)]
          (when (>= (count args) arity)
            {:major-pos major-pos :major (nth args major-pos) :arity arity}))))))

(clojure.core/defn- recursive-implementation-app? [environment head]
  ;; Eqns.lean findMatchToSplit? does not descend into recursive implementations. Surface
  ;; matches use .rec instead of named MatcherInfo declarations: only eliminations without
  ;; recursive fields may play that matcher role here.
  (when (e/const? head)
    (let [nm (name/->string (e/const-name head))
          ci (env/lookup environment (e/const-name head))]
      (or (= nm "WellFounded.fix")
          (re-find #"\.brecOn(_\d+)?$" nm)
          (and ci (env/recursor? ci)
               (some (fn [rule]
                       (let [ctor (env/lookup! environment (:ctor rule))
                             ind (env/lookup! environment (:induct ctor))]
                         (:rec? ind)))
                     (:rules ci)))))))

(clojure.core/defn- recursor-equations?
  "Is `body` (`n` parameters) a recursor application on one of its parameters, whose equations
  are per constructor?"
  [environment body n]
  (let [peeled (loop [x body i 0] (if (and (< i n) (e/lam? x)) (recur (e/lam-body x) (inc i)) x))
        [rec-head rec-args] (e/get-app-fn-args peeled)
        major (:major (recursor-app-info environment rec-head rec-args))]
    (boolean (and major (e/bvar? major) (< (e/bvar-idx major) n)))))

(clojure.core/defn- equation-whnf
  "whnf unfolding only the names in `allowed` (Ansatz's TypeChecker at transparency 0 with a
  delta allow-set); beta, iota, projections and Nat literals are not delta.  Lean Eqns.lean
  findMatchToSplit? avoids unfolding nested recursive calls."
  [environment lctx expr allowed]
  (let [lctx (reduce (fn [l [fid decl]] (red/lctx-add-local l fid (:name decl) (:type decl)))
                     (red/empty-lctx) lctx)]
    (binding [red/*whnf-fuel* (atom config/*default-fuel*)]
      (red/whnf environment expr lctx {:can-unfold? (set allowed)}))))

(clojure.core/defn- install-unfold-equation! [eqn-env fn-name body]
  ;; Lean Elab/PreDefinition/Eqns.lean unfoldThmType opens the VALUE's lambdaTelescope;
  ;; its result may itself be a function represented by a recursor application.
  (let [[binders rhs]
        (loop [rhs body binders []]
          (if (e/lam? rhs)
            (let [fid (+ 8300000 (count binders)) fv (e/fvar fid)]
              (recur (e/instantiate1 (e/lam-body rhs) fv)
                     (conj binders [fid (e/lam-name rhs) (e/lam-type rhs) (e/lam-info rhs)])))
            [binders rhs]))
        st (reduce (fn [st [fid nm ty]] (update st :lctx red/lctx-add-local fid (str nm) ty))
                   (tc/mk-tc-state @eqn-env) binders)
        ret (tc/infer-type st rhs)
        sort (tc/infer-type st ret)
        u (e/sort-level (red/whnf @eqn-env sort (:lctx st)))
        lhs (reduce e/app (e/const' (name/from-string (str fn-name)) [])
                    (map (comp e/fvar first) binders))
        close (fn [mk expr]
                (reduce (fn [expr [fid nm ty info]]
                          (mk nm ty (e/abstract1 expr fid) info))
                        expr (reverse binders)))
        eq-type (close e/forall' (e/app* (e/const' (name/from-string "Eq") [u]) ret lhs rhs))
        eq-proof (close e/lam (e/app* (e/const' (name/from-string "Eq.refl") [u]) ret lhs))
        eqn-name (name/from-string (str fn-name ".eq_1"))]
    (swap! eqn-env env/check-constant (env/mk-thm eqn-name [] eq-type eq-proof))
    eqn-name))

(clojure.core/defn- report-equation-error! [errors lemma cause]
  ;; Lean Elab/PreDefinition/Eqns.lean mkEqnProof reports generation errors.
  (let [error (ex-info (str "Equation generation failed for " lemma ": " (ex-message cause))
                       {:kind :equation-generation-error :lemma (str lemma)} cause)]
    (swap! errors conj error)
    (binding [*out* *err*] (println "WARNING:" (ex-message error)))))

(clojure.core/defn- expr-fvar-ids [expr]
  (if-not (e/has-fvar-flag expr)
    #{}
    (case (e/tag expr)
      :fvar #{(e/fvar-id expr)}
      :app (into (expr-fvar-ids (e/app-fn expr)) (expr-fvar-ids (e/app-arg expr)))
      :lam (into (expr-fvar-ids (e/lam-type expr)) (expr-fvar-ids (e/lam-body expr)))
      :forall (into (expr-fvar-ids (e/forall-type expr)) (expr-fvar-ids (e/forall-body expr)))
      :let (into (expr-fvar-ids (e/let-type expr))
                 (concat (expr-fvar-ids (e/let-value expr))
                         (expr-fvar-ids (e/let-body expr))))
      :proj (expr-fvar-ids (e/proj-struct expr))
      :mdata (expr-fvar-ids (e/mdata-expr expr))
      #{})))

(clojure.core/defn- used-fvar-ids
  "The fvar ids under app/lam/forall nodes of the exprs (Ansatz's equation walk)."
  [& exprs]
  (let [acc (atom #{})]
    (letfn [(walk [x]
              (when (e/has-fvar-flag x)
                (case (e/tag x)
                  :fvar (swap! acc conj (e/fvar-id x))
                  :app (do (walk (e/app-fn x)) (walk (e/app-arg x)))
                  :lam (do (walk (e/lam-type x)) (walk (e/lam-body x)))
                  :forall (do (walk (e/forall-type x)) (walk (e/forall-body x)))
                  nil)))]
      (doseq [x exprs] (walk x)))
    @acc))

(clojure.core/defn- ctor-field-types
  "The field types of constructor ci (levels instantiated by `levels`), its parameters
  instantiated by `params` (a missing one by Sort 0), each field by its fvar."
  [ci levels params field-fvars]
  (let [sub (zipmap (vec (:level-params ci)) levels)
        t0 (if (seq sub) (e/instantiate-level-params (:type ci) sub) (:type ci))
        np (:num-params ci) nf (:num-fields ci)]
    (loop [t t0 skip np j 0 acc []]
      (if (or (not (e/forall? t)) (>= j nf)) acc
          (if (pos? skip)
            (recur (e/instantiate1 (e/forall-body t)
                                   (if (< (- np skip) (count params))
                                     (nth params (- np skip)) (e/sort' lvl/zero)))
                   (dec skip) j acc)
            (recur (e/instantiate1 (e/forall-body t) (nth field-fvars j))
                   0 (inc j) (conj acc (e/forall-type t))))))))

(clojure.core/defn- recursor-ctor-equations!
  "Ansatz's equations for a definition whose body is a recursor application on parameter
  `discr-pos` (an explicit-IH or expression-only definition): per constructor, the restricted
  whnf of `f … (C fields) …`, recursive recursor applications replaced by calls of `f`, stuck
  inner recursors made auxiliary `f._match_<k>` definitions with their own equations, and inner
  matches split to leaf equations (Lean mkEqnTypes splitMatch?)."
  [eqn-env env' {:keys [fn-name n pairs generalized-self-params?]} cname peeled rec-head rec-info
   equation-errors equation-names equation-auxiliaries]
  (let [major (:major rec-info)
        rci (env/lookup env' (e/const-name rec-head))
        np (:num-params rci)
        rec-str (name/->string (e/const-name rec-head))
        ind-name-str (subs rec-str 0 (- (count rec-str) 4))
        ind-ci (env/lookup env' (name/from-string ind-name-str))
        ctor-names (:ctors ind-ci)
        discr-pos (- n 1 (e/bvar-idx major))
        n-non-discr (dec n)
        non-discr-indices (vec (remove #{discr-pos} (range n)))
        param-name (fn [k] (str (first (nth (vec pairs) (nth non-discr-indices k)))))]
    (doseq [i (range (count ctor-names))]
      (try
        (let [ctor-name (nth ctor-names i)
              ctor-ci (env/lookup env' ctor-name)
              nf (:num-fields ctor-ci)
              fv-base 8200000
              param-fvids (mapv #(+ fv-base %) (range n-non-discr))
              field-fvids (mapv #(+ fv-base n-non-discr %) (range nf))
              param-fvars (mapv e/fvar param-fvids)
              field-fvars (mapv e/fvar field-fvids)
              fn-type (:type (env/lookup env' cname))
              discr-type (loop [t fn-type p 0]
                           (cond (not (e/forall? t)) t
                                 (= p discr-pos) (e/forall-type t)
                                 :else (recur (e/instantiate1 (e/forall-body t)
                                                              (nth param-fvars (index-of non-discr-indices p)))
                                              (inc p))))
              ind-type-params (vec (take np (e/get-app-args discr-type)))
              ctor-levels (let [clps (vec (:level-params ctor-ci))
                                rlps (vec (:level-params rci))
                                rlevs (e/const-levels rec-head)]
                            (mapv (fn [clp]
                                    (let [idx (index-of rlps clp)]
                                      (if (>= idx 0) (nth rlevs idx) lvl/zero)))
                                  clps))
              ctor-app (reduce e/app (e/const' ctor-name ctor-levels)
                               (concat ind-type-params field-fvars))
              with-discr (fn [x] (let [pv (vec param-fvars)]
                                   (into (into (subvec pv 0 discr-pos) [x]) (subvec pv discr-pos))))
              lhs (reduce e/app (e/const' cname []) (with-discr ctor-app))
              field-types (ctor-field-types ctor-ci ctor-levels ind-type-params field-fvars)
              reprs (mapv (fn [p]
                            (if (= p discr-pos) ctor-app
                                (nth param-fvars (index-of non-discr-indices p))))
                          (range n))
              param-types (loop [t fn-type p 0 acc []]
                            (if (or (>= p n) (not (e/forall? t))) acc
                                (recur (e/instantiate1 (e/forall-body t) (nth reprs p))
                                       (inc p)
                                       (if (= p discr-pos) acc (conj acc (e/forall-type t))))))
              ret-eq (loop [t fn-type p 0]
                       (if (or (>= p n) (not (e/forall? t))) t
                           (recur (e/instantiate1 (e/forall-body t) (nth reprs p)) (inc p))))
              locals (concat (map vector param-fvids (map param-name (range n-non-discr)) param-types)
                             (map vector field-fvids (map #(str "f" %) (range nf)) field-types))
              st' (reduce (fn [s [fid nm tp]] (update s :lctx red/lctx-add-local fid nm tp))
                          (tc/mk-tc-state env') locals)
              ;; the restricted whnf (Lean withReducible): only the function itself unfolds;
              ;; iota selects the constructor's branch, + and other functions stay
              rhs-raw (equation-whnf env' (into {} (map (fn [[fid nm tp]] [fid {:name nm :type tp}]) locals))
                                     lhs [cname])
              ;; replaceRecApps: the full recursor at each recursive field becomes f(field)
              fn-body (:value (env/lookup env' cname))
              inst-args (with-discr ctor-app)
              inst-body (loop [b fn-body fvs inst-args]
                          (if (empty? fvs) b
                              (recur (e/instantiate1 (e/lam-body b) (first fvs)) (rest fvs))))
              [inst-head inst-args'] (e/get-app-fn-args inst-body)
              rec-field-indices (keep-indexed
                                 (fn [j ft]
                                   (let [[fh _] (e/get-app-fn-args ft)]
                                     (when (and (e/const? fh)
                                                (= (name/->string (e/const-name fh)) ind-name-str))
                                       j)))
                                 field-types)
              rhs-clean
              (reduce
               (fn [rhs rec-field-idx]
                 (try
                   (let [tail-fvar (nth field-fvars rec-field-idx)
                         rec-val (reduce e/app inst-head
                                         (assoc (vec inst-args') (:major-pos rec-info) tail-fvar))
                         f-call (reduce e/app (e/const' cname []) (with-discr tail-fvar))
                         replace-fn (fn replace-rv [expr]
                                      (let [[eh ea] (e/get-app-fn-args expr)
                                            generalized-args
                                            (when (and generalized-self-params?
                                                       (= eh inst-head)
                                                       (>= (count ea) (:arity rec-info))
                                                       (= (subvec (vec ea) 0 (:major-pos rec-info))
                                                          (subvec (vec inst-args') 0 (:major-pos rec-info)))
                                                       (= (nth ea (:major-pos rec-info)) tail-fvar)
                                                       (= (- (count ea) (:arity rec-info)) n-non-discr))
                                              (subvec (vec ea) (:arity rec-info)))]
                                        (cond
                                          generalized-args
                                          (reduce e/app (e/const' cname [])
                                                  (into (into (subvec generalized-args 0 discr-pos) [tail-fvar])
                                                        (subvec generalized-args discr-pos)))
                                          (= expr rec-val) f-call
                                          :else
                                          (case (e/tag expr)
                                            :app (let [nf (replace-rv (e/app-fn expr))
                                                       na (replace-rv (e/app-arg expr))]
                                                   (if (and (identical? nf (e/app-fn expr))
                                                            (identical? na (e/app-arg expr)))
                                                     expr (e/app nf na)))
                                            :lam (let [nb (replace-rv (e/lam-body expr))]
                                                   (if (identical? nb (e/lam-body expr))
                                                     expr (e/lam (e/lam-name expr) (e/lam-type expr)
                                                                 nb (e/lam-info expr))))
                                            expr))))]
                     (replace-fn rhs))
                   (catch Exception ex
                     (report-equation-error! equation-errors (str fn-name ".eq_" (inc i) " recursive calls") ex)
                     rhs)))
               rhs-raw rec-field-indices)
              ;; stuck inner recursors become named auxiliaries (Lean: each match expression is a
              ;; named matcher), each with its own equations
              _rhs-with-aux
              (try
                (let [aux-counter (atom 0)
                      create-aux
                      (fn create-aux [st rhs]
                        (let [[h as] (e/get-app-fn-args rhs)
                              blocked? (recursive-implementation-app? @eqn-env h)
                              rec-info (when-not blocked? (recursor-app-info @eqn-env h as))]
                          (cond
                            blocked? rhs
                            (and rec-info (e/fvar? (:major rec-info)))
                            (let [scrut-fvar-id (e/fvar-id (:major rec-info))
                                  expr-fvars (used-fvar-ids rhs)
                                  all-fv-ids (vec (sort (disj expr-fvars scrut-fvar-id)))
                                  aux-fvids (conj all-fv-ids scrut-fvar-id)
                                  aux-n (swap! aux-counter inc)
                                  aux-name-str (str fn-name "._match_" aux-n)
                                  aux-cname (name/from-string aux-name-str)
                                  aux-body-abs (e/abstract-many rhs aux-fvids)
                                  aux-fvar-types (mapv (fn [fid] (or (:type (get-in st [:lctx fid])) (e/sort' lvl/zero)))
                                                       aux-fvids)
                                  aux-body (loop [j (dec (count aux-fvids)) body aux-body-abs]
                                             (if (< j 0) body
                                                 (let [fid (nth aux-fvids j)
                                                       ft (nth aux-fvar-types j)
                                                       nm (or (:name (get-in st [:lctx fid])) (str "x" j))]
                                                   (recur (dec j) (e/lam nm (e/abstract-many ft (subvec aux-fvids 0 j)) body :default)))))
                                  aux-type (try (kernel-check @eqn-env aux-body)
                                                (catch Exception ex
                                                  (report-equation-error! equation-errors aux-name-str ex)
                                                  nil))]
                              (if-not aux-type
                                rhs
                                (do
                                  (swap! eqn-env env/check-constant (env/mk-def aux-cname [] aux-type aux-body))
                                  (swap! equation-auxiliaries conj aux-cname)
                                  (try
                                    (let [irci (env/lookup @eqn-env (e/const-name h))
                                          iind-str (let [s (name/->string (e/const-name h))] (subs s 0 (- (count s) 4)))
                                          iind-ci (env/lookup @eqn-env (name/from-string iind-str))
                                          ictors (:ctors iind-ci) inp (:num-params irci)
                                          iparams (vec (take inp as))
                                          ilevels (e/const-levels h)]
                                      (doseq [ci-idx (range (count ictors))]
                                        (try
                                          (let [icn (nth ictors ci-idx)
                                                icci (env/lookup @eqn-env icn)
                                                inf (:num-fields icci)
                                                cf-base (+ fv-base 5000000 (* aux-n 10000) (* ci-idx 100))
                                                cf-fvids (mapv #(+ cf-base %) (range inf))
                                                cf-fvars (mapv e/fvar cf-fvids)
                                                cf-types (ctor-field-types icci (vec (rest ilevels)) iparams cf-fvars)
                                                ica (reduce e/app (e/const' icn (vec (rest ilevels)))
                                                            (concat iparams cf-fvars))
                                                aux-lhs (reduce e/app (e/const' aux-cname [])
                                                                (concat (mapv e/fvar all-fv-ids) [ica]))
                                                st-cf (reduce (fn [s [fid nm tp]] (update s :lctx red/lctx-add-local fid nm tp))
                                                              (assoc (tc/mk-tc-state @eqn-env) :lctx (:lctx st))
                                                              (map vector cf-fvids (map #(str "cf" %) (range inf)) cf-types))
                                                aux-rhs-raw (equation-whnf @eqn-env (:lctx st-cf) aux-lhs [aux-cname])
                                                aux-rhs (create-aux st-cf aux-rhs-raw)
                                                ;; MatchEqs.lean getEquationsForImpl builds mkEq in the
                                                ;; alternative telescope, using this auxiliary's result
                                                aux-ret (tc/infer-type st-cf aux-lhs)
                                                aux-sort (red/whnf @eqn-env (tc/infer-type st-cf aux-ret) (:lctx st-cf))
                                                aux-level (e/sort-level aux-sort)
                                                eq-body (e/app* (e/const' (name/from-string "Eq") [aux-level])
                                                                aux-ret aux-lhs aux-rhs)
                                                all-eq-fvids (vec (distinct (concat all-fv-ids cf-fvids)))
                                                all-eq-types (vec (concat (mapv (fn [fid] (or (:type (get-in st-cf [:lctx fid])) (e/sort' lvl/zero))) all-fv-ids)
                                                                          cf-types))
                                                close (fn [mk body]
                                                        (loop [j (dec (count all-eq-fvids)) body (e/abstract-many body all-eq-fvids)]
                                                          (if (< j 0) body
                                                              (recur (dec j) (mk (str "p" j) (e/abstract-many (nth all-eq-types j) (subvec all-eq-fvids 0 j)) body :default)))))
                                                full-eq-type (close e/forall' eq-body)
                                                full-pf (close e/lam (e/app* (e/const' (name/from-string "Eq.refl") [aux-level]) aux-ret aux-lhs))
                                                eqn-nm (name/from-string (str aux-name-str ".eq_" (inc ci-idx)))]
                                            (swap! eqn-env env/check-constant (env/mk-thm eqn-nm [] full-eq-type full-pf))
                                            (swap! equation-names conj [aux-cname eqn-nm])
                                            (when *verbose* (println (str "  ✓ " aux-name-str ".eq_" (inc ci-idx)))))
                                          (catch Exception ex
                                            (report-equation-error! equation-errors (str aux-name-str ".eq_" (inc ci-idx)) ex)))))
                                    (catch Exception ex
                                      (report-equation-error! equation-errors (str aux-name-str ".eq_*") ex)))
                                  (reduce e/app (e/const' aux-cname []) (mapv e/fvar aux-fvids)))))
                            (e/app? rhs)
                            (let [f (create-aux st (e/app-fn rhs))
                                  a (create-aux st (e/app-arg rhs))]
                              (if (and (identical? f (e/app-fn rhs)) (identical? a (e/app-arg rhs)))
                                rhs (e/app f a)))
                            :else rhs)))]
                  (create-aux st' rhs-clean))
                (catch Exception ex
                  (report-equation-error! equation-errors (str fn-name ".eq_" (inc i) " auxiliaries") ex)
                  rhs-clean))
              ;; split inner stuck recursors into leaf equations (Lean mkEqnTypes splitMatch?)
              split-equations
              (try
                (let [split-counter (atom 0)]
                  (letfn [(find-stuck [expr]
                            (let [[h as] (e/get-app-fn-args expr)
                                  rec-info (recursor-app-info env' h as)]
                              (cond
                                (recursive-implementation-app? env' h) nil
                                (and rec-info (e/fvar? (:major rec-info)))
                                {:rec-head h :rec-args (vec as) :scrut-fvar (e/fvar-id (:major rec-info))}
                                (e/app? expr)
                                (or (find-stuck (e/app-fn expr)) (find-stuck (e/app-arg expr)))
                                :else nil)))
                          (split-rec [st rhs the-lhs xfvids xtypes sfx depth]
                            (when-let [{:keys [rec-head rec-args scrut-fvar]} (find-stuck rhs)]
                              (let [irci (env/lookup env' (e/const-name rec-head))
                                    iind-str (let [s (name/->string (e/const-name rec-head))] (subs s 0 (- (count s) 4)))
                                    iind-ci (env/lookup env' (name/from-string iind-str))
                                    ictors (:ctors iind-ci) inp (:num-params irci)
                                    iparams (vec (take inp rec-args))
                                    ilevels (e/const-levels rec-head)]
                                (vec (mapcat
                                      (fn [ci-idx]
                                        (try
                                          (let [icn (nth ictors ci-idx)
                                                icci (env/lookup env' icn)
                                                inf (:num-fields icci)
                                                base (+ fv-base n-non-discr nf (count xfvids) (* ci-idx 100) (* depth 1000))
                                                iffids (mapv #(+ base %) (range inf))
                                                iffvars (mapv e/fvar iffids)
                                                iftypes (ctor-field-types icci (vec (rest ilevels)) iparams iffvars)
                                                ica (reduce e/app (e/const' icn (vec (rest ilevels))) (concat iparams iffvars))
                                                rhs' (e/instantiate1 (e/abstract1 rhs scrut-fvar) ica)
                                                lhs' (e/instantiate1 (e/abstract1 the-lhs scrut-fvar) ica)
                                                st' (reduce (fn [s [fid nm tp]] (update s :lctx red/lctx-add-local fid nm tp))
                                                            st (map vector iffids (map #(str "g" %) (range inf)) iftypes))
                                                rhs-r (equation-whnf env' (:lctx st') rhs' [])]
                                            (or (split-rec st' rhs-r lhs' (vec (concat xfvids iffids))
                                                           (vec (concat xtypes iftypes))
                                                           (+ (* sfx 10) (inc ci-idx)) (inc depth))
                                                ;; leaf: flat sequential numbering (Lean 4 style)
                                                (let [k (swap! split-counter inc)]
                                                  [{:rhs rhs-r :lhs lhs' :extra-fvids (vec (concat xfvids iffids))
                                                    :extra-types (vec (concat xtypes iftypes))
                                                    :suffix (str "s" k)}])))
                                          (catch Exception ex
                                            (report-equation-error! equation-errors (str fn-name ".eq_" (inc i) " split " (inc ci-idx)) ex)
                                            nil)))
                                      (range (count ictors)))))))]
                    (split-rec st' rhs-clean lhs [] [] 0 0)))
                (catch Exception ex
                  (report-equation-error! equation-errors (str fn-name ".eq_" (inc i) " splits") ex)
                  nil))
              ;; leaf-level split equations replace the general one when there are any
              equations (if (seq split-equations)
                          (vec split-equations)
                          [{:rhs rhs-clean :condition nil :suffix nil}])]
          (doseq [{:keys [rhs extra-fvids extra-types condition suffix] :as eqn} equations]
            (let [lhs (or (:lhs eqn) lhs)
                  extra-fvids (or extra-fvids [])
                  extra-types (or extra-types [])
                  used (used-fvar-ids lhs rhs)
                  all-fv-pairs (filterv (fn [[fid _]] (contains? used fid))
                                        (map vector (concat field-fvids extra-fvids) (concat field-types extra-types)))
                  all-fvids (mapv first all-fv-pairs)
                  all-ftypes (mapv second all-fv-pairs)
                  all-nf (count all-fvids)
                  eq-body (e/app* (e/const' (name/from-string "Eq") [(lvl/succ lvl/zero)]) ret-eq lhs rhs)
                  eq-body (if condition (e/arrow condition eq-body) eq-body)
                  wrap-fields (fn [mk body]
                                (loop [j (dec all-nf) body body]
                                  (if (< j 0) body
                                      (recur (dec j)
                                             (mk (if (< j nf) (str "f" j) (str "g" (- j nf)))
                                                 (e/abstract-many (nth all-ftypes j) (vec (concat param-fvids (subvec all-fvids 0 j))))
                                                 body :default)))))
                  wrap-params (fn [mk body]
                                (loop [j (dec n-non-discr) body body]
                                  (if (< j 0) body
                                      (recur (dec j)
                                             (mk (param-name j)
                                                 (e/abstract-many (nth param-types j) (subvec (vec param-fvids) 0 j))
                                                 body :default)))))
                  full-type (wrap-params e/forall' (wrap-fields e/forall' (e/abstract-many eq-body (vec (concat param-fvids all-fvids)))))
                  rfl-proof (e/app* (e/const' (name/from-string "Eq.refl") [(lvl/succ lvl/zero)]) ret-eq lhs)
                  proof-body (if condition (e/lam "h" condition rfl-proof :default) rfl-proof)
                  full-proof (wrap-params e/lam (wrap-fields e/lam (e/abstract-many proof-body (vec (concat param-fvids all-fvids)))))
                  eqn-name (name/from-string (str fn-name ".eq_" (inc i) (or suffix "")))]
              (try
                (swap! eqn-env env/check-constant (env/mk-thm eqn-name [] full-type full-proof))
                (swap! equation-names conj [cname eqn-name])
                (when *verbose* (println (str "  ✓ " fn-name ".eq_" (inc i) (or suffix ""))))
                (catch Exception ex
                  (report-equation-error! equation-errors eqn-name ex))))))
        (catch Exception ex
          (report-equation-error! equation-errors (str fn-name ".eq_" (inc i)) ex))))))

(clojure.core/defn- definition-equations
  "Lean getEqnsFor? for a recursive (or recursor-elaborated) definition of define-verified
  (Structural/Eqns.lean mkEqns; the explicit-IH recursor path is Ansatz's own): its equations
  realized into `environment`, with their inventory registered (registerEqnThms).  `info` is
  what the definition recorded at admission.  Returns {:env :added}."
  [environment {:keys [fn-name n pairs body-ansatz body-expr self-fvar-id structural-matcher?
                       leading-match-body rec-pos] :as info}]
  (let [cname (name/from-string (str fn-name))
        eqn-env (atom environment)
        equation-errors (atom [])
        equation-names (atom [])
        equation-auxiliaries (atom [])
        ;; declarations added besides the equations, with no inventory of their own
        equation-auxiliary-decls (atom [])
        _ (try
            (let [env' @eqn-env
                  peeled (loop [x body-ansatz i 0]
                           (if (and (< i n) (e/lam? x)) (recur (e/lam-body x) (inc i)) x))
                  [rec-head rec-args] (e/get-app-fn-args peeled)
                  rec-info (recursor-app-info env' rec-head rec-args)
                  major (:major rec-info)
                  ;; a generalized motive overapplies the recursor with its varying parameters;
                  ;; the major premise still selects constructor equations
                  ctor-eq? (and rec-info (e/bvar? major) (< (e/bvar-idx major) n))]
              (when (and (not ctor-eq?) (not structural-matcher?))
                (let [eqn (install-unfold-equation! eqn-env fn-name body-ansatz)]
                  (swap! equation-names conj [cname eqn])))
              (when ctor-eq?
                (recursor-ctor-equations! eqn-env env' info cname peeled rec-head rec-info
                                          equation-errors equation-names equation-auxiliaries)))
            (catch Exception ex
              (report-equation-error! equation-errors (str fn-name ".eq_1") ex)))
        _ (when structural-matcher?
            (try
              (if (and leading-match-body
                       (= rec-pos (index-of (mapv first pairs) (second leading-match-body))))
                (let [{:keys [env names errors]}
                      (structural-eqns/constructor-equations @eqn-env fn-name body-expr self-fvar-id rec-pos n)]
                  (reset! eqn-env env)
                  (swap! equation-names into (mapv (fn [eqn] [cname eqn]) names))
                  (doseq [[eqn ex] errors]
                    (report-equation-error! equation-errors eqn ex)))
                ;; a match on another argument first: split the unfold equation, as Lean's mkEqns
                ;; does, rather than state the body's brecOn encoding (writ-c7d.129)
                (if-let [{:keys [env names eq-def-added?]}
                         (try (structural-eqns/unfold-split-equations @eqn-env fn-name body-expr self-fvar-id rec-pos n)
                              (catch Exception _ nil))]
                  (do (reset! eqn-env env)
                      (when eq-def-added? (swap! equation-auxiliary-decls conj (name/mk-str cname "eq_def")))
                      (swap! equation-names into (mapv (fn [eqn] [cname eqn]) names)))
                  (let [eqn (install-unfold-equation! eqn-env fn-name body-ansatz)]
                    (swap! equation-names conj [cname eqn]))))
              (catch Exception ex
                (report-equation-error! equation-errors (str fn-name ".eq_1") ex))))
        ;; Lean Meta/Eqns.lean registerEqnThms: each matcher owns its own equations; failures
        ;; are retained so a partial inventory is never mistaken for a complete one
        _ (swap! eqn-env
                 (fn [environment]
                   (let [own (fn [owner] (mapv second (filter #(= owner (first %)) @equation-names)))
                         environment (eqns/register-eqn-thms environment cname (own cname) @equation-errors)]
                     (reduce (fn [environment aux]
                               (eqns/register-eqn-thms environment aux (own aux) @equation-errors))
                             environment @equation-auxiliaries))))]
    {:env @eqn-env
     :added (vec (distinct (concat @equation-auxiliaries @equation-auxiliary-decls
                                   (map second @equation-names))))}))

(clojure.core/defn- definition-unfold-equation
  "Lean getUnfoldEqnFor? for a structurally recursive definition (Structural/Eqns.lean
  mkUnfoldEq): `f.eq_def` realized into `environment`.  A failure is reported and recorded
  under :unfold-eqn-errors.  Returns {:env :added}."
  [environment {:keys [fn-name n body-expr self-fvar-id structural-matcher? rec-pos]}]
  (let [cname (name/from-string (str fn-name))
        eqn-env (atom environment)]
    (when structural-matcher?
      (try
        (swap! eqn-env structural-eqns/unfold-equation fn-name body-expr self-fvar-id rec-pos n)
        (catch Exception ex
          (let [msg (str "Equation generation failed for " fn-name ".eq_def: " (ex-message ex))]
            (binding [*out* *err*] (println "WARNING:" msg))
            (swap! eqn-env env/update-extension :unfold-eqn-errors {} assoc cname
                   {:kind :equation-generation-error :lemma (str fn-name ".eq_def") :message msg})))))
    {:env @eqn-env
     :added (if (env/lookup @eqn-env (name/mk-str cname "eq_def")) [(name/mk-str cname "eq_def")] [])}))

(elab-eqns/register-eqns-generator!
 :define-verified
 {:eqns (fn [environment _ info] (definition-equations environment info))
  :unfold (fn [environment _ info] (definition-unfold-equation environment info))})

(clojure.core/defn- structural-positions
  "Lean FindRecArg.getRecArgInfos: the parameters a structural recursion may recurse on —
  indices are distinct parameter variables, each index type may depend on other indices but not
  on varying arguments, and the type has a data `below` and `brecOn`.  Sorted to prefer data
  arguments over parameters used as indices of another eligible argument
  (sortRecArgInfos)."
  [environment type-ansatz n candidate-positions]
  (let [param-types (loop [ty type-ansatz i 0 acc []]
                      (if (= i n) acc
                          (recur (e/instantiate1 (e/forall-body ty) (e/fvar (inc i)))
                                 (inc i) (conj acc (e/forall-type ty)))))
        positions (vec (filter
                        (fn [rec-pos]
                          (let [[head ind-args] (e/get-app-fn-args (red/whnf environment (nth param-types rec-pos) {}))
                                ind-name (when (e/const? head) (e/const-name head))
                                ci (when ind-name (env/lookup environment ind-name))
                                ind? (and ci (env/induct? ci) (<= (:num-params ci) (count ind-args)))
                                ind-params (when ind? (subvec ind-args 0 (:num-params ci)))
                                indices (when ind? (subvec ind-args (:num-params ci)))
                                index-positions (when (every? e/fvar? indices)
                                                  (mapv #(dec (e/fvar-id %)) indices))]
                            (and ind?
                                 (= (count indices) (:num-indices ci))
                                 (= (count indices) (count (distinct indices)))
                                 (every? #(and (<= 0 %) (< % n) (not= % rec-pos)) index-positions)
                                 (every? #(every? (set (map e/fvar-id indices))
                                                  (expr-fvar-ids (nth param-types %)))
                                         index-positions)
                                 (every? #(or (not (e/has-fvar-flag %))
                                              (some #{%} (map e/fvar (range 1 (inc n)))))
                                         ind-params)
                                 ;; the data `below` (a definition); an inductive predicate's below
                                 ;; is itself inductive and needs Lean's below-matcher
                                 ;; transformation (not ported)
                                 (some-> (env/lookup environment (name/mk-str ind-name "below")) env/def?)
                                 (env/lookup environment (name/mk-str ind-name "brecOn")))))
                        candidate-positions))
        index-positions (set (mapcat (fn [pos]
                                       (let [[head args] (e/get-app-fn-args (red/whnf environment (nth param-types pos) {}))
                                             ci (env/lookup environment (e/const-name head))]
                                         (keep #(when (e/fvar? %) (dec (e/fvar-id %))) (drop (:num-params ci) args))))
                                     positions))]
    (vec (sort-by #(if (contains? index-positions %) 1 0) positions))))

(clojure.core/defn- define-verified-impl
  "The structural-recursion path.  Throws {:kind ::redirect-wf :measure m} when recursion is not
  structural but a well-founded measure was found (never, while wf-guess-measure is not
  ported)."
  [fn-name params ret-type-form body-form]
  (let [environment (env)
        pairs (parse-params params)
        n (count pairs)
        cname (name/from-string (str fn-name))
        source-symbols (filter symbol? (tree-seq coll? seq body-form))
        source-name (fn [x] (let [nm (name x)] (if (str/starts-with? nm "@") (subs nm 1) nm)))
        recursive? (some #(= (source-name %) (str fn-name)) source-symbols)
        explicit-ih? (some #(str/starts-with? (source-name %) "ih_") source-symbols)
        leading-match-body (loop [form body-form]
                             (cond
                               (and (seq? form) (#{'match 'match-as} (first form))) form
                               (and (seq? form) (= 'let (first form)) (= 3 (count form))) (recur (nth form 2))
                               :else nil))
        candidate-positions (vec (range n))
        structural-candidate? (and config/*lean-matchers* config/*lean-structural-matchers*
                                   recursive? (not explicit-ih?) (seq candidate-positions))
        matcher-elaboration? (and config/*lean-matchers*
                                  (or structural-candidate? (and (not recursive?) (not explicit-ih?))))
        matcher-opts (when matcher-elaboration? {:lean-matchers? true :matcher-prefix (str fn-name)})
        inferred-body (when (and matcher-elaboration? (= '_ ret-type-form))
                        (build-telescope-fvar environment pairs nil body-form matcher-opts))
        ;; `_` return type: infer it from the body (non-recursive functions only)
        {type-ansatz :type-ansatz}
        (if inferred-body
          {:type-ansatz (kernel-check (:env inferred-body) (:expr inferred-body))}
          (if (= '_ ret-type-form)
            ;; an elaborator may synthesize constants into the global env mid-flight: retry once
            ;; against the refreshed env
            (let [build (fn [x] (build-telescope-fvar x pairs nil body-form))
                  body-lam (try (build environment) (catch Exception _ (build @ansatz-env)))]
              {:type-ansatz (kernel-check @ansatz-env body-lam)})
            (elab-signature environment pairs ret-type-form)))
        environment (if (= '_ ret-type-form) @ansatz-env environment)
        ;; the expression-only fallback elaborates with a temporary axiom for the function; it
        ;; is never admitted to the session env (mentions-const? below refuses a survivor)
        tmp-env (delay (env/check-constant environment (env/mk-axiom cname [] type-ansatz)))
        top-match? (and (seq? body-form) (#{'match 'match-as} (first body-form)))
        ;; Lean FixedParams: a parameter changed by a structural self-call belongs in the motive
        generalized-self-params?
        (and top-match?
             (let [discr (second body-form)
                   param-names (mapv first pairs)
                   rec-pos (index-of param-names discr)]
               (and (<= 0 rec-pos)
                    (some (fn [form]
                            (and (seq? form)
                                 (= (first form) fn-name)
                                 (<= n (dec (count form)))
                                 (some (fn [i]
                                         (and (not= i rec-pos)
                                              (not= (nth (vec (rest form)) i) (nth param-names i))))
                                       (range n))))
                          (tree-seq coll? seq body-form)))))
        positions (when structural-candidate?
                    (structural-positions environment type-ansatz n candidate-positions))
        structural-matcher? (boolean (seq positions))
        lean-matchers? (and matcher-elaboration?
                            (or structural-matcher? (and (not recursive?) (not explicit-ih?))))
        body-result (when lean-matchers?
                      (or inferred-body
                          (build-telescope-fvar
                           environment pairs ret-type-form body-form
                           (cond-> matcher-opts
                             structural-matcher? (assoc :self-name fn-name :self-type type-ansatz)))))
        compiled-structural
        (when structural-matcher?
          (let [failures (atom [])
                result (some (fn [pos]
                               (try
                                 {:pos pos
                                  :expr (structural/compile-recursive-match
                                         (:env body-result) (:expr body-result) type-ansatz
                                         (:self-fvar-id body-result) pos n)}
                                 (catch Exception ex
                                   (swap! failures conj ex)
                                   nil)))
                             positions)]
            (or result
                (let [unexpected (first (remove #(= :non-structural-recursion (:kind (ex-data %))) @failures))
                      ex (or unexpected (last @failures))
                      measure (when-not unexpected (wf-guess-measure pairs body-form fn-name n))]
                  (cond
                    measure (throw (ex-info "auto-measure WF" {:kind ::redirect-wf :measure measure} ex))
                    unexpected (throw ex)
                    :else (throw (ex-info
                                  (str "Cannot verify recursive function `" fn-name
                                       "`: no structural parameter was found.")
                                  {:fn fn-name :kind :non-structural-recursion} ex)))))))
        rec-pos (:pos compiled-structural)
        body-ansatz (cond structural-matcher? (:expr compiled-structural)
                          lean-matchers? (:expr body-result)
                          :else (build-telescope-fvar @tmp-env pairs ret-type-form body-form))
        _ (when (mentions-const? body-ansatz cname)
            (if-let [m (wf-guess-measure pairs body-form fn-name n)]
              (throw (ex-info "auto-measure WF" {:kind ::redirect-wf :measure m}))
              (throw (ex-info
                      (str "Cannot verify recursive function `" fn-name "`: its recursive call isn't "
                           "structurally decreasing on a parameter.")
                      {:fn fn-name :kind :non-structural-recursion}))))
        ;; admitted on the real env (no axiom: every self-call has become an IH)
        definition-env (if lean-matchers? (:env body-result) environment)
        ;; Lean addPreDefinitions: a definition's hints are `regular (getMaxHeight value + 1)`, so the
        ;; kernel's lazy delta unfolds it before what it is defined with (opaque hints unfolded it
        ;; last, comparing a law with its own body by evaluating the body, writ-c7d.132)
        _ (reset! ansatz-env (env/check-constant definition-env
                                                 (env/mk-def cname [] type-ansatz body-ansatz
                                                             :hints {:regular (inc (u/get-max-height definition-env body-ansatz))})))
        _ (warn-if-uses-sorry! fn-name type-ansatz body-ansatz)
        _ (when (or structural-matcher? recursive? explicit-ih?)
            (swap! ansatz-env rec-ext/mark-as-recursive cname))
        ;; Lean Structural/Main.lean addSmartUnfoldingDef; its absence only loses Meta
        ;; unfolding's fallback, so a failure is reported, never fatal
        _ (when structural-matcher?
            (try
              (swap! ansatz-env sunfold/add-smart-unfolding-def cname [] type-ansatz
                     (e/instantiate1 (e/abstract1 (:expr body-result) (:self-fvar-id body-result))
                                     (e/const' cname []))
                     rec-pos)
              (catch Exception ex
                (when *verbose*
                  (println (str "  ⚠ " fn-name "._sunfold not added: " (ex-message ex)))))))
        ;; Lean addDecl creates no equation theorem (Meta/Eqns.lean): `f.eq_<i>` and `f.eq_def`
        ;; are reserved names realized on first request
        _ (swap! ansatz-env
                 (fn [environment]
                   (if (and (not structural-matcher?) (not recursive?) (not explicit-ih?)
                            (not (recursor-equations? environment body-ansatz n)))
                     (elab-eqns/mark-lazy-eqns environment cname)
                     (elab-eqns/mark-eqn-info
                      environment cname
                      {:kind :define-verified :fn-name (str fn-name) :n n :pairs pairs
                       :body-ansatz body-ansatz :body-expr (:expr body-result)
                       :self-fvar-id (:self-fvar-id body-result)
                       :structural-matcher? structural-matcher?
                       :leading-match-body leading-match-body :rec-pos rec-pos
                       :generalized-self-params? generalized-self-params?}))))]
    (when *verbose* (println "✓" fn-name))
    (str fn-name)))

;; --- mutual blocks ------------------------------------------------------------------------

(clojure.core/defn- mutual-equations
  "Lean Structural/Eqns.lean getEqnsFor? for a member of a mutual block.  Returns {:env :added}."
  [environment {:keys [fn-name source self-id rec-pos n]}]
  (let [cname (name/from-string fn-name)
        errors (atom [])
        {:keys [env names] errs :errors}
        (try (structural-eqns/constructor-equations environment fn-name source self-id rec-pos n)
             (catch Exception ex
               (report-equation-error! errors (str fn-name ".eq_1") ex)
               {:env environment :names [] :errors []}))]
    (doseq [[eqn ex] errs] (report-equation-error! errors eqn ex))
    {:env (eqns/register-eqn-thms env cname (vec names) @errors) :added (vec names)}))

(elab-eqns/register-eqns-generator!
 :structural-mutual {:eqns (fn [environment _ info] (mutual-equations environment info))})

(clojure.core/defn define-mutual-verified
  "Lean `mutual … end` for structurally recursive functions (Elab/PreDefinition/Structural):
  each function recurses on one argument whose type belongs to one inductive group, and becomes
  that type's `brecOn` with the block's motives and functionals.  `fns` is a vector of
  [fn-name params ret-type-form body-form] or {:name :params :ret :body :clj-surface}.  Returns
  the kernel names, in order."
  [fns]
  (let [fns (mapv (fn [f] (if (map? f) f (zipmap [:name :params :ret :body] f))) fns)]
    (atomic-definition
     (fn []
       (let [env0 (env)
             surface (fn [clj-surface] (if (some? clj-surface) clj-surface config/*clj-surface*))
             specs (mapv (fn [k {fn-name :name :keys [params ret body clj-surface]}]
                           (binding [config/*clj-surface* (surface clj-surface)]
                             (let [pairs (parse-params params)
                                   {type-ansatz :type-ansatz} (elab-signature env0 pairs ret)]
                               {:fn-name fn-name :pairs pairs :n (count pairs) :ret ret :body body
                                :clj-surface clj-surface
                                :cname (name/from-string (str fn-name)) :type type-ansatz
                                :self-id (+ 900001 k)})))
                         (range) fns)
             all-names (mapv :cname specs)
             ;; each body sees the block's functions as locals, unless a parameter shadows one
             [environment specs]
             (reduce (fn [[environment acc] {:keys [fn-name pairs ret body clj-surface] :as spec}]
                       (let [shadowed (set (map (comp str first) pairs))
                             selves (vec (keep (fn [{:keys [self-id fn-name type]}]
                                                 (when-not (shadowed (str fn-name)) [self-id fn-name type]))
                                               specs))
                             r (binding [config/*clj-surface* (surface clj-surface)]
                                 (build-telescope-fvar environment pairs ret body
                                                       {:lean-matchers? true :matcher-prefix (str fn-name)
                                                        :selves selves}))]
                         [(:env r) (conj acc (assoc spec :source (:expr r)))]))
                     [env0 []] specs)
             ;; the recursion argument: the discriminant of a leading match, else the first
             ;; parameter (Lean FindRecArg tries each)
             rec-pos (fn [{:keys [pairs body]}]
                       (let [names (mapv first pairs)
                             discr (when (and (seq? body) (#{'match 'match-as} (first body))) (second body))
                             i (if discr (index-of names discr) -1)]
                         (if (neg? i) 0 i)))
             values (structural/compile-mutual-recursive-match
                     environment (mapv (fn [{:keys [source type self-id n] :as spec}]
                                         {:source source :self-type type :self-id self-id
                                          :rec-pos (rec-pos spec) :arity n})
                                       specs))
             ;; Lean Structural/Main.lean: every member records the whole block in `all`
             environment (reduce (fn [environment [{:keys [cname type]} value]]
                                   (env/check-constant environment
                                                       (env/mk-def cname [] type value :all all-names
                                                                   :hints {:regular (inc (u/get-max-height environment value))})))
                                 environment (map vector specs values))
             _ (reset! ansatz-env environment)
             _ (doseq [[{:keys [fn-name cname type]} value] (map vector specs values)]
                 (swap! ansatz-env rec-ext/mark-as-recursive cname)
                 (warn-if-uses-sorry! fn-name type value))
             ;; the source with the block's functions as constants (but `keep`)
             as-constants (fn [source keep]
                            (reduce (fn [x {:keys [self-id cname]}]
                                      (if (= self-id keep) x
                                          (e/instantiate1 (e/abstract1 x self-id) (e/const' cname []))))
                                    source specs))]
         ;; Lean Structural/Eqns: constructor equations for every function of the block,
         ;; realized on request (mutual-equations)
         (doseq [{:keys [fn-name cname self-id n source] :as spec} specs]
           (swap! ansatz-env elab-eqns/mark-eqn-info cname
                  {:kind :structural-mutual :fn-name (str fn-name)
                   :source (as-constants source self-id) :self-id self-id
                   :rec-pos (rec-pos spec) :n n}))
         (when *verbose* (doseq [{:keys [fn-name]} specs] (println "✓" fn-name)))
         (mapv (comp str :fn-name) specs))))))

;; --- the macros -----------------------------------------------------------------------------

(clojure.core/defn runtime-name
  "Clojure spelling of a Lean name (Lean's Name.mangle escapes): `.` as `$dot$`, `$` as
  `$dollar$`.  Kernel names are never changed."
  [n]
  (with-meta (symbol (apply str (map #(case % \. "$dot$" \$ "$dollar$" (str %)) (str n))))
    (meta n)))

(clojure.core/defn- lean-surface
  "The surface mode an a/defn name and the current namespace choose: false for Lean style,
  true for Clojure surface, nil to leave config/*clj-surface* as bound."
  [fn-name]
  (cond (contains? (meta fn-name) :lean) (not (:lean (meta fn-name)))
        (config/lean-namespace? *ns*) false
        :else nil))

(declare mutual-inductive-form mutual-defns-form)

(clojure.core/defn- mutual-member-kind
  "What a `mutual` member declares (Lean Elab/Declaration.lean isMutualDefLike /
  isMutualInductive): :def for an a/defn, :inductive for an a/inductive, a/structure or a/class."
  [form]
  (let [head (when (seq? form) (first form))
        v (when (symbol? head) (try (resolve head) (catch Exception _ nil)))
        core-var (when (and (var? v) (= 'writ.lean.core (ns-name (:ns (meta v))))) (:name (meta v)))]
    (cond
      (or ('#{defn a/defn writ.lean.core/defn} head) (= 'defn core-var)) :def
      (or ('#{a/inductive writ.lean.core/inductive a/structure writ.lean.core/structure
              a/class writ.lean.core/class} head)
          ('#{inductive structure class} core-var))
      :inductive
      :else nil)))

(defmacro mutual
  "Lean `mutual … end`.  Either every member is an a/defn (structural mutual recursion over one
  inductive group), or every member is an a/inductive, a/structure or a/class (one kernel
  declaration for every type).
    (a/mutual
      (a/defn tree-size [t :- Tree] Nat (match t (leaf) 1 (node t f) (+ (tree-size t) (forest-size f) 1)))
      (a/defn forest-size [f :- Forest] Nat (match f (nil) 0 (cons t f) (+ (tree-size t) (forest-size f)))))"
  [& defns]
  (let [kinds (mapv mutual-member-kind defns)]
    (when (and (some #{:inductive} kinds) (not-every? #{:inductive} kinds))
      (throw (ex-info (str "invalid mutual block: either all elements of the block must be inductive/structure "
                           "declarations, or they must all be definitions/theorems/abbrevs")
                      {:kind :clj/refused :forms (mapv #(take 2 %) defns)}))))
  (if (and (seq defns) (every? #(= :inductive (mutual-member-kind %)) defns))
    (mutual-inductive-form defns)
    (mutual-defns-form defns)))

(clojure.core/defn- mutual-defns-form
  "a/mutual over a/defn members: the structural mutual recursion block."
  [defns]
  (let [parsed
        (mapv (fn [form]
                (let [[head fn-name params & more] form
                      _ (when-not (and (seq? form) ('#{defn a/defn writ.lean.core/defn} head) (symbol? fn-name) (vector? params))
                          (throw (ex-info (str "a/mutual expects a/defn forms, got " (pr-str (take 3 form)))
                                          {:kind :clj/refused :form form})))
                      meta? (metadata-params? params)
                      ret (if meta? (binder-type fn-name) (first more))
                      body-forms (if meta? more (rest more))
                      _ (when (some #{:termination-by} body-forms)
                          (throw (ex-info (str "a/mutual: :termination-by is not supported in a block (" fn-name ")")
                                          {:kind :clj/refused :fn fn-name})))
                      _ (when-not (= 1 (count body-forms))
                          (throw (ex-info (str "Refused a/mutual member " fn-name ": a body with several forms")
                                          {:kind :clj/refused :reason :multi-form-body :fn fn-name})))
                      _ (when (some #(get (meta fn-name) %) [:partial :check])
                          (throw (ex-info (str "a/mutual: ^:partial / ^:check are not supported in a block (" fn-name ")")
                                          {:kind :clj/refused :fn fn-name})))
                      nm (vary-meta fn-name dissoc :- :tag :lean)]
                  {:name nm :params params :ret ret :body (first body-forms)
                   :clj-surface (lean-surface fn-name)}))
              defns)
        names (gensym "names")]
    `(let [~names (define-mutual-verified '~parsed)]
       ~(vec (map-indexed (fn [i {:keys [name]}]
                            `(intern *ns* (with-meta '~(runtime-name name) '~(dissoc (meta name) :line :column))
                                     (nth ~names ~i)))
                          parsed)))))

(defmacro defn
  "Define a verified function.  Types are metadata on the binders and the name:
    (a/defn ^Nat double [^Nat n] (+ n n))
    (a/defn ^{:- (List Nat)} squares [^{:- (List Nat)} xs] (map (fn [x] (* x x)) xs))
  or the legacy :- form:
    (a/defn double [n :- Nat] Nat (+ n n))
  `^:lean` on the name elaborates the body in Lean style (Nat `-` truncates, tests need not be
  Bool, …); a namespace with `:ansatz/lean` metadata makes that the default.  Recursion must be
  structural.  The definition is added to the current env; the Var (named with Lean's mangling
  of `.` and `$`) holds the kernel name."
  [fn-name params & more]
  (let [meta? (metadata-params? params)
        ret-type (if meta? (binder-type fn-name) (first more))
        body-and-opts (if meta? more (rest more))
        [opts body extra] (if (= :termination-by (first body-and-opts))
                            [{:termination-by (second body-and-opts)} (nth body-and-opts 2)
                             (drop 3 body-and-opts)]
                            [{} (first body-and-opts) (rest body-and-opts)])
        _ (when (seq extra)
            (throw (ex-info (str "Refused a/defn " fn-name ": a body with several forms — the "
                                 "forms before the last would only run for effects, and bodies are pure")
                            {:kind :clj/refused :reason :multi-form-body :form (cons body extra)
                             :hint "keep only the value form"})))
        _ (when (:partial (meta fn-name))
            (throw (ex-info (str "Refused a/defn " fn-name ": ^:partial (a trusted axiom) is not supported")
                            {:kind :clj/refused :reason :partial :fn fn-name})))
        body (list-literal/shallow-spines body)
        clj-surface (lean-surface fn-name)
        nm (vary-meta fn-name dissoc :- :tag :partial :check :lean)
        definition (if (:termination-by opts)
                     `(define-verified-wf '~nm '~params '~ret-type '~body '~(:termination-by opts))
                     `(define-verified '~nm '~params '~ret-type '~body))
        definition (if (some? clj-surface)
                     `(binding [config/*clj-surface* ~clj-surface] ~definition)
                     definition)]
    `(def ~(runtime-name nm) ~definition)))

(defmacro theorem
  "Prove a theorem by tactics.
    (a/theorem add-zero [n :- Nat] (= Nat (+ n 0) n) (simp Nat.add_zero))"
  [thm-name params prop & tactics]
  `(prove-theorem '~thm-name '~params '~prop '~(vec tactics)))

(defmacro deftheorem
  "Idempotent `theorem` (install-theorem!): proves and installs unless present; re-raises a
  failure."
  [thm-name params prop & tactics]
  `(install-theorem! '~thm-name '~params '~prop '~(vec tactics)))

;; --- unification hints ------------------------------------------------------------------------

(clojure.core/defn- hint-telescope
  "The value `fun xs => body` and type `∀ xs, Prop` of a hint whose statement elaborated to the
  ∀-telescope `t` over `n` binders."
  [t n]
  (if (zero? n)
    [t (e/sort' lvl/zero)]
    (let [[v ty] (hint-telescope (e/forall-body t) (dec n))]
      [(e/lam (e/forall-name t) (e/forall-type t) v (e/forall-info t))
       (e/forall' (e/forall-name t) (e/forall-type t) ty (e/forall-info t))])))

(clojure.core/defn add-unif-hint!
  "Lean's `unif_hint name binders where c₁ ≟ d₁, … ⊢ lhs ≟ rhs` (Init/NotationExtra.lean): the
  definition `name binders : Sort _ := c₁ = d₁ → … → lhs = rhs` with the `@[unification_hint]`
  attribute.  `constraints` are [c d] pairs, `pattern` is [lhs rhs].  Returns the name."
  [hint-name params constraints [lhs rhs]]
  (atomic-definition
   (fn []
     (let [environment (env)
           pairs (parse-params params)
           body (reduce (fn [acc [c d]] (list '=> (list '= c d) acc))
                        (list '= lhs rhs) (reverse constraints))
           statement (:type-ansatz (elab-signature environment pairs body))
           [value type] (hint-telescope statement (count pairs))
           cname (name/from-string (str hint-name))
           height (inc (u/get-max-height environment value))]
       (swap! ansatz-env
              (fn [environment]
                (-> (env/check-constant environment (env/mk-def cname [] type value :hints {:regular height}))
                    (meta/add-unification-hint cname))))
       cname))))

(clojure.core/defn- unif-constraint [form]
  (if (and (seq? form) (= 3 (count form)) (contains? #{'=?= '≟} (first form)))
    (vec (rest form))
    (throw (ex-info (str "unif-hint: expected (=?= lhs rhs), got " (pr-str form)) {:form form}))))

(defmacro unif-hint
  "Lean's `unif_hint` command: declare and register a unification hint.
    (a/unif-hint not-hint [p :- Prop] (=?= (Not p) (=> p False)))
  The last form is the pattern, the ones before it the constraints."
  [hint-name params & forms]
  (when (empty? forms)
    (throw (ex-info "unif-hint: a pattern (=?= lhs rhs) is required" {:name hint-name})))
  (let [cs (mapv unif-constraint forms)]
    `(add-unif-hint! '~hint-name '~params '~(pop cs) '~(peek cs))))

;; --- inductive types and structures --------------------------------------------------------------

(clojure.core/defn derive-injectivity!
  "Lean's mkInjectiveTheorems for a DSL inductive or structure: `C.inj` and `C.injEq`, the latter
  registered as a simp lemma.  One env update or none; a failure is raised."
  [type-name]
  (try
    (swap! ansatz-env
           (fn [environment]
             (let [env' (injective/mk-injective-theorems environment type-name)
                   ctors (:ctors (env/lookup env' (name/from-string type-name)))
                   new (filter #(and (env/lookup env' (name/mk-str % "injEq"))
                                     (not (env/lookup environment (name/mk-str % "injEq"))))
                               ctors)]
               (first (attrs/import-attr-tuples
                       env' (mapv (fn [c] ["simp" (str c ".injEq") nil 1000]) new) {})))))
    (catch Exception t
      (throw (ex-info (str "failed to generate injectivity theorems for " type-name ": " (ex-message t))
                      {:kind :injectivity-error :type type-name} t)))))

(clojure.core/defn- inductive-view
  "The view (Lean InductiveView) an a/inductive form declares: name, parameters, constructors
  and options."
  [type-name params body]
  (let [[opts body] (if (= :in (first body)) [{:in (second body)} (drop 2 body)] [{} body])
        [opts body] (if (= :indices (first body)) [(assoc opts :indices (second body)) (drop 2 body)] [opts body])
        ;; Lean's `set_option inductive.autoPromoteIndices false`
        [opts body] (if (= :promote-indices? (first body))
                      [(assoc opts :promote-indices? (second body)) (drop 2 body)]
                      [opts body])
        body-vec (vec body)
        [opts body-vec] (let [n (count body-vec)]
                          (if (and (>= n 2) (= :deriving (nth body-vec (- n 2))))
                            [(assoc opts :deriving (nth body-vec (- n 1))) (subvec body-vec 0 (- n 2))]
                            [opts body-vec]))
        parse-ctor (fn [c]
                     (if (sequential? c)
                       (let [cname (first c)
                             parts (rest c)
                             where-idx (index-of parts :where)
                             [fields where-exprs] (if (neg? where-idx)
                                                    [parts nil]
                                                    [(take where-idx parts) (first (drop (inc where-idx) parts))])
                             flat-fields (vec (apply concat fields))]
                         (if where-exprs
                           [cname flat-fields (vec where-exprs)]
                           [cname flat-fields]))
                       [c []]))]
    (merge {:kind :inductive :name (str type-name) :params params :ctors (mapv parse-ctor body-vec)}
           opts)))

(declare elab-inductive-views!)

(defmacro inductive
  "Define an inductive type with constructors.
    (a/inductive Color [] (red) (green) (blue))
  Indexed families use :indices and :where clauses:
    (a/inductive Vec [α Type] :indices [n Nat]
      (nil :where [0])
      (cons [a α] [m Nat] [tail (Vec α m)] :where [(+ m 1)]))"
  [type-name params & body]
  `(do (elab-inductive-views! '~[(inductive-view type-name params body)])
       nil))

(clojure.core/defn add-inherited-accessors!
  "For a structure CHILD that `:extends` PARENT (the packed subobject field `to{PARENT}`), the
  inherited field accessors (Lean's subobject model): each an :abbrev
    CHILD.f := λ {params} (s : CHILD params) => PARENT.f parentArgs (CHILD.to{PARENT} params s)
  Parent field names come from the structure registry.  Skips fields the child overrides."
  ([child-str parent-str to-field n-params] (add-inherited-accessors! child-str parent-str to-field n-params false))
  ([child-str parent-str to-field n-params class?]
   (let [env0 (env)
         child-name (name/from-string child-str)
         parent-fields (get-in @structure-registry [parent-str :fields])
         ci (env/lookup env0 child-name)
         lvl-params (vec (:level-params ci))
         lvl-levels (mapv lvl/param lvl-params)
         ind-type (:type ci)
         param-types (loop [t ind-type i 0 acc []]
                       (if (and (< i n-params) (e/forall? t))
                         (recur (e/forall-body t) (inc i) (conj acc (e/forall-type t)))
                         acc))
         ;; the parameters' binder kinds (an instance parameter stays instance-implicit)
         param-infos (loop [t ind-type i 0 acc []]
                       (if (and (< i n-params) (e/forall? t))
                         (recur (e/forall-body t) (inc i)
                                (conj acc (meta-structure/projection-binder-info (e/forall-info t) class?)))
                         acc))
         ind-applied (reduce (fn [a i] (e/app a (e/bvar (- n-params i 1))))
                             (e/const' child-name lvl-levels) (range n-params))
         param-bvar (fn [i] (e/bvar (- n-params i)))
         to-name (name/from-string (str child-str "." to-field))
         to-app (e/app (reduce (fn [a i] (e/app a (param-bvar i)))
                               (e/const' to-name lvl-levels)
                               (range n-params))
                       (e/bvar 0))
         ;; the subobject's type `PARENT args`, read off the projection's own type under the
         ;; binders {params} (self)
         [parent-head parent-args] (e/get-app-fn-args
                                    (loop [t (:type (env/lookup! env0 to-name)) k 0]
                                      (if (<= k n-params) (recur (e/forall-body t) (inc k)) t)))]
     (doseq [f parent-fields
             :let [child-f (name/from-string (str child-str "." f))]
             :when (not (env/lookup (env) child-f))]
       (let [parent-f (reduce e/app (e/const' (name/from-string (str parent-str "." f))
                                              (e/const-levels parent-head))
                              parent-args)
             body (e/app parent-f to-app)
             val (e/lam "self" ind-applied body :default)
             val (loop [i (dec n-params) b val]
                   (if (< i 0) b (recur (dec i) (e/lam "p" (nth param-types i) b (nth param-infos i)))))
             ty (tc/infer-type (tc/mk-tc-state (env)) val)
             cidef (env/mk-def child-f lvl-params ty val :hints :abbrev)]
         ;; reducible, so that it unfolds to the composition Lean elaborates in its place
         (reset! ansatz-env (meta/set-reducible (env/check-constant (env) cidef) child-f)))))))

(clojure.core/defn rewrite-inherited-field-refs
  "Rewrite references to a parent's field names inside a child structure field-type form into
  explicit subobject projections (Lean's `fromSubobject` resolution, Elab/Structure.lean): a free
  reference to parent field `f` becomes `(@Parent.f carrier… toField)`.  A binder that shadows
  the subobject field or a carrier symbol, with an inherited field referenced in its scope, is
  refused."
  [form field-set parent-sym carrier-args to-field]
  (let [generated (into #{(str to-field)}
                        (map str) (filter symbol? (tree-seq coll? seq (vec carrier-args))))
        sep? #(contains? #{":" ":-" ","} (str %))]
    (letfn [(bind [scope n]
              (let [n (str n)]
                (cond-> (update scope :fields disj n)
                  (generated n) (update :captured conj n))))
            (rw [form scope]
              (cond
                (and (symbol? form) (contains? (:fields scope) (str form)))
                (if (seq (:captured scope))
                  (throw (ex-info (str "structure: the inherited field `" form "` is referenced under a binder "
                                       "that shadows " (pr-str (vec (:captured scope))))
                                  {:field (str form) :shadowed (:captured scope)}))
                  (apply list (symbol (str "@" parent-sym "." form)) (concat carrier-args [to-field])))

                (and (seq? form) (symbol? (first form)) (vector? (second form))
                     (contains? #{"forall" "∀" "lam" "λ" "exists" "∃"} (str (first form))))
                (let [[head binders & body] form
                      [out scope'] (loop [ts binders out [] scope scope pending nil]
                                     (if-let [t (first ts)]
                                       (cond
                                         (sep? t) (recur (rest ts) (conj out t) scope pending)
                                         (nil? pending) (recur (rest ts) (conj out t) scope [t])
                                         :else (recur (rest ts) (conj out (rw t scope))
                                                      (bind scope (first pending)) nil))
                                       [out scope]))]
                  (apply list head out (map #(rw % scope') body)))

                (and (seq? form) (contains? #{"fn" "fn*"} (str (first form))))
                (let [[head & more] form
                      [self more] (if (symbol? (first more)) [(first more) (rest more)] [nil more])
                      [wrapped? params body] (cond
                                               (vector? (first more)) [false (first more) (rest more)]
                                               (and (seq? (first more)) (vector? (ffirst more)) (nil? (next more)))
                                               [true (ffirst more) (rest (first more))]
                                               :else [nil nil nil])]
                  (if (nil? params)
                    (apply list (map #(rw % scope) form))
                    (let [[params' scope'] (reduce (fn [[out scope] [n t binfo]]
                                                     [(cond-> (conj out n :- (rw t scope))
                                                        (= binfo :inst-implicit) (conj :inst)
                                                        (= binfo :implicit) (conj :implicit))
                                                      (bind scope n)])
                                                   [[] scope]
                                                   (ingest/parse-params params))
                          body' (map #(rw % scope') body)]
                      (apply list head (concat (when self [self])
                                               (if wrapped? [(apply list params' body')] (cons params' body')))))))

                (and (seq? form) (= "let" (str (first form))) (vector? (second form)))
                (let [[head bindings & body] form
                      typed (vec (remove #(contains? #{":" ":-" "=" ","} (str %)) bindings))]
                  (if (and (= 3 (count typed)) (= 1 (count body)))
                    (let [[n t v] typed]
                      (apply list head [n (rw t scope) (rw v scope)] (map #(rw % (bind scope n)) body)))
                    (let [[out scope'] (reduce (fn [[out scope] [n & v]]
                                                 (if (seq v)
                                                   [(conj out n (rw (first v) scope)) (bind scope n)]
                                                   [(conj out n) scope]))
                                               [[] scope] (partition-all 2 bindings))]
                      (apply list head out (map #(rw % scope') body)))))

                (seq? form) (apply list (map #(rw % scope) form))
                (vector? form) (mapv #(rw % scope) form)
                :else form))]
      (rw form {:fields (set field-set) :captured #{}}))))

(clojure.core/defn add-parent-instances!
  "Lean Elab/Structure.lean:addParentInstances, for one direct parent."
  [child parent projection]
  (let [classes (env/get-extension (env) :classes #{})]
    (when (and (contains? classes child) (contains? classes parent))
      (swap! ansatz-env instance/register-instance (name/from-string projection)))))

(clojure.core/defn- structure-view
  "The view an a/structure form declares (Lean StructView)."
  [type-name params fields]
  (let [[opts fields] (loop [o {} fs fields]
                        (if (and (keyword? (first fs)) (#{:in :extends :class :deriving} (first fs)))
                          (recur (assoc o (first fs) (second fs)) (drop 2 fs))
                          [o fs]))
        [opts fields] (let [fs (vec fields) n (count fs)]
                        (if (and (>= n 2) (= :deriving (nth fs (- n 2))))
                          [(assoc opts :deriving (nth fs (dec n))) (subvec fs 0 (- n 2))]
                          [opts fields]))
        extends-form (:extends opts)
        _ (when (and extends-form (not (and (sequential? extends-form) (symbol? (first extends-form)))))
            (throw (ex-info "structure :extends expects a single (Parent carrier…) form; multiple inheritance not yet implemented"
                            {:extends extends-form})))
        parent-sym (when extends-form (first extends-form))
        to-field (when parent-sym (symbol (str "to" parent-sym)))
        base-field-specs (mapv (fn [f]
                                 (if (sequential? f)
                                   [(first f) (second f)]
                                   (throw (ex-info "structure field must be (name type)" {:field f}))))
                               fields)]
    (cond-> {:kind :structure :name (str type-name) :params params :fields base-field-specs
             ;; the packed subobject field comes first when extending
             :field-names (mapv str (cond->> (map first base-field-specs) to-field (cons to-field)))
             :class? (boolean (:class opts))}
      extends-form (assoc :extends extends-form :parent parent-sym :to-field to-field)
      (:in opts) (assoc :in (:in opts))
      (:deriving opts) (assoc :deriving (:deriving opts)))))

(clojure.core/defn- structure-ctor-spec
  "A structure's one constructor `mk` (Lean mkCtor) as a constructor spec; when extending, the
  packed parent `to<Parent>` is field 0 and references to the parent's fields in the new fields'
  types become subobject projections."
  [{:keys [fields extends parent to-field]}]
  (let [fields (if extends
                 (let [pfields (set (get-in @structure-registry [(str parent) :fields]))]
                   (into [[to-field extends]]
                         (map (fn [[f t]] [f (rewrite-inherited-field-refs t pfields parent (vec (rest extends)) to-field)]))
                         fields))
                 fields)]
    [(symbol "mk") (vec (mapcat identity fields))]))

(clojure.core/defn elab-inductive-views!
  "Lean Elab/MutualInductive.lean elabInductiveViews and its finalization for the views of one
  a/inductive or a/structure (one view) or of an a/mutual block of them:
    1. one kernel declaration and the auxiliary constructions (writ.lean.inductive/define-inductives);
    2. unless a class: SizeOf for the block and each type's injectivity theorems (a failure here
       installs nothing);
    3. per structure: its projections, the inherited accessors of an :extends parent, the
       structure registry;
    4. the class attribute, then a class's parent instances.
  Deriving handlers are not ported: a :deriving clause is refused.  Returns nil."
  [views]
  (let [names (mapv :name views)
        _ (when-let [v (first (filter #(and (:parent %) (some #{(str (:parent %))} names)) views))]
            (throw (ex-info "Structure cannot extend types defined in the same mutual block"
                            {:structure (:name v) :parent (str (:parent v))})))
        _ (when-let [v (first (filter (comp seq :deriving) views))]
            (throw (ex-info (str "deriving handlers are not supported (" (:name v) " :deriving "
                                 (pr-str (:deriving v)) ")")
                            {:kind :clj/refused :type (:name v) :deriving (:deriving v)})))
        views (mapv (fn [v] (if (= :structure (:kind v))
                              (assoc v :ctors [(structure-ctor-spec v)]
                                     :projections (mapv #(str (:name v) "." %) (:field-names v)))
                              v))
                    views)
        class? (boolean (:class? (first views)))
        before @ansatz-env]
    (inductive/define-inductives (env) (mapv #(select-keys % [:name :params :ctors :in :indices :class? :projections]) views)
      :promote-indices? (not-any? #(false? (:promote-indices? %)) views))
    ;; Lean: `unless view0.isClass` — SizeOf for the block, then each type's injectivity
    ;; theorems; a failure installs nothing
    (when-not class?
      (wf-derive-sizeof! (first names))
      (try (doseq [n names] (derive-injectivity! n))
           (catch Exception t (reset! ansatz-env before) (throw t))))
    (doseq [{n :name :keys [kind projections extends parent to-field field-names]} views
            :when (= :structure kind)
            :let [np (:num-params (env/lookup! (env) (name/from-string n)))]]
      ;; Lean Meta/Structure.lean mkProjections
      (swap! ansatz-env meta-structure/mk-projections n projections np class?)
      (when extends (add-inherited-accessors! n (str parent) (str to-field) np class?))
      (swap! structure-registry assoc n {:fields field-names}))
    ;; the @[class] attribute, then finalize: the parent projection is an instance
    (when class?
      (let [{n :name :keys [extends parent to-field]} (first views)]
        (swap! ansatz-env env/with-extension :classes (conj (env/get-extension (env) :classes #{}) n))
        (when extends (add-parent-instances! n (str parent) (str n "." to-field)))))
    nil))

(defmacro structure
  "Define a structure (a single-constructor inductive with projections).
    (a/structure Pair [α Type β Type] (fst α) (snd β))
  Fields are (name type) pairs; the constructor is `mk`.  Single inheritance with
  `:extends (Parent carrier…)` embeds the parent as the packed field `to<Parent>`."
  [type-name params & fields]
  `(do (elab-inductive-views! '~[(structure-view type-name params fields)])
       nil))

(clojure.core/defn- mutual-inductive-form
  "a/mutual over a/inductive, a/structure and a/class members (Lean elabMutualInductive)."
  [forms]
  (let [views (mapv (fn [[head type-name params & body]]
                      (case (clojure.core/name head)
                        "inductive" (inductive-view type-name params body)
                        "structure" (structure-view type-name params body)
                        "class" (structure-view type-name params (list* :class true body))))
                    forms)]
    `(do (elab-inductive-views! '~views)
         nil)))

(defmacro class
  "Define a typeclass structure; class parents supply inherited instances."
  [type-name params & fields]
  `(structure ~type-name ~params :class true ~@fields))

;; --- do-notation --------------------------------------------------------------------------

(clojure.core/defn do*
  "Desugar do-notation into Bind.bind / Pure.pure s-expressions:
    (a/do* [x <- expr1] [_ <- expr2] (Pure.pure result))
  is (Bind.bind expr1 (fn [x] (Bind.bind expr2 (fn [_] (Pure.pure result)))))."
  [& steps]
  (if (= 1 (count steps))
    (first steps)
    (let [step (first steps)
          rest-steps (rest steps)]
      (if (and (vector? step) (= '<- (second step)))
        (list 'Bind.bind (nth step 2) (list 'fn [(first step)] (apply do* rest-steps)))
        (list 'Bind.bind step (list 'fn ['_] (apply do* rest-steps)))))))
