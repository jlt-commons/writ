(ns writ.lean.reachable
  "Reachable states and inductive invariants in writ's Lean library, ported from Veil and
  Quint (both Apache 2.0, see NOTICE) as directly as writ's front end allows.

  The library (`install-library!`), from Veil's
  Veil/Core/Tools/ModelChecker/TransitionSystem.lean and
  Veil/Core/Tools/Synthesizer/Soundness.lean:

    structure Writ.RTS (ρ σ l : Type) where
      assumptions : ρ → Prop
      init        : ρ → σ → Prop
      tr          : ρ → σ → l → σ → Prop
    def Writ.RTS.next sys th s s' := ∃ lbl, sys.tr th s lbl s'
    inductive Writ.RTS.reachable sys th : σ → Prop
      | init : ∀ s, sys.assumptions th → sys.init th s → reachable s
      | step : ∀ s s', reachable s → sys.next th s s' → reachable s'
    theorem Writ.RTS.reachable_assumptions
    def     Writ.RTS.Invariant sys p := ∀ th s, sys.reachable th s → p th s
    theorem Writ.RTS.invariant_of_inductive   (initial states have p, every step keeps it)
    theorem Writ.RTS.Invariant.mono
    theorem Writ.RTS.not_invariant_of_reachable

  Each proof is the Veil proof, tactic for tactic (`induction h with | init .. | step ..`,
  `obtain ⟨lbl, htr⟩ := hn`), so the kernel checks the same argument.

  A behaviour spec's transition system (`spec-system!`), from Quint's Quint/Steps.lean
  (`#gen_steps`) and Quint/Obligation.lean (`holds%`, `holds_by_invariants`):

    inductive G.Pos | p0 | p1 | ...           one constructor per position: each step a
                                              run may enter, each outcome in :out it may end in
    structure G.State where pos : G.Pos, v : CljM.V, st : CljM.V
                                              the value passed and the vars' map
    structure G.Theory where                  the code's semantics, left abstract:
      init : CljM.V → CljM.V → Prop           what the first step may be entered on
      I A  : G.Pos → CljM.V → CljM.V → Prop   the invariant and its strengthening
      t_i  : CljM.V → CljM.V → CljM.V → CljM.V → Prop   one per transition (v st v' st')
    inductive G.Initial th : G.State → Prop   Quint's `Initial`, its one constructor
    inductive G.Step th : G.State → G.State → Prop   Quint's `Step`, one constructor per
                                              transition of the graph, from its position to
                                              its target's
    def G.assumptions th                      the obligations: the first step's inputs meet
                                              I ∧ A, and each transition keeps I ∧ A
    def G.rts : Writ.RTS G.Theory G.State Unit
    theorem G.reachable_induction             Quint's, by invariant_of_inductive
    theorem G.holds : holds% I                Quint's `holds_by_invariants`: Invariant.mono
                                              of invariant_of_inductive over I ∧ A, each
                                              case of Step closed by its own obligation

  `holds%` (`holds-statement`) is the exact statement a kernel-checked invariant makes:
  I holds of every reachable state, under every theory that meets the obligations.  A
  theorem is held to it (`check-holds!`), so a proof of anything weaker, of I ∧ A only
  where both hold, or of an invariant at fewer positions, does not count, as Quint checks
  a proof against `holds% p`.

  Where writ diverges: Veil states a module's actions by its own DSL and discharges each
  obligation by SMT (lean-smt reconstruction); here the theory's transitions are left
  abstract and the obligations are hypotheses of the theory (`assumptions`), each one
  discharged as an ordinary writ law over the code (writ.spec.behaviour-induction), tested,
  proved by writ's prover or checked by the kernel route over writ's Lean model of the
  code.  No SMT is involved.  The composition, that those obligations for exactly the
  graph's transitions make I an invariant, is what the kernel checks here."
  (:require [clojure.string :as str]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.state :as state]))

;; ── The library: Veil's transition systems and their invariants ────────────────────────

(def library-forms
  "Veil's RelationalTransitionSystem, `reachable` and its Soundness theorems, as writ's front
  end reads them."
  '[(a/structure Writ.RTS [ρ Type σ Type l Type]
      (assumptions (=> ρ Prop))
      (init (=> ρ σ Prop))
      (tr (=> ρ σ l σ Prop)))
    (a/defn Writ.RTS.next [ρ :- Type, σ :- Type, l :- Type, sys :- (Writ.RTS ρ σ l), th :- ρ, s :- σ, s' :- σ] Prop
      (Exists (fn [lbl :- l] (Writ.RTS.tr ρ σ l sys th s lbl s'))))
    (a/inductive Writ.RTS.reachable [ρ Type σ Type l Type sys (Writ.RTS ρ σ l) th ρ] :in Prop :indices [s σ]
      (init [s σ] [has (Writ.RTS.assumptions ρ σ l sys th)] [h (Writ.RTS.init ρ σ l sys th s)] :where [s])
      (step [s σ] [s' σ] [hr (Writ.RTS.reachable ρ σ l sys th s)] [hn (Writ.RTS.next ρ σ l sys th s s')] :where [s']))
    (a/theorem Writ.RTS.reachable_assumptions
      [ρ :- Type, σ :- Type, l :- Type, sys :- (Writ.RTS ρ σ l), th :- ρ, s :- σ, h :- (Writ.RTS.reachable ρ σ l sys th s)]
      (Writ.RTS.assumptions ρ σ l sys th)
      (induction h) (assumption) (assumption))
    (a/defn Writ.RTS.Invariant [ρ :- Type, σ :- Type, l :- Type, sys :- (Writ.RTS ρ σ l), p :- (=> ρ σ Prop)] Prop
      (forall [th :- ρ, s :- σ] (=> (Writ.RTS.reachable ρ σ l sys th s) (p th s))))
    (a/theorem Writ.RTS.invariant_of_inductive
      [ρ :- Type, σ :- Type, l :- Type, sys :- (Writ.RTS ρ σ l), p :- (=> ρ σ Prop),
       hinit :- (forall [th :- ρ, s :- σ] (=> (Writ.RTS.assumptions ρ σ l sys th) (Writ.RTS.init ρ σ l sys th s) (p th s))),
       hstep :- (forall [th :- ρ, s :- σ, lbl :- l, s' :- σ]
                  (=> (Writ.RTS.assumptions ρ σ l sys th) (p th s) (Writ.RTS.tr ρ σ l sys th s lbl s') (p th s')))]
      (Writ.RTS.Invariant ρ σ l sys p)
      (intro th s h)
      (induction h :with [(init s has hs) (exact (hinit th s has hs))]
                         [(step s s' hr hn ih)
                          (obtain [lbl htr] := hn)
                          (exact (hstep th s lbl s' (Writ.RTS.reachable_assumptions ρ σ l sys th s hr) ih htr))]))
    (a/theorem Writ.RTS.Invariant.mono
      [ρ :- Type, σ :- Type, l :- Type, sys :- (Writ.RTS ρ σ l), p :- (=> ρ σ Prop), q :- (=> ρ σ Prop),
       h :- (Writ.RTS.Invariant ρ σ l sys p), hpq :- (forall [th :- ρ, s :- σ] (=> (p th s) (q th s)))]
      (Writ.RTS.Invariant ρ σ l sys q)
      (exact (fn [th :- ρ, s :- σ, hr :- (Writ.RTS.reachable ρ σ l sys th s)] (hpq th s (h th s hr)))))
    (a/theorem Writ.RTS.not_invariant_of_reachable
      [ρ :- Type, σ :- Type, l :- Type, sys :- (Writ.RTS ρ σ l), p :- (=> ρ σ Prop), th :- ρ, s :- σ,
       hr :- (Writ.RTS.reachable ρ σ l sys th s), hs :- (Not (p th s))]
      (Not (Writ.RTS.Invariant ρ σ l sys p))
      (exact (fn [h :- (Writ.RTS.Invariant ρ σ l sys p)] (hs (h th s hr)))))])

(def certificate-library-forms
  "A model check's certificate's lemmas: P of every block i < n, from a proof of each
  (`certificate!`)."
  '[(a/theorem Writ.MC.forall_lt_zero [P :- (=> Nat Prop)] (forall [i :- Nat] (=> (< i 0) (P i)))
      (intro i h) (exact (absurd h (Nat.not_lt_zero i))))
    (a/theorem Writ.MC.forall_lt_succ
      [P :- (=> Nat Prop), n :- Nat, h :- (forall [i :- Nat] (=> (< i n) (P i))), hn :- (P n)]
      (forall [i :- Nat] (=> (< i (+ n 1)) (P i)))
      (intro i hi)
      (exact (Or.elim (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi))
                      (fn [hl :- (< i n)] (h i hl))
                      (fn [he :- (= Nat i n)] (Eq.mpr (congrArg P he) hn)))))])

(def ^:private lean-ns 'writ.lean.reachable.kernel)

(defn- the-lean-ns []
  (state/prepared-ns lean-ns #(binding [*ns* %] (refer-clojure) (require '[writ.lean.core :as a]))))

(defn eval-forms!
  "Evaluate generated declaration forms quietly, Lean-style, in a namespace of their own,
  as one build (a/atomically): when a form fails, none of the forms' declarations is kept."
  [forms]
  (binding [a/*verbose* false
            config/*clj-surface* false
            *ns* (the-lean-ns)]
    (a/atomically #(doseq [f forms] (eval f)))))

(defn- declared? [n] (some? (env/lookup (a/env) (name/from-string (str n)))))

(defn budgeted!
  "Run build!, a spec's system built and kernel-checked (`spec-system!`, writ.lean.temporal's,
  writ.lean.action's, writ.lean.action-live's), as check-law runs a law: under a budget of
  max-heartbeats, the meta layer's and the kernel's together, and a wall-clock safety stop
  timeout-ms from now (config/with-limits), and as one build (a/atomically), so a build that
  throws, a limit running out among the reasons, leaves none of its declarations in the
  session. Work off the clock (config/off-the-clock: the libraries every system shares) spends
  neither. Never throws: {:value v} or {:thrown t :budget? b :limit l}, l :heartbeats or
  :wall-clock when b; with :heartbeats, those spent, :ms, its wall time, and :charged-ms, the
  part of it charged to the safety stop."
  [max-heartbeats timeout-ms build!]
  (let [t0 (System/nanoTime)
        d (+ t0 (* 1000000 (long timeout-ms)))
        hb (config/heartbeats-left max-heartbeats)
        off (volatile! 0)
        r (try {:value (a/atomically
                        #(config/with-limits hb d
                           (try (build!) (finally (vreset! off (config/off-clock-ns d))))))}
               (catch Throwable t
                 (let [limit (or (config/stop-limit t)
                                 (when (neg? @hb) :heartbeats)
                                 (when (> (System/nanoTime) (+ d @off)) :wall-clock))]
                   (cond-> {:thrown t :budget? (some? limit)} limit (assoc :limit limit)))))
        ms (quot (- (System/nanoTime) t0) 1000000)]
    (assoc r :ms ms :charged-ms (max 0 (- ms (quot @off 1000000)))
           :heartbeats (config/heartbeats-spent hb max-heartbeats))))

(defn install-library!
  "Admit the library on the current env (it needs CljM.V for the specs' systems, so install
  the model first).  Idempotent."
  []
  (locking #'install-library!
    (when-not (declared? "Writ.RTS.not_invariant_of_reachable")
      (eval-forms! library-forms))
    (when-not (declared? "Writ.MC.forall_lt_succ")
      (eval-forms! certificate-library-forms)))
  :installed)

;; ── A behaviour spec's transition system: Quint's #gen_steps and holds% ─────────────────

(defn- sym [& parts] (symbol (apply str parts)))

(defn system-name
  "A Lean name for the system of graph `gname` whose shape is `shape`: the graph's name,
  made a Lean identifier, and a hash of the shape, so a changed graph is a new system."
  [gname shape]
  (str "WritInd." (str/replace (str gname) #"[^A-Za-z0-9_]" "_") "_" (Integer/toHexString (bit-and (hash shape) 0x7fffffff))))

(defn- position-names
  "Lean constructor names for positions ps: p0, p1, ... in order."
  [ps]
  (into {} (map-indexed (fn [i p] [p (sym "p" i)]) ps)))

(defn- conj-of
  "The right-nested conjunction of props, True for none."
  [props]
  (case (count props)
    0 'True
    1 (first props)
    (reduce (fn [acc p] (list 'And p acc)) (last props) (reverse (butlast props)))))

(defn- proj
  "The proof term of the i-th of n right-nested conjuncts of h (conj-of)."
  [h i n]
  (let [inner (nth (iterate #(list 'And.right %) h) i)]
    (if (< i (dec n)) (list 'And.left inner) inner)))

;; holds% I: Quint's statement of an invariant's obligation, for every theory
(defn holds-form
  "The statement `holds% I` of system G: I holds of every reachable state, under every theory
  that meets G's assumptions."
  [G]
  (let [Th (sym G ".Theory") St (sym G ".State")]
    (list 'forall ['th :- Th, 's :- St]
          (list '=> (list 'Writ.RTS.reachable Th St 'Unit (sym G ".rts") 'th 's)
                (list (sym G ".Theory.I") 'th (list (sym St ".pos") 's) (list (sym St ".v") 's) (list (sym St ".st") 's))))))

(defn- reachable-induction-form
  "Quint's reachable_induction for system G, by invariant_of_inductive."
  [G]
  (let [Th (sym G ".Theory") St (sym G ".State")
        rts-args [Th St 'Unit (sym G ".rts")]]
    (list 'a/theorem (sym G ".reachable_induction")
          ['P :- (list '=> Th St 'Prop)
           'h0 :- (list 'forall ['th :- Th, 's :- St]
                        (list '=> (list (sym G ".assumptions") 'th) (list (sym G ".Initial") 'th 's) '(P th s)))
           'hs :- (list 'forall ['th :- Th, 's :- St, 's' :- St]
                        (list '=> (list (sym G ".assumptions") 'th) '(P th s) (list (sym G ".Step") 'th 's 's') '(P th s')))
           'th :- Th, 'st :- St, 'hr :- (list* 'Writ.RTS.reachable (conj rts-args 'th 'st))]
          '(P th st)
          (list 'exact (list* 'Writ.RTS.invariant_of_inductive
                              (concat rts-args
                                      ['P
                                       (list 'fn ['th :- Th, 's :- St, 'has :- (list (sym G ".assumptions") 'th),
                                                  'h :- (list (sym G ".Initial") 'th 's)]
                                             '(h0 th s has h))
                                       (list 'fn ['th :- Th, 's :- St, 'lbl :- 'Unit, 's' :- St,
                                                  'has :- (list (sym G ".assumptions") 'th), 'hP :- '(P th s),
                                                  'h :- (list (sym G ".Step") 'th 's 's')]
                                             '(hs th s s' has hP h))
                                       'th 'st 'hr]))))))

(defn- holds-theorem-form
  "holds% I of system G with transitions ts, by Quint's holds_by_invariants: Invariant.mono of
  invariant_of_inductive over I ∧ A, each case of Step closed by its transition's obligation,
  the n conjuncts of G.assumptions."
  [G ts n]
  (let [Th (sym G ".Theory") St (sym G ".State")
        I (sym G ".Theory.I") A (sym G ".Theory.A")
        rts-args [Th St 'Unit (sym G ".rts")]
        at-s (fn [f s] (list f 'th (list (sym St ".pos") s) (list (sym St ".v") s) (list (sym St ".st") s)))
        p-ia (list 'fn ['th :- Th, 's :- St] (list 'And (at-s I 's) (at-s A 's)))
        p-i (list 'fn ['th :- Th, 's :- St] (at-s I 's))]
    (list* 'a/theorem (sym G ".holds") [] (holds-form G)
           (list 'apply (list* 'Writ.RTS.Invariant.mono (concat rts-args [p-ia p-i])))
           (list 'apply (list* 'Writ.RTS.invariant_of_inductive (concat rts-args [p-ia])))
           (list 'intro 'th 's 'has0 'h0)
           ;; the system's projections, read as G's own: Quint's dsimp of the assembled RTS
           (list 'have 'has (list (sym G ".assumptions") 'th) := 'has0)
           (list 'have 'h (list (sym G ".Initial") 'th 's) := 'h0)
           (list 'cases 'h :with ['(init v st h) (list 'exact (list (proj 'has 0 n) 'v 'st 'h))])
           (list 'intro 'th 's 'lbl 's' 'has0 'hp 'h0)
           (list 'have 'has (list (sym G ".assumptions") 'th) := 'has0)
           (list 'have 'h (list (sym G ".Step") 'th 's 's') := 'h0)
           (list* 'cases 'h :with
                  (for [i (range (count ts))]
                    [(list (sym "t" i) 'v 'st 'v' 'st' 'h)
                     (list 'exact (list (proj 'has (inc i) n) 'v 'st 'v' 'st' 'hp 'h))]))
           (list 'intro 'th 's 'h)
           '[(exact (And.left h))])))

(defn- obligation-forms
  "The obligations of system G: the first step's inputs meet I ∧ A, and each transition of
  ts keeps it."
  [G ps ts P]
  (let [I (sym G ".Theory.I") A (sym G ".Theory.A")
        ia (fn [p v st] (list 'And (list I 'th (P p) v st) (list A 'th (P p) v st)))]
    (vec (cons (list 'forall '[v :- CljM.V, st :- CljM.V]
                     (list '=> (list (sym G ".Theory.init") 'th 'v 'st) (ia (first ps) 'v 'st)))
               (for [[i {:keys [from to]}] (map-indexed vector ts)]
                 (list 'forall '[v :- CljM.V, st :- CljM.V, v' :- CljM.V, st' :- CljM.V]
                       (list '=> (ia from 'v 'st) (list (sym G ".Theory." (sym "t" i)) 'th 'v 'st 'v' 'st')
                             (ia to 'v' 'st'))))))))

(defn system-forms
  "The declaration forms of the system G (system-name) of positions ps (the first the first
  step), the transitions ts ([{:from p :to q}], in order) and the obligations that make I a
  reachable-state invariant over I ∧ A.  Quint's #gen_steps reads Step's constructors off
  Veil's transitions; here they are the graph's edges."
  [G ps ts]
  (let [pn (position-names ps)
        P #(sym G ".Pos." (pn %))
        Th (sym G ".Theory") St (sym G ".State")
        obs (obligation-forms G ps ts P)]
    [(list* 'a/inductive (sym G ".Pos") [] (map #(list (pn %)) ps))
     (list 'a/structure St [] (list 'pos (sym G ".Pos")) '(v CljM.V) '(st CljM.V))
     (list* 'a/structure Th []
            '(init (=> CljM.V CljM.V Prop))
            (list 'I (list '=> (sym G ".Pos") 'CljM.V 'CljM.V 'Prop))
            (list 'A (list '=> (sym G ".Pos") 'CljM.V 'CljM.V 'Prop))
            (for [i (range (count ts))] (list (sym "t" i) '(=> CljM.V CljM.V CljM.V CljM.V Prop))))
     ;; Quint's `Initial`: the first step, entered on a value the theory allows
     (list 'a/inductive (sym G ".Initial") ['th Th] :in 'Prop :indices ['s St]
           (list 'init '[v CljM.V] '[st CljM.V] [(symbol "h") (list (sym G ".Theory.init") 'th 'v 'st)]
                 :where [(list (sym St ".mk") (P (first ps)) 'v 'st)]))
     ;; Quint's `Step`: one constructor per transition of the graph
     (list* 'a/inductive (sym G ".Step") ['th Th] :in 'Prop :indices ['s St 's' St]
            (for [[i {:keys [from to]}] (map-indexed vector ts)]
              (list (sym "t" i) '[v CljM.V] '[st CljM.V] '[v' CljM.V] '[st' CljM.V]
                    ['h (list (sym G ".Theory." (sym "t" i)) 'th 'v 'st 'v' 'st')]
                    :where [(list (sym St ".mk") (P from) 'v 'st) (list (sym St ".mk") (P to) 'v' 'st')])))
     (list 'a/defn (sym G ".assumptions") ['th :- Th] 'Prop (conj-of obs))
     (list 'a/defn (sym G ".rts") [] (list 'Writ.RTS Th St 'Unit)
           (list 'Writ.RTS.mk (sym G ".assumptions") (sym G ".Initial")
                 (list 'fn ['th :- Th, 's :- St, 'l :- 'Unit, 's' :- St] (list (sym G ".Step") 'th 's 's'))))
     (reachable-induction-form G)
     (holds-theorem-form G ts (count obs))]))

(def allowed-axioms
  "The axioms a kernel-checked invariant may rest on: Lean's standard three."
  #{"propext" "Quot.sound" "Classical.choice"})

(defn statement
  "The kernel type of declaration n."
  [n]
  (:type (env/lookup (a/env) (name/from-string (str n)))))

(defn- elaborated-holds
  "The kernel term of holds% I of G, elaborated as a theorem goal is."
  [G]
  (let [probe (str G ".holds_statement")]
    (when-not (declared? probe)
      (eval-forms! [(list 'a/defn (symbol probe) [] 'Prop (holds-form G))]))
    (:value (env/lookup (a/env) (name/from-string probe)))))

(defn check-holds!
  "Hold theorem thm to `holds% I` of system G, as Quint holds a proof to `holds% p`: its
  statement must be that one exactly, and it may rest on no axiom beyond the standard three.
  {:theorem thm :axioms [..]}, or throws ex-info {::refused why}."
  [G thm]
  (when-not (declared? thm)
    (throw (ex-info (str "no theorem " thm) {::refused :missing})))
  (when-not (= (str (statement thm)) (str (elaborated-holds G)))
    (throw (ex-info (str thm " does not state holds% of " G "'s invariant") {::refused :statement})))
  (let [axioms (vec (sort (distinct (a/collect-axioms (str thm)))))
        bad (remove allowed-axioms axioms)]
    (when (seq bad)
      (throw (ex-info (str thm " rests on " (str/join ", " bad)) {::refused :axioms :axioms (vec bad)})))
    {:theorem (str thm) :axioms axioms}))

(defn spec-system!
  "Build and check the system of graph gname (system-name) of positions ps, the first the
  first step, and transitions ts ([{:from p :to q}]), and its theorem holds% I.  Needs the
  model and the library installed.  {:system G :theorem .. :axioms ..}; throws when the
  kernel refuses a declaration or the theorem is not holds% I."
  [gname ps ts]
  (config/off-the-clock install-library!)
  (let [G (system-name gname [ps ts])]
    (when-not (declared? (str G ".holds"))
      (eval-forms! (system-forms G ps ts)))
    (assoc (check-holds! G (str G ".holds")) :system G)))

;; ── A model check's certificate: the block laws discharge the system's obligations ───────

;; The model checker (writ.spec.model-check) discharges each obligation of G by laws over the
;; reachable set R: a transition's by one law per block of R at its start, each a call of the
;; transition's obligation fn, `(o n i)`, n the blocks of R and i the block.  `certificate!`
;; takes those laws' theorems to one theorem, G.mc:
;;
;;   ∀ th, (D₀ → C₀ th) → … → (Dₖ → Cₖ th) → G.assumptions th
;;
;; Cⱼ the j-th obligation of G (the first step's inputs, then each transition), and Dⱼ what
;; its laws say: each law's conformance statement, and for a transition's blocks
;; `∀ i < n, P i`, P i the conformance of the obligation fn at n and i.  The hypotheses
;; Dⱼ → Cⱼ th are what writ states of the code (the law is the obligation of the code's
;; transition, as writ.spec.behaviour-induction/obligation-prop writes it); the kernel checks
;; the rest: that every block 0 .. n-1 has its law (each of which says R has n blocks), and
;; that each obligation is discharged by the laws of its own transition.  A dropped block
;; law, or a law given for another obligation, leaves a hypothesis unmet.

(defn certificate-name [G] (str G ".mc"))

(defn- blocks-proof
  "The proof of ∀ i < n, P i from the theorems thms, P of 0 .. n-1 in order."
  [P thms]
  (reduce (fn [acc [i thm]] (list 'Writ.MC.forall_lt_succ P i acc (symbol thm)))
          (list 'Writ.MC.forall_lt_zero P)
          (map-indexed vector thms)))

(defn- part-statement [{:keys [statement pred n]}]
  (or statement (list 'forall '[i :- Nat] (list '=> (list '< 'i n) (list pred 'i)))))

(defn- part-proof [{:keys [theorem pred theorems]}]
  (if theorem (symbol theorem) (blocks-proof pred theorems)))

(defn- and-intro [ps] (reduce (fn [acc p] (list 'And.intro p acc)) (last ps) (reverse (butlast ps))))

(defn obligations-certificate-form
  "The theorem G.mc of a system G whose assumptions are the conjunction of obligation forms
  obs, each over `th`: from hyps, per obligation the parts that discharge it:
  {:statement s :theorem name}, a law's theorem and its statement, or {:pred P :n n
  :theorems [name ..]}, a transition's blocks, P a (fn [i :- Nat] ..) and the theorems of P
  0 .. n-1.  An obligation with no parts is a hypothesis of its own."
  [G obs hyps]
  (when-not (= (count obs) (count hyps))
    (throw (ex-info (str "the certificate of " G " discharges " (count hyps) " of its " (count obs) " obligations")
                    {::refused :obligations})))
  (let [hs (map-indexed (fn [j [ob parts]]
                          [(sym "h" j) (if (seq parts) (list '=> (conj-of (map part-statement parts)) ob) ob)])
                        (map vector obs hyps))
        proofs (map-indexed (fn [j parts]
                              (if (seq parts) (list (sym "h" j) (and-intro (map part-proof parts))) (sym "h" j)))
                            hyps)]
    (list 'a/theorem (symbol (certificate-name G)) (vec (concat ['th :- (sym G ".Theory")] (mapcat (fn [[h t]] [h :- t]) hs)))
          (list (sym G ".assumptions") 'th)
          (list 'exact (and-intro proofs)))))

(defn certificate-form
  "The theorem G.mc (see above) of system G (system-forms of positions ps and transitions ts)
  from hyps, per obligation of G (the first step's, then each of ts) the parts that discharge
  it (obligations-certificate-form)."
  [G ps ts hyps]
  (obligations-certificate-form G (obligation-forms G ps ts #(sym G ".Pos." (get (position-names ps) %))) hyps))

(defn certificate-theorem!
  "Declare and check theorem form, the certificate G.mc of system G, in the current session:
  {:certificate G.mc :axioms [..]}; throws when the kernel refuses it, it is declared
  already, or it rests on an axiom beyond the standard three."
  [G form]
  (let [mc (certificate-name G)]
    (when (declared? mc)
      (throw (ex-info (str mc " is declared already") {::refused :declared})))
    (eval-forms! [form])
    (let [axioms (vec (sort (distinct (a/collect-axioms mc))))
          bad (remove allowed-axioms axioms)]
      (when (seq bad)
        (throw (ex-info (str mc " rests on " (str/join ", " bad)) {::refused :axioms :axioms (vec bad)})))
      {:certificate mc :axioms axioms})))

(defn certificate!
  "Build and check system G (positions ps, transitions ts), its holds% I, and its certificate
  G.mc from hyps (certificate-form), in the current session, where the hyps' theorems are.
  {:system G :theorem G.holds :certificate G.mc :axioms [..]}; throws when the kernel
  refuses a declaration, or a theorem does not state what it must."
  [G ps ts hyps]
  (config/off-the-clock install-library!)
  (when-not (declared? (str G ".holds"))
    (eval-forms! (system-forms G ps ts)))
  (let [holds (check-holds! G (str G ".holds"))
        {:keys [certificate axioms]} (certificate-theorem! G (certificate-form G ps ts hyps))]
    {:system G :theorem (:theorem holds) :certificate certificate
     :axioms (vec (sort (distinct (concat (:axioms holds) axioms))))}))
