(ns writ.lean.action
  "Action properties in writ's Lean library: TLA+'s □[A]_v over a behaviour spec's
  transition system, the kernel's check that one obligation per transition makes it
  hold of every behaviour.

  Translated from Quint (Apache 2.0, Copyright 2022 Informal Systems, see NOTICE):
  lean/Quint/Temporal.lean reads `A.orKeep(v)`, [A]_v, as `A ∨ v' = v` (the dual of
  ⟨A⟩_v, `A ∧ v' ≠ v`, which it gives fairness), and a behaviour as a sequence of
  states each the one before's successor by Next or the same state again;
  lean/Quint/Liveness.lean's wf1_inv takes its step hypotheses as
  `⌜inv⌝ ∧ ⟨next⟩ ∧ ◯⌜inv⌝ ⇒ ..` under `□⟨next⟩ ∧ □⌜inv⌝`, Lentil's proof mode.  The
  rule here is that hypothesis's □ introduction (Lentil's `always_monotone` with the
  step's invariant):

    Writ.Action.always_action_inv   □⟨[A]_v⟩ from: every step of Next between states of
                                    inv meets [A]_v, □⟨next⟩ and □⌜inv⌝

  over writ.lean.temporal's operators (Writ.TL.always, Writ.TL.act).  inv is the region,
  as for a ranking (writ.lean.temporal): T, the type of the values at a position, which
  every transition keeps (Writ.Liveness.always_inv gives □T from the first state), and
  J, invariants the spec proves elsewhere, assumed of every state.

  A spec's system (`system-forms`) is writ.lean.temporal's, positions, `G.State` (the
  position, the value passed and the vars' map, as writ.lean.reachable's state is), a
  theory whose transitions `t_i`, T, J, the action A and the view w are left abstract,
  `G.Step` and `G.Next` (a step or a stutter), and `G.Ok`, [A]_v: A of the two states
  or w the same of both; with no view, the whole state the same.  The theorem
  `G.always` splits the steps by `cases` on Step, one case per transition, each closed
  by its obligation (`O_i`), as Quint's or_and_implies splits ⟨a⟩ ∨ ⟨b⟩; a stutter
  meets [A]_v by rfl.  The obligations are hypotheses of the theory, each discharged as
  an ordinary writ law over the code (writ.spec.action-proof)."
  (:require [clojure.string :as str]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.reachable :as rch]
            [writ.lean.temporal :as tl]))

;; ── The rule ──────────────────────────────────────────────────────────────────────────────

(def rule-forms
  "□⟨[A]_v⟩ by induction over a behaviour's steps."
  [(list 'a/theorem 'Writ.Action.always_action_inv
         '[σ :- Type, A :- (=> σ σ Prop), inv :- (=> σ Prop), next :- (=> σ σ Prop),
           h :- (forall [s :- σ, s' :- σ] (=> (inv s) (next s s') (inv s') (A s s'))),
           e :- (=> Nat σ), i :- Nat,
           hn :- (forall [n :- Nat] (next (e n) (e (+ n 1)))),
           hi :- (forall [n :- Nat] (inv (e n)))]
         '(Writ.TL.always σ (Writ.TL.act σ A) e i)
         '(unfold Writ.TL.always Writ.TL.act)
         '(intro k)
         '(exact (h (e (+ i k)) (e (+ (+ i k) 1)) (hi (+ i k)) (hn (+ i k)) (hi (+ (+ i k) 1)))))])

(defn- declared? [n] (some? (env/lookup (a/env) (name/from-string (str n)))))

(defn install-library!
  "Admit writ.lean.temporal's library and the rule on the current env.  Idempotent."
  []
  (tl/install-library!)
  (locking #'install-library!
    (when-not (declared? "Writ.Action.always_action_inv")
      (rch/eval-forms! rule-forms)))
  :installed)

;; ── A spec's system ───────────────────────────────────────────────────────────────────────

(defn- sym [& parts] (symbol (apply str parts)))

(defn system-name
  "A Lean name for the action system of property `pname` whose shape is `shape`."
  [pname shape]
  (str "WritAct." (str/replace (str pname) #"[^A-Za-z0-9_]" "_") "_" (Integer/toHexString (bit-and (hash shape) 0x7fffffff))))

(defn- conj-of [props]
  (case (count props)
    0 'True
    1 (first props)
    (reduce (fn [acc p] (list 'And p acc)) (last props) (reverse (butlast props)))))

(defn- proj [h i n]
  (let [inner (nth (iterate #(list 'And.right %) h) i)]
    (if (< i (dec n)) (list 'And.left inner) inner)))

(defn- ctx
  "The names system G's forms read."
  [G ps]
  (let [pn (into {} (map-indexed (fn [i p] [p (sym "p" i)]) ps))
        St (sym G ".State")]
    {:Th (sym G ".Theory") :St St
     :P #(sym G ".Pos." (pn %))
     :mk (fn [p v st] (list (sym St ".mk") (sym G ".Pos." (pn p)) v st))
     :T (fn [p v st] (list (sym G ".Theory.T") 'th p v st))
     :J (fn [p v st] (list (sym G ".Theory.J") 'th p v st))
     :on-s (fn [f] (list 'fn ['s :- St] (f (list (sym St ".pos") 's) (list (sym St ".v") 's) (list (sym St ".st") 's))))
     :Ok (list (sym G ".Ok") 'th)}))

(defn obligation-forms
  "The obligations of system G, in order, each [id form]: per transition i, `K_i` (the
  step keeps T) and `O_i` (from a state in the region, to one in it, the step meets
  [A]_v).  v is the value, st the vars' map, primed after the step."
  [G ps ts]
  (let [{:keys [P mk T J Ok]} (ctx G ps)
        t-of (fn [i] (list (sym G ".Theory." (sym "t" i)) 'th 'v 'st 'v' 'st'))
        vs '[v :- CljM.V, st :- CljM.V, v' :- CljM.V, st' :- CljM.V]]
    (vec (concat
           (for [[i {:keys [from to]}] (map-indexed vector ts)]
             [[:keep i] (list 'forall vs
                              (list '=> (T (P from) 'v 'st) (J (P from) 'v 'st) (t-of i) (T (P to) 'v' 'st')))])
           (for [[i {:keys [from to]}] (map-indexed vector ts)]
             [[:act i] (list 'forall vs
                             (list '=> (T (P from) 'v 'st) (J (P from) 'v 'st) (t-of i) (T (P to) 'v' 'st') (J (P to) 'v' 'st')
                                   (concat Ok [(mk from 'v 'st) (mk to 'v' 'st')])))])))))

(defn always-form
  "The statement of G.always: under every theory that meets G's obligations, every
  behaviour of G's Next that starts in T and keeps J throughout meets □[A]_v from its
  first state."
  [G ps]
  (let [{:keys [Th St T J on-s Ok]} (ctx G ps)]
    (list 'forall ['th :- Th]
          (list '=> (list (sym G ".assumptions") 'th)
                (list 'forall ['e :- (list '=> 'Nat St)]
                      (list '=> (list 'forall '[n :- Nat] (list (sym G ".Next") 'th '(e n) '(e (+ n 1))))
                            (list (on-s T) '(e 0))
                            (list 'forall '[n :- Nat] (list (on-s J) '(e n)))
                            (list 'Writ.TL.always St (list 'Writ.TL.act St Ok) 'e 0)))))))

(defn- keep-theorem-form
  "G.keep: a step or a stutter from a state in T and J reaches one in T."
  [G ps ts ob]
  (let [{:keys [Th St T J on-s]} (ctx G ps)]
    (list 'a/theorem (sym G ".keep") ['th :- Th 'has :- (list (sym G ".assumptions") 'th)]
          (list 'forall ['s :- St 's' :- St]
                (list '=> (list (on-s T) 's) (list (on-s J) 's) (list (sym G ".Next") 'th 's 's') (list (on-s T) 's')))
          '(intro s s' hT hJ hns)
          (list 'cases 'hns :with
                ['(inl hst)
                 (list* 'cases 'hst :with
                        (for [i (range (count ts))]
                          [(list (sym "t" i) 'v 'st 'v' 'st' 'h) (list 'exact (list (ob [:keep i]) 'v 'st 'v' 'st' 'hT 'hJ 'h))]))]
                ['(inr heq) '(subst heq) '(exact hT)]))))

(defn- always-theorem-form
  "G.always: □T by always_inv from G.keep, then always_action_inv over T ∧ J, its step
  hypothesis split by cases on Next and Step, each transition closed by its obligation,
  a stutter by rfl."
  [G ps ts ob whole?]
  (let [{:keys [St T J on-s Ok]} (ctx G ps)
        Ts (on-s T) Js (on-s J)
        Is (list 'fn ['s :- St] (list 'And (list Ts 's) (list Js 's)))]
    (list 'a/theorem (sym G ".always") [] (always-form G ps)
          '(intro th has e hn hT0 hJ)
          (list 'have 'hT (list 'forall '[n :- Nat] (list Ts '(e n)))
                := (list 'Writ.Liveness.always_inv St Ts Js (list (sym G ".Next") 'th) 'e 'hT0
                         (list (sym G ".keep") 'th 'has) 'hn 'hJ))
          (list 'have 'hi (list 'forall '[n :- Nat] (list Is '(e n))))
          '(intro n) '(exact (And.intro (hT n) (hJ n)))
          (list 'apply (list 'Writ.Action.always_action_inv St Ok Is (list (sym G ".Next") 'th)))
          '(intro s s' hiv hns hiv2)
          (list 'cases 'hns :with
                ['(inl hst)
                 (list* 'cases 'hst :with
                        (for [i (range (count ts))]
                          [(list (sym "t" i) 'v 'st 'v' 'st' 'h)
                           (list 'exact (list (ob [:act i]) 'v 'st 'v' 'st' '(And.left hiv) '(And.right hiv) 'h
                                              '(And.left hiv2) '(And.right hiv2)))]))]
                (if whole?
                  ['(inr heq) (list 'unfold (sym G ".Ok")) '(exact heq)]
                  ['(inr heq) '(subst heq) (list 'unfold (sym G ".Ok")) '(exact (Or.inr rfl))]))
          '(exact hn)
          '(exact hi))))

(defn system-forms
  "The declaration forms of action system G: positions ps, transitions ts ([{:from
  :to}], in order), whole? when the view is the whole state, the position, the value
  and the vars (else a view w of each state the theory leaves abstract).  A spec
  without vars has its st unused: no t_i reads or changes it."
  [G ps ts whole?]
  (let [{:keys [Th St mk]} (ctx G ps)
        pn (into {} (map-indexed (fn [i p] [p (sym "p" i)]) ps))
        obs (obligation-forms G ps ts)
        idx (into {} (map-indexed (fn [i [id]] [id i]) obs))
        ob #(proj 'has (idx %) (count obs))
        on2 (fn [f] (f (list (sym St ".pos") 's) (list (sym St ".v") 's) (list (sym St ".st") 's)
                       (list (sym St ".pos") 's') (list (sym St ".v") 's') (list (sym St ".st") 's')))]
    [(list* 'a/inductive (sym G ".Pos") [] (map #(list (pn %)) ps))
     (list 'a/structure St [] (list 'pos (sym G ".Pos")) '(v CljM.V) '(st CljM.V))
     (list* 'a/structure Th []
            (list 'T (list '=> (sym G ".Pos") 'CljM.V 'CljM.V 'Prop))
            (list 'J (list '=> (sym G ".Pos") 'CljM.V 'CljM.V 'Prop))
            (list 'A (list '=> (sym G ".Pos") 'CljM.V 'CljM.V (sym G ".Pos") 'CljM.V 'CljM.V 'Prop))
            (list 'w (list '=> (sym G ".Pos") 'CljM.V 'CljM.V 'CljM.V))
            (for [i (range (count ts))] (list (sym "t" i) '(=> CljM.V CljM.V CljM.V CljM.V Prop))))
     (list* 'a/inductive (sym G ".Step") ['th Th] :in 'Prop :indices ['s St 's' St]
            (for [[i {:keys [from to]}] (map-indexed vector ts)]
              (list (sym "t" i) '[v CljM.V] '[st CljM.V] '[v' CljM.V] '[st' CljM.V]
                    ['h (list (sym G ".Theory." (sym "t" i)) 'th 'v 'st 'v' 'st')]
                    :where [(mk from 'v 'st) (mk to 'v' 'st')])))
     (list 'a/defn (sym G ".Next") ['th :- Th 's :- St 's' :- St] 'Prop
           (list 'Or (list (sym G ".Step") 'th 's 's') '(Eq s' s)))
     (list 'a/defn (sym G ".Ok") ['th :- Th 's :- St 's' :- St] 'Prop
           (if whole?
             '(Eq s' s)
             (list 'Or (on2 (fn [p v st p' v' st'] (list (sym G ".Theory.A") 'th p v st p' v' st')))
                   (on2 (fn [p v st p' v' st'] (list 'Eq (list (sym G ".Theory.w") 'th p' v' st') (list (sym G ".Theory.w") 'th p v st)))))))
     (list 'a/defn (sym G ".assumptions") ['th :- Th] 'Prop (conj-of (map second obs)))
     (keep-theorem-form G ps ts ob)
     (always-theorem-form G ps ts ob whole?)]))

(def allowed-axioms rch/allowed-axioms)

(defn check-always!
  "Hold theorem thm to the statement always-form of system G on the standard axioms
  only: {:theorem :axioms}, or throws ex-info {::refused why}."
  [G ps thm]
  (when-not (declared? thm)
    (throw (ex-info (str "no theorem " thm) {::refused :missing})))
  (let [probe (str G ".always_statement")]
    (when-not (declared? probe)
      (rch/eval-forms! [(list 'a/defn (symbol probe) [] 'Prop (always-form G ps))]))
    (when-not (= (str (rch/statement thm)) (str (:value (env/lookup (a/env) (name/from-string probe)))))
      (throw (ex-info (str thm " does not state □[A]_v of " G) {::refused :statement}))))
  (let [axioms (vec (sort (distinct (a/collect-axioms (str thm)))))
        bad (remove allowed-axioms axioms)]
    (when (seq bad)
      (throw (ex-info (str thm " rests on " (str/join ", " bad)) {::refused :axioms :axioms (vec bad)})))
    {:theorem (str thm) :axioms axioms}))

(defn spec-system!
  "Build and check the action system of property pname (system-forms) and its theorem.
  Needs the model installed (writ.lean.clj-model.laws/ensure-session!).  {:system G
  :theorem :axioms}; throws when the kernel refuses."
  [pname ps ts whole?]
  (config/off-the-clock #(do (rch/install-library!) (install-library!)))
  (let [G (system-name pname [ps ts whole? :action-st])]
    (tl/build-system! G (str G ".always") (system-forms G ps ts whole?))
    (assoc (check-always! G ps (str G ".always")) :system G)))

;; ── A model check's certificate: the block laws discharge the obligations ──────────────────

(defn certificate!
  "Build and check the action system G of property pname (system-forms; G its system-name),
  its theorem G.always, and its certificate G.mc (writ.lean.reachable/certificate-form's,
  over G's obligations, K_i then O_i) from hyps, per obligation the parts that discharge it:
  a model check's laws over the reachable set R for T, each law of transition i both of K_i
  and of O_i.  In the current session, where the hyps' theorems are.  {:system G :theorem
  G.always :certificate G.mc :axioms [..]}; throws when the kernel refuses a declaration, or
  a theorem does not state what it must."
  [G ps ts whole? hyps]
  (config/off-the-clock #(do (rch/install-library!) (install-library!)))
  (tl/build-system! G (str G ".always") (system-forms G ps ts whole?))
  (let [always (check-always! G ps (str G ".always"))
        {:keys [certificate axioms]} (rch/certificate-theorem!
                                      G (rch/obligations-certificate-form G (mapv second (obligation-forms G ps ts)) hyps))]
    {:system G :theorem (:theorem always) :certificate certificate
     :axioms (vec (sort (distinct (concat (:axioms always) axioms))))}))
