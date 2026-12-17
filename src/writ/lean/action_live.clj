(ns writ.lean.action-live
  "Liveness about steps in writ's Lean library: TLA+'s □◇⟨A⟩_v (quint's
  always(eventually(A.mustChange(v)))) proved by a rank, and a ranked leads-to under the
  premise ◇□[A]_v, ◇□[A]_v → ◇p and ◇□[A]_v → □◇p, each over a behaviour spec's fair
  transition system as writ.lean.temporal builds one.

  Translated from Quint (Apache 2.0, Copyright 2022 Informal Systems, see NOTICE),
  lean/Quint/Liveness.lean, and TLA+'s WF1 and lattice rules it follows:

    Writ.Action.recurrent_by_rank   □◇⟨G⟩ from a rank m that no step other than a G step
                                    raises and every fair D step that is no G step lowers,
                                    D's action enabled everywhere: wf1_inv's argument (by
                                    contradiction, with no G step from k on the rank never
                                    rises, and fairness gives D steps) with leads_to_by_rank's
                                    induction on the rank, its goal a step rather than a state
    Writ.Action.premise_suffix      ◇□⟨Ok⟩ with □⟨next⟩ and WF's premise ◇□E → □◇D: a
                                    position k0 from which every step is next ∧ Ok and the
                                    suffix is fair to D ∧ Ok
    Writ.Action.eventually_of_suffix, always_eventually_of_suffix
                                    ◇q, □◇q of the suffix from k0 give them of the behaviour

  A premise ◇□[A]_v is used as TLA+ uses an assumption in a leads-to proof: the suffix
  from k0 is a behaviour of Next ∧ [A]_v, so Quint's rank_wf_inv (writ.lean.temporal),
  applied to it with next := Next ∧ Ok, needs its obligations only of steps that meet
  [A]_v.  The region (T, J) is writ.lean.temporal's: T carried by always_inv from the
  first state, J assumed of every state.

  The systems (`recurrent-forms`, `premise-forms`) are writ.lean.temporal's, positions,
  `G.State`, a theory leaving the transitions `t_i`, T, J, the rank m, the action A and
  the view w abstract, `G.Step`, `G.Fair`, `G.Next`, `G.D`, `G.En`, with `G.Goal`
  (⟨A⟩_v: A and the view changed, or with no view the state changed) or `G.Ok` ([A]_v: A
  or the view the same, as writ.lean.action has it).  Each theorem splits its steps by
  `cases` on Step and Fair, one case per transition closed by its obligation, and is held
  to its statement exactly and to the three standard axioms."
  (:require [clojure.string :as str]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.reachable :as rch]
            [writ.lean.temporal :as tl]))

;; ── The rules ─────────────────────────────────────────────────────────────────────────────

(def ^:private wf-premise
  '(Writ.TL.timp σ (Writ.TL.eventually σ (Writ.TL.always σ (Writ.TL.sp σ E)))
                 (Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.act σ D))) e i))

(def recurrent-rule-forms
  "□◇⟨G⟩ by a rank."
  [(list 'a/theorem 'Writ.Action.recurrent_by_rank
         (into '[σ :- Type, m :- (=> σ Nat), E :- (=> σ Prop), D :- (=> σ σ Prop), G :- (=> σ σ Prop),
                 next :- (=> σ σ Prop), inv :- (=> σ Prop),
                 hstep :- (forall [s :- σ, s' :- σ] (=> (inv s) (next s s') (inv s') (Or (G s s') (<= (m s') (m s))))),
                 hfair :- (forall [s :- σ, s' :- σ] (=> (inv s) (D s s') (inv s') (Or (G s s') (< (m s') (m s))))),
                 hen :- (forall [s :- σ] (=> (inv s) (E s))),
                 e :- (=> Nat σ), i :- Nat,
                 hn :- (forall [n :- Nat] (next (e n) (e (+ n 1)))),
                 hi :- (forall [n :- Nat] (inv (e n)))]
               ['hw :- wf-premise])
         '(Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.act σ G)) e i)
         '(unfold Writ.TL.always Writ.TL.eventually Writ.TL.act)
         '(unfold Writ.TL.timp Writ.TL.eventually Writ.TL.always Writ.TL.sp Writ.TL.act at hw)
         '(intro k)
         '(apply Classical.byContradiction)
         '(intro hno)
         ;; no G step from k on
         '(have hng (forall [l :- Nat] (Not (G (e (+ (+ i k) l)) (e (+ (+ (+ i k) l) 1))))))
         '(intro l hl) '(apply hno) '(refine' (Exists.intro l _)) '(exact hl)
         ;; so E holds from k on
         '(have hE (Exists (fn [k2 :- Nat] (forall [l :- Nat] (E (e (+ (+ i k2) l)))))))
         '(refine' (Exists.intro k _)) '(intro l) '(exact (hen _ (hi _)))
         ;; and the rank never rises from k on
         '(have mono (forall [j :- Nat, l :- Nat] (<= (m (e (+ (+ (+ i k) j) l))) (m (e (+ (+ i k) j))))))
         '(intro j l) '(induction l) '(exact (Nat.le_refl _)) '(rename_i l ih)
         '(have hor (Or (G (e (+ (+ (+ i k) j) l)) (e (+ (+ (+ (+ i k) j) l) 1)))
                        (<= (m (e (+ (+ (+ (+ i k) j) l) 1))) (m (e (+ (+ (+ i k) j) l)))))
                := (hstep (e (+ (+ (+ i k) j) l)) (e (+ (+ (+ (+ i k) j) l) 1)) (hi _) (hn _) (hi _)))
         '(cases hor)
         '(rename_i hg)
         '(have heq (= (+ (+ (+ i k) j) l) (+ (+ i k) (+ j l)))) '(omega)
         '(rw [heq] at hg) '(exact (False.elim (hng (+ j l) hg)))
         '(rename_i hle) '(exact (Nat.le_trans hle ih))
         ;; fairness gives a D step after any position, which lowers the rank: below every n
         '(have aux (forall [n :- Nat, j :- Nat] (=> (< (m (e (+ (+ i k) j))) n) False)))
         '(intro n) '(induction n) '(intro j h) '(omega) '(rename_i n ih) '(intro j h)
         '(obtain [l hl] := (hw hE (+ k j)))
         '(have heq (= (+ (+ i (+ k j)) l) (+ (+ (+ i k) j) l))) '(omega)
         '(rw [heq] at hl)
         '(have hor (Or (G (e (+ (+ (+ i k) j) l)) (e (+ (+ (+ (+ i k) j) l) 1)))
                        (< (m (e (+ (+ (+ (+ i k) j) l) 1))) (m (e (+ (+ (+ i k) j) l)))))
                := (hfair (e (+ (+ (+ i k) j) l)) (e (+ (+ (+ (+ i k) j) l) 1)) (hi _) hl (hi _)))
         '(cases hor)
         '(rename_i hg)
         '(have heq2 (= (+ (+ (+ i k) j) l) (+ (+ i k) (+ j l)))) '(omega)
         '(rw [heq2] at hg) '(exact (False.elim (hng (+ j l) hg)))
         '(rename_i hlt)
         '(have hm (<= (m (e (+ (+ (+ i k) j) l))) (m (e (+ (+ i k) j)))) := (mono j l))
         '(apply (ih (+ (+ j l) 1)))
         '(have heq3 (= (+ (+ i k) (+ (+ j l) 1)) (+ (+ (+ (+ i k) j) l) 1))) '(omega)
         '(rw [heq3])
         '(omega)
         '(apply (aux (+ (m (e (+ i k))) 1) 0))
         '(exact (Nat.lt_succ_self _)))])

(def premise-rule-forms
  "The suffix ◇□[A]_v starts, and the conclusions of it carried back to the behaviour."
  [(list 'a/theorem 'Writ.Action.premise_suffix
         '[σ :- Type, next :- (=> σ σ Prop), Ok :- (=> σ σ Prop), E :- (=> σ Prop), D :- (=> σ σ Prop),
           e :- (=> Nat σ),
           hn :- (forall [n :- Nat] (next (e n) (e (+ n 1)))),
           hok :- (Writ.TL.eventually σ (Writ.TL.always σ (Writ.TL.act σ Ok)) e 0),
           hw :- (Writ.TL.timp σ (Writ.TL.eventually σ (Writ.TL.always σ (Writ.TL.sp σ E)))
                               (Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.act σ D))) e 0)]
         '(Exists (fn [k0 :- Nat]
                    (And (forall [n :- Nat] (And (next (e (+ k0 n)) (e (+ k0 (+ n 1))))
                                                 (Ok (e (+ k0 n)) (e (+ k0 (+ n 1))))))
                         (Writ.TL.timp σ (Writ.TL.eventually σ (Writ.TL.always σ (Writ.TL.sp σ E)))
                                       (Writ.TL.always σ (Writ.TL.eventually σ
                                                                            (Writ.TL.act σ (fn [s :- σ, s' :- σ] (And (D s s') (Ok s s'))))))
                                       (fn [n :- Nat] (e (+ k0 n))) 0))))
         '(unfold Writ.TL.eventually Writ.TL.always Writ.TL.act at hok)
         '(unfold Writ.TL.timp Writ.TL.eventually Writ.TL.always Writ.TL.sp Writ.TL.act at hw)
         '(obtain [k0 hk0] := hok)
         '(refine' (Exists.intro k0 _))
         '(constructor)
         ;; every step from k0 is next ∧ Ok
         '(intro n)
         '(have h1 (Ok (e (+ (+ 0 k0) n)) (e (+ (+ (+ 0 k0) n) 1))) := (hk0 n))
         '(have heq (= (+ (+ 0 k0) n) (+ k0 n))) '(omega)
         '(rw [heq] at h1)
         '(exact (And.intro (hn (+ k0 n)) h1))
         ;; the suffix is fair to D, whose steps there are Ok
         '(unfold Writ.TL.timp Writ.TL.eventually Writ.TL.always Writ.TL.sp Writ.TL.act)
         '(intro hea j)
         '(obtain [k2 hk2] := hea)
         '(have hE (Exists (fn [k3 :- Nat] (forall [l :- Nat] (E (e (+ (+ 0 k3) l)))))))
         '(refine' (Exists.intro (+ k0 k2) _)) '(intro l)
         '(have heq (= (+ (+ 0 (+ k0 k2)) l) (+ k0 (+ (+ 0 k2) l)))) '(omega)
         '(rw [heq]) '(exact (hk2 l))
         '(obtain [l hl] := (hw hE (+ k0 j)))
         '(refine' (Exists.intro l _))
         '(have heq (= (+ (+ 0 (+ k0 j)) l) (+ k0 (+ (+ 0 j) l)))) '(omega)
         '(rw [heq] at hl)
         '(have ho (Ok (e (+ (+ 0 k0) (+ (+ 0 j) l))) (e (+ (+ (+ 0 k0) (+ (+ 0 j) l)) 1))) := (hk0 (+ (+ 0 j) l)))
         '(have heq2 (= (+ (+ 0 k0) (+ (+ 0 j) l)) (+ k0 (+ (+ 0 j) l)))) '(omega)
         '(rw [heq2] at ho)
         '(exact (And.intro hl ho)))])

(def entry-rule-forms
  "□◇⟨G⟩ of a suffix carried back to the behaviour (writ-c7d.58)."
  [(list 'a/theorem 'Writ.Action.recurrent_of_suffix
         '[σ :- Type, G :- (=> σ σ Prop), e :- (=> Nat σ), k0 :- Nat,
           h :- (Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.act σ G)) (fn [n :- Nat] (e (+ k0 n))) 0)]
         '(Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.act σ G)) e 0)
         '(unfold Writ.TL.always Writ.TL.eventually Writ.TL.act at h)
         '(unfold Writ.TL.always Writ.TL.eventually Writ.TL.act)
         '(intro k)
         '(obtain [l hl] := (h k))
         '(refine' (Exists.intro (+ k0 l) _))
         '(have hl2 (G (e (+ k0 (+ (+ 0 k) l))) (e (+ k0 (+ (+ (+ 0 k) l) 1)))) := hl)
         '(have heq (= (+ (+ 0 k) (+ k0 l)) (+ k0 (+ (+ 0 k) l)))) '(omega)
         '(rw [heq]) '(exact hl2))])

(def library-forms (-> recurrent-rule-forms (into premise-rule-forms) (into entry-rule-forms)))

(defn- declared? [n] (some? (env/lookup (a/env) (name/from-string (str n)))))

(defn install-library!
  "Admit writ.lean.temporal's library and these rules on the current env.  Idempotent."
  []
  (tl/install-library!)
  (locking #'install-library!
    (when-not (declared? "Writ.Action.recurrent_of_suffix")
      (rch/eval-forms! (remove #(declared? (second %)) library-forms))))
  :installed)

;; ── A spec's system ───────────────────────────────────────────────────────────────────────

(defn- sym [& parts] (symbol (apply str parts)))

(defn system-name
  "A Lean name for the system of property `pname` whose shape is `shape`."
  [pname shape]
  (str "WritActLive." (str/replace (str pname) #"[^A-Za-z0-9_]" "_") "_" (Integer/toHexString (bit-and (hash shape) 0x7fffffff))))

(defn- names
  "The names system G's forms read, over positions ps."
  [G ps kind within?]
  (let [pn (into {} (map-indexed (fn [i p] [p (sym "p" i)]) ps))
        St (sym G ".State")
        P #(sym G ".Pos." (pn %))
        on2 (fn [f] (f (list (sym St ".pos") 's) (list (sym St ".v") 's) (list (sym St ".st") 's)
                       (list (sym St ".pos") 's') (list (sym St ".v") 's') (list (sym St ".st") 's')))]
    (assoc (tl/forms-ctx G kind within?)
           :pn pn :P P
           :mk (fn [p v st] (list (sym St ".mk") (P p) v st))
           :t-of (fn [i] (list (sym G ".Theory." (sym "t" i)) 'th 'v 'st 'v' 'st'))
           :A (fn [& args] (list* (sym G ".Theory.A") 'th args))
           :w (fn [p v st] (list (sym G ".Theory.w") 'th p v st))
           :on2 on2)))

(defn- view-same
  "The view the same before and after a step of s to s' (the whole state, when whole?)."
  [{:keys [on2 w]} whole?]
  (if whole?
    '(Eq s' s)
    (on2 (fn [p v st p' v' st'] (list 'Eq (w p' v' st') (w p v st))))))

(defn- theory-form [G ts fields]
  (list* 'a/structure (sym G ".Theory") []
         (concat (for [[f t] fields] (list f t))
                 (for [i (range (count ts))] (list (sym "t" i) '(=> CljM.V CljM.V CljM.V CljM.V Prop))))))

(defn- shared-forms
  "Positions, states, the theory, Step and Fair, Next, D and En of system G; with opts'
  :entry and :fair0, Fair0, D0, En0 and Out (writ.lean.temporal/entry-forms)."
  [G ps ts fair fields & [opts]]
  (let [{:keys [pn mk]} (names G ps :leads-to false)
        Th (sym G ".Theory") St (sym G ".State")
        rel (fn [nm only cname]
              (list* 'a/inductive (sym G "." nm) ['th Th] :in 'Prop :indices ['s St 's' St]
                     (for [[i {:keys [from to]}] (map-indexed vector ts) :when (only i)]
                       (list (sym cname i) '[v CljM.V] '[st CljM.V] '[v' CljM.V] '[st' CljM.V]
                             ['h (list (sym G ".Theory." (sym "t" i)) 'th 'v 'st 'v' 'st')]
                             :where [(mk from 'v 'st) (mk to 'v' 'st')]))))]
    (into
     [(list* 'a/inductive (sym G ".Pos") [] (map #(list (pn %)) ps))
     (list 'a/structure St [] (list 'pos (sym G ".Pos")) '(v CljM.V) '(st CljM.V))
     (theory-form G ts fields)
     (rel "Step" (constantly true) "t")
     (rel "Fair" #(contains? fair %) "f")
     (list 'a/defn (sym G ".Next") ['th :- Th 's :- St 's' :- St] 'Prop
           (list 'Or (list (sym G ".Step") 'th 's 's') '(Eq s' s)))
     (list 'a/defn (sym G ".D") ['th :- Th 's :- St 's' :- St] 'Prop
           (list 'And (list (sym G ".Fair") 'th 's 's') '(Not (Eq s' s))))
     (list 'a/defn (sym G ".En") ['th :- Th 's :- St] 'Prop
           (list 'Exists (list 'fn ['s' :- St] (list (sym G ".D") 'th 's 's'))))]
    (concat
      (when (seq (:fair0 opts))
        (cons (rel "Fair0" #(contains? (set (:fair0 opts)) %) "h") (tl/step-defs G "0")))
      (when (seq (:entry opts)) (tl/entry-forms G ps (set (:entry opts))))))))

(defn- pos-fields [G] (let [Pos (sym G ".Pos")] (fn [ret] (list '=> Pos 'CljM.V 'CljM.V ret))))

(defn- fairness-form
  "WF_v or SF_v of G's fair action over execution e from 0."
  [G St strong?]
  (let [tl (fn [op & args] (list* (sym "Writ.TL." op) St args))
        En (list (sym G ".En") 'th) D (list (sym G ".D") 'th)]
    (list (sym "Writ.TL.timp") St
          (if strong? (tl "always" (tl "eventually" (tl "sp" En))) (tl "eventually" (tl "always" (tl "sp" En))))
          (tl "always" (tl "eventually" (tl "act" D))) 'e 0)))

(defn- statement
  "∀ th, G's obligations → ∀ e, □Next → T(e 0) → □J → fairness → premises → conclusion;
  with opts' :fair0, the fairness of the action that leaves the entry positions after the
  fair action's."
  [G {:keys [Th St T J on-s]} strong? premises concl & [{:keys [fair0 strong0?]}]]
  (list 'forall ['th :- Th]
        (list '=> (list (sym G ".assumptions") 'th)
              (list 'forall ['e :- (list '=> 'Nat St)]
                    (concat (list '=> (list 'forall '[n :- Nat] (list (sym G ".Next") 'th '(e n) '(e (+ n 1))))
                                  (list (on-s T) '(e 0))
                                  (list 'forall '[n :- Nat] (list (on-s J) '(e n)))
                                  (fairness-form G St strong?))
                            (when (seq fair0)
                              [(tl/fair-hyp St (list (sym G ".En0") 'th) (list (sym G ".D0") 'th) strong0?)])
                            premises
                            [concl])))))

(def ^:private in-T '(And.left hiv))
(def ^:private in-J '(And.right hiv))
(def ^:private in-T' '(And.left hiv2))
(def ^:private in-J' '(And.right hiv2))

(defn- region-tactics
  "hT, the region T throughout (always_inv from G.keep), and hi, T ∧ J throughout."
  [G {:keys [St T J on-s]}]
  (let [Ts (on-s T) Js (on-s J)]
    [(list 'have 'hT (list 'forall '[n :- Nat] (list Ts '(e n)))
           := (list 'Writ.Liveness.always_inv St Ts Js (list (sym G ".Next") 'th) 'e 'hT0
                    (list (sym G ".keep") 'th 'has) 'hn 'hJ))
     (list 'have 'hi (list 'forall '[n :- Nat] (list (list 'fn ['s :- St] (list 'And (list Ts 's) (list Js 's))) '(e n))))
     '(intro n) '(exact (And.intro (hT n) (hJ n)))]))

(defn- in-region [{:keys [St T J on-s]}]
  (list 'fn ['s :- St] (list 'And (list (on-s T) 's) (list (on-s J) 's))))

;; ── □◇⟨A⟩_v ─────────────────────────────────────────────────────────────────────────────

(defn recurrent-obligation-forms
  "The obligations of □◇⟨A⟩_v system G, in order, each [id form], every one assuming the
  state is in the region: per transition i, `K_i` (the step keeps T), `S_i` (the step is
  ⟨A⟩_v or raises no rank) and, for a fair one, `F_i` (a fair step that changes the state
  is ⟨A⟩_v or lowers the rank); per position, `N_a` (the fair action is enabled)."
  [G ps ts fair & [opts]]
  (let [{:keys [P mk T J m t-of]} (names G ps :infinitely-often false)
        entry (set (:entry opts))
        inner? #(not (contains? entry %))
        goal (fn [from to] (list (sym G ".Goal") 'th (mk from 'v 'st) (mk to 'v' 'st')))
        one '[v :- CljM.V, st :- CljM.V]
        two '[v :- CljM.V, st :- CljM.V, v' :- CljM.V, st' :- CljM.V]]
    (vec (concat
           (for [[i {:keys [from to]}] (map-indexed vector ts)]
             [[:keep i] (list 'forall two
                              (list '=> (T (P from) 'v 'st) (J (P from) 'v 'st) (t-of i) (T (P to) 'v' 'st')))])
           (for [[i {:keys [from to]}] (map-indexed vector ts)
                 :when (inner? from)
                 k (if (contains? fair i) [:step :fair] [:step])]
             [[k i] (list 'forall two
                          (concat (list '=> (T (P from) 'v 'st) (J (P from) 'v 'st) (t-of i))
                                  (when (= k :fair) [(list 'Not (list 'Eq (mk to 'v' 'st') (mk from 'v 'st)))])
                                  [(T (P to) 'v' 'st') (J (P to) 'v' 'st')
                                   (list 'Or (goal from to)
                                         (list (if (= k :fair) '< '<=) (m (P to) 'v' 'st') (m (P from) 'v 'st)))]))])
           (for [p ps :when (inner? p)]
             [[:enabled p] (list 'forall one
                                 (list '=> (T (P p) 'v 'st) (J (P p) 'v 'st) (list (sym G ".En") 'th (mk p 'v 'st))))])
           (when (seq (:fair0 opts))
             (for [p ps :when (not (inner? p))]
               [[:entry-enabled p]
                (list 'forall one (list '=> (T (P p) 'v 'st) (J (P p) 'v 'st) (list (sym G ".En0") 'th (mk p 'v 'st))))]))))))

(defn recurrent-form
  "The statement of G.live for □◇⟨A⟩_v: under every theory that meets G's obligations,
  every behaviour of G's Next that starts in T, keeps J and is fair to the fair action
  takes a ⟨A⟩_v step infinitely often."
  [G ps strong? & [opts]]
  (let [{:keys [St] :as n} (names G ps :infinitely-often false)]
    (statement G n strong? []
               (list 'Writ.TL.always St (list 'Writ.TL.eventually St (list 'Writ.TL.act St (list (sym G ".Goal") 'th))) 'e 0)
               opts)))

(defn- recurrent-theorem-form
  "G.live by recurrent_by_rank; with opts' :entry, over the suffix past the entry
  positions (writ.lean.temporal/entry-tactics), carried back by recurrent_of_suffix."
  [G ps ts fair strong? ob & [opts]]
  (let [{:keys [St on-s m] :as n} (names G ps :infinitely-often false)
        {:keys [fair0 strong0?]} opts
        entry (set (:entry opts))
        entry? (boolean (seq entry))
        rn (tl/region-names entry?)
        {:keys [in-T in-J in-T' in-J']} rn
        Is (if entry?
             (list 'fn ['s :- St] (list 'And (list (on-s (:T n)) 's) (list 'And (list (on-s (:J n)) 's) (list (sym G ".Out") 's))))
             (in-region n))
        hA (if strong? 'hw 'hw0)
        no-entry (fn [p] (list 'False.elim (list (sym G ".out_" ((tl/pos-names ps) p)) 'v 'st (:in-O rn))))
        fair-ts (filter #(contains? fair %) (range (count ts)))]
    (list* 'a/theorem (sym G ".live") [] (recurrent-form G ps strong? opts)
           (concat
             [(list* 'intro 'th 'has 'e 'hn 'hT0 'hJ 'hw0 (when (seq fair0) ['hwe0]))]
             (when strong? (tl/sf-tactics G St))
             (when (seq fair0) (tl/weak-of St (list (sym G ".En0") 'th) (list (sym G ".D0") 'th) strong0? 'hwe0 'hwe))
             (region-tactics G n)
             (when entry? (tl/entry-tactics G ps ts :action-recurrent ob opts entry))
             [(list 'apply (list 'Writ.Action.recurrent_by_rank St (on-s m) (list (sym G ".En") 'th) (list (sym G ".D") 'th)
                                 (list (sym G ".Goal") 'th) (list (sym G ".Next") 'th) Is))
              ;; a step is ⟨A⟩_v or raises no rank; a stutter keeps it
              '(intro s s' hiv hns hiv2)
              (list 'cases 'hns :with
                    ['(inl hst)
                     (list* 'cases 'hst :with
                            (tl/transition-arms G ps ts (range (count ts)) "t"
                                                (fn [i] (list 'exact (list (ob [:step i]) 'v 'st 'v' 'st' in-T in-J 'h in-T' in-J')))
                                                entry rn))]
                    ['(inr heq) '(subst heq) '(right) '(exact (Nat.le_refl _))])
              ;; a fair step that changes the state is ⟨A⟩_v or lowers it
              '(intro s s' hiv hd hiv2)
              '(obtain [hf hne] := hd)
              (if (seq fair-ts)
                (list* 'cases 'hf :with
                       (tl/transition-arms G ps ts fair-ts "f"
                                           (fn [i] (list 'exact (list (ob [:fair i]) 'v 'st 'v' 'st' in-T in-J 'h 'hne in-T' in-J')))
                                           entry rn))
                '(cases hf))
              ;; the fair action is enabled
              '(intro s hiv)]
             (tl/by-position ps (fn [p] (if (contains? entry p) (no-entry p) (list (ob [:enabled p]) 'v 'st in-T in-J))))
             (if entry?
               ['(exact hn2) '(exact hi2) (list 'exact (list 'Writ.Liveness.wf_from St (list (sym G ".En") 'th) (list (sym G ".D") 'th) 'e 'k0 hA))]
               ['(exact hn) '(exact hi) (list 'exact hA)])))))

(defn recurrent-forms
  "The declaration forms of □◇⟨A⟩_v system G: positions ps (the first the first step),
  transitions ts ([{:from :to}], in order), fair the indices of the helpful fair action's
  transitions, whole? when the view is the whole state, strong? (strong fairness); opts
  :entry, :fair0 and :strong0? as writ.lean.temporal/system-forms takes them."
  [G ps ts fair whole? strong? & [opts]]
  (let [F (pos-fields G)
        {:keys [Th St on2 A] :as n} (names G ps :infinitely-often false)
        obs (recurrent-obligation-forms G ps ts fair opts)
        idx (into {} (map-indexed (fn [i [id]] [id i]) obs))
        ob #(tl/proj 'has (idx %) (count obs))]
    (conj (shared-forms G ps ts fair [['T (F 'Prop)] ['J (F 'Prop)] ['m (F 'Nat)]
                                      ['A (list '=> (sym G ".Pos") 'CljM.V 'CljM.V (sym G ".Pos") 'CljM.V 'CljM.V 'Prop)]
                                      ['w (F 'CljM.V)]]
                        opts)
          ;; ⟨A⟩_v: a step of A that changes the view
          (list 'a/defn (sym G ".Goal") ['th :- Th 's :- St 's' :- St] 'Prop
                (list 'And (on2 A) (list 'Not (view-same n whole?))))
          (list 'a/defn (sym G ".assumptions") ['th :- Th] 'Prop (tl/conj-of (map second obs)))
          (tl/keep-theorem-form G ts ob)
          (recurrent-theorem-form G ps ts fair strong? ob opts))))

;; ── ◇□[A]_v → ◇p, → □◇p ──────────────────────────────────────────────────────────────────

(defn premise-obligation-forms
  "The obligations of premise system G of kind (:eventually or :infinitely-often), as
  writ.lean.temporal/obligation-forms, but `O1_i` and `O2_i` (the step and fair ones)
  assume the step meets [A]_v, `G.Ok`, after the transition."
  [G ps ts fair kind within?]
  (let [{:keys [mk]} (names G ps kind within?)
        ok (fn [from to] (list (sym G ".Ok") 'th (mk from 'v 'st) (mk to 'v' 'st')))]
    (mapv (fn [[[k i :as id] form]]
            (if (contains? #{:step :fair} k)
              (let [{:keys [from to]} (nth ts i)
                    [fa bs [_ & hs]] form
                    n (inc (.indexOf (vec hs) (list (sym G ".Theory." (sym "t" i)) 'th 'v 'st 'v' 'st')))]
                [id (list fa bs (concat ['=>] (take n hs) [(ok from to)] (drop n hs)))])
              [id form]))
          (tl/obligation-forms G ps ts fair kind within?))))

(defn premise-form
  "The statement of G.live for ◇□[A]_v → ◇Q (kind :eventually) or → □◇Q
  (:infinitely-often): under every theory that meets G's obligations, every fair
  behaviour of G's Next from T keeping J whose steps from some point on meet [A]_v meets
  the conclusion from its first state."
  [G ps kind strong?]
  (let [{:keys [St Q on-s] :as n} (names G ps kind false)
        Qs (list 'Writ.TL.sp St (on-s Q))]
    (statement G n strong?
               [(list 'Writ.TL.eventually St (list 'Writ.TL.always St (list 'Writ.TL.act St (list (sym G ".Ok") 'th))) 'e 0)]
               (case kind
                 :eventually (list 'Writ.TL.eventually St Qs 'e 0)
                 :infinitely-often (list 'Writ.TL.always St (list 'Writ.TL.eventually St Qs) 'e 0)))))

(defn- premise-theorem-form [G {:keys [ps ts fair kind within? strong?]} ob]
  (let [{:keys [St Q Pk Rk m on-s] :as n} (names G ps kind within?)
        fair-ts (filter #(contains? fair %) (range (count ts)))
        Qs (on-s Q) Ok (list (sym G ".Ok") 'th) Next (list (sym G ".Next") 'th)
        e' '(fn [n :- Nat] (e (+ k0 n)))
        Is (in-region n)
        both (fn [r] (list 'fn ['s :- St 's' :- St] (list 'And (list r 's 's') (list Ok 's 's'))))]
    (list* 'a/theorem (sym G ".live") [] (premise-form G ps kind strong?)
           (concat
             ['(intro th has e hn hT0 hJ hw0 hok)]
             (when strong? (tl/sf-tactics G St))
             (region-tactics G n)
             ;; the suffix from which every step meets [A]_v
             [(list 'obtain '[k0 hsuf] := (list 'Writ.Action.premise_suffix St Next Ok (list (sym G ".En") 'th)
                                                (list (sym G ".D") 'th) 'e 'hn 'hok (if strong? 'hw 'hw0)))
              '(obtain [hn2 hw2] := hsuf)
              (list 'have 'hi2 (list 'forall '[n :- Nat] (list Is (list e' 'n))))
              '(intro n) '(exact (hi (+ k0 n)))
              (case kind
                :eventually (list 'apply (list 'Writ.Action.eventually_of_suffix St Qs 'e 'k0))
                :infinitely-often (list 'apply (list 'Writ.Action.always_eventually_of_suffix St Qs 'e 'k0)))
              (case kind
                :eventually (list 'apply (list 'Writ.Liveness.eventually_of_leads_to_not St Qs e' 0))
                :infinitely-often (list 'apply (list 'Writ.Liveness.always_eventually_of_leads_to_true St Qs e' 0)))]
             (when within?
               (concat [(list 'apply (list 'Writ.Liveness.leads_to_mono_inv St (on-s Pk) (on-s Rk) Qs Is e' 0 'hi2))
                        '(intro s hiv hP)]
                       (tl/by-position ps (fn [p] (list (ob [:within p]) 'v 'st in-T in-J 'hP)))))
             [(list 'apply (list 'Writ.Liveness.rank_wf_inv St (on-s Rk) Qs (on-s m) (list (sym G ".En") 'th)
                                 (both (list (sym G ".D") 'th)) (both Next) Is))
              ;; a step of the suffix: by its transition's obligation, a stutter keeps the rank
              '(intro s s' hiv hP hQ hns hiv2)
              '(obtain [hns1 hok1] := hns)
              (list 'cases 'hns1 :with
                    ['(inl hst)
                     (list* 'cases 'hst :with
                            (for [i (range (count ts))]
                              [(list (sym "t" i) 'v 'st 'v' 'st' 'h)
                               (list 'exact (list (ob [:step i]) 'v 'st 'v' 'st' in-T in-J 'hP 'hQ 'h 'hok1 in-T' in-J'))]))]
                    ['(inr heq) '(subst heq) '(right) '(exact (And.intro hP (Nat.le_refl _)))])
              '(intro s s' hiv hP hQ hd hiv2)
              '(obtain [hd1 hok1] := hd)
              '(obtain [hf hne] := hd1)
              (if (seq fair-ts)
                (list* 'cases 'hf :with
                       (for [i fair-ts]
                         [(list (sym "f" i) 'v 'st 'v' 'st' 'h)
                          (list 'exact (list (ob [:fair i]) 'v 'st 'v' 'st' in-T in-J 'hP 'hQ 'h 'hok1 'hne in-T' in-J'))]))
                '(cases hf))
              '(intro s hiv hP hQ)]
             (tl/by-position ps (fn [p] (list (ob [:enabled p]) 'v 'st in-T in-J 'hP 'hQ)))
             ['(exact hn2) '(exact hi2) '(exact hw2)]))))

(defn premise-forms
  "The declaration forms of premise system G of shape {:ps :ts :fair :kind :within?
  :whole? :strong?}: as writ.lean.temporal/system-forms for kind (:eventually or
  :infinitely-often), with the action A and view w in the theory and `G.Ok`, [A]_v
  (whole? when the view is the whole state)."
  [G {:keys [ps ts fair kind within? whole?] :as sh}]
  (let [F (pos-fields G)
        {:keys [Th St on2 A] :as n} (names G ps kind within?)
        obs (premise-obligation-forms G ps ts fair kind within?)
        idx (into {} (map-indexed (fn [i [id]] [id i]) obs))
        ob #(tl/proj 'has (idx %) (count obs))]
    (conj (shared-forms G ps ts fair [['P (F 'Prop)] ['Q (F 'Prop)] ['R (F 'Prop)] ['T (F 'Prop)] ['J (F 'Prop)]
                                      ['m (F 'Nat)]
                                      ['A (list '=> (sym G ".Pos") 'CljM.V 'CljM.V (sym G ".Pos") 'CljM.V 'CljM.V 'Prop)]
                                      ['w (F 'CljM.V)]])
          (list 'a/defn (sym G ".Ok") ['th :- Th 's :- St 's' :- St] 'Prop
                (if whole? '(Eq s' s) (list 'Or (on2 A) (view-same n false))))
          (list 'a/defn (sym G ".assumptions") ['th :- Th] 'Prop (tl/conj-of (map second obs)))
          (tl/keep-theorem-form G ts ob)
          (premise-theorem-form G sh ob))))

;; ── Checking a theorem ────────────────────────────────────────────────────────────────────

(def allowed-axioms rch/allowed-axioms)

(defn check-live!
  "Hold theorem thm to statement form (of system G, `probe` naming it) on the standard
  axioms only: {:theorem :axioms}, or throws ex-info {::refused why}."
  [G thm probe form]
  (when-not (declared? thm)
    (throw (ex-info (str "no theorem " thm) {::refused :missing})))
  (let [probe (str G "." probe)]
    (when-not (declared? probe)
      (rch/eval-forms! [(list 'a/defn (symbol probe) [] 'Prop form)]))
    (when-not (= (str (rch/statement thm)) (str (:value (env/lookup (a/env) (name/from-string probe)))))
      (throw (ex-info (str thm " does not state the property of " G) {::refused :statement}))))
  (let [axioms (vec (sort (distinct (a/collect-axioms (str thm)))))
        bad (remove allowed-axioms axioms)]
    (when (seq bad)
      (throw (ex-info (str thm " rests on " (str/join ", " bad)) {::refused :axioms :axioms (vec bad)})))
    {:theorem (str thm) :axioms axioms}))

(defn recurrent-system!
  "Build and check the □◇⟨A⟩_v system of property pname and its theorem.  Needs the model
  installed (writ.lean.clj-model.laws/ensure-session!).  {:system G :theorem :axioms};
  throws when the kernel refuses."
  [pname ps ts fair whole? strong? & [opts]]
  (config/off-the-clock #(do (rch/install-library!) (install-library!)))
  (let [opts (not-empty (into {} (remove (comp nil? val)) (select-keys opts [:entry :fair0 :strong0?])))
        shape (cond-> [ps ts (sort fair) whole? strong? :recurrent :st]
                opts (conj (-> opts (update :entry #(sort-by str %)) (update :fair0 sort))))
        G (system-name pname shape)]
    (tl/build-system! G (str G ".live") (recurrent-forms G ps ts (set fair) whole? strong? opts))
    (assoc (check-live! G (str G ".live") (str "recurrent_statement" (when strong? "_sf")
                                                   (when opts (str "_" (Integer/toHexString (bit-and (hash opts) 0x7fffffff)))))
                        (recurrent-form G ps strong? opts))
           :system G)))

(defn premise-system!
  "Build and check the system of ◇□[A]_v → ◇p (kind :eventually) or → □◇p
  (:infinitely-often) of property pname, of shape {:ps :ts :fair :kind :within? :whole?
  :strong?} (premise-forms), and its theorem.  {:system G :theorem :axioms}; throws when
  the kernel refuses."
  [pname {:keys [ps ts fair kind within? whole? strong?] :as sh}]
  (config/off-the-clock #(do (rch/install-library!) (install-library!)))
  (let [G (system-name pname [ps ts (sort fair) kind within? whole? strong? :premise :st])]
    (tl/build-system! G (str G ".live") (premise-forms G (update sh :fair set)))
    (assoc (check-live! G (str G ".live") (str "premise_statement_" (name kind) (when strong? "_sf"))
                        (premise-form G ps kind strong?))
           :system G)))
