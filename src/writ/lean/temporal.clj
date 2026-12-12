(ns writ.lean.temporal
  "Liveness in writ's Lean library: TLA+'s temporal operators over executions, Quint's
  proof rules for them, and a behaviour spec's fair transition system, whose leads-to,
  eventually or infinitely-often the kernel proves from a ranking's obligations.

  Ported from Quint (Apache 2.0, Copyright 2022 Informal Systems, see NOTICE):
  lean/Quint/Liveness.lean (`eventually_of_leads_to_not`, `leads_to_by_rank`, `wf1_inv`,
  which Quint takes from Lentil's proof mode) and lean/Quint/Temporal.lean (what fairness
  means: `WF_v(A)` is `◇□ ENABLED ⟨A⟩_v → □◇ ⟨A⟩_v`, `SF_v(A)` the same with `□◇` on the
  left, where `⟨A⟩_v` is a step of A that changes the state; and a behaviour may stutter at
  any step).

  The operators (`library-forms`), Lentil's, as Quint's proofs read them: a formula is a
  predicate of an execution `e : Nat → σ` at a position `i`.

    Writ.TL.sp f e i        ⌜f⌝, f of the state at i
    Writ.TL.act r e i       ⟨r⟩, r of the step from i
    Writ.TL.always p e i    □p:  p at every position from i
    Writ.TL.eventually p    ◇p:  p at some position from i
    Writ.TL.timp / tnot     → and ¬ of formulas
    Writ.TL.leads_to p q    p ↝ q, □(p → ◇q)

  The rules, each the Quint proof's argument step for step:

    Writ.Liveness.eventually_of_leads_to_not   ◇q from ¬q ↝ q
    Writ.Liveness.leads_to_by_rank             P ↝ Q from a rank m that every P-step lowers,
                                               (P ∧ ¬Q ∧ m = k) ↝ (Q ∨ (P ∧ m < k)) for each k
    Writ.Liveness.wf1_inv                      WF1 with an invariant, for ◇□E → □◇D
    Writ.Liveness.always_eventually_of_leads_to_true   □◇q from True ↝ q
    Writ.Liveness.wf_of_sf                     strong fairness gives the weak one's premise
    Writ.Liveness.leads_to_mono                P ↝ Q from R ↝ Q where P implies R or Q
    Writ.Liveness.rank_wf                      the three above composed: P ↝ Q from per-step
                                               facts about the rank and a fair action

  Where writ diverges.  Lentil states its rules over formulas, `p q E D : pred σ`, and
  entailment `|-tl-`; writ's P, Q, E are predicates of one state and D and next relations
  of a step, since every property and fairness writ states is one of states and steps, and
  the hypotheses are stated as `∀ s s', ...` rather than as `□` of an implication.  Quint
  closes a proof's goals about one step with Veil's `unveil_temporal` and `grind`; here a
  system's theorem splits them by `cases` on its `Step` and `Fair` relations, one case per
  transition, each closed by its own obligation (`spec-system!`), as writ.lean.reachable
  closes `holds%`.  `or_and_implies` is not ported: that `cases` is what it does.

  A behaviour spec's system (`system-forms`), after writ.lean.reachable's: positions,
  `G.State` (a position and the value passed there), a theory whose transitions `t_i` and
  whose P, Q, R and rank m are left abstract, `G.Step` with a constructor per transition,
  `G.Next` a step or a stutter, `G.Fair` with a constructor per transition of the helpful
  fair action, `G.D` (a fair step that changes the state, ⟨A⟩_v) and `G.En` (ENABLED ⟨A⟩_v).
  The obligations are hypotheses of the theory (`G.assumptions`), each discharged as an
  ordinary writ law over the code (writ.spec.liveness-rank); the kernel checks that they,
  with the fairness the spec declares, make the property hold of every behaviour."
  (:require [clojure.string :as str]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.reachable :as rch]))

;; ── The library: Lentil's operators and Quint's rules ─────────────────────────────────────

(def ^:private F '(=> (=> Nat σ) Nat Prop))
(def ^:private X '[e :- (=> Nat σ), i :- Nat])

(defn- op [nm params body]
  (list 'a/defn nm (into (into '[σ :- Type] params) X) 'Prop body))

(def operator-forms
  "Lentil's temporal operators, over an execution and a position."
  [(op 'Writ.TL.sp '[f :- (=> σ Prop)] '(f (e i)))
   (op 'Writ.TL.act '[r :- (=> σ σ Prop)] '(r (e i) (e (+ i 1))))
   (op 'Writ.TL.tnot ['p :- F] '(Not (p e i)))
   (op 'Writ.TL.timp ['p :- F 'q :- F] '(=> (p e i) (q e i)))
   (op 'Writ.TL.always ['p :- F] '(forall [k :- Nat] (p e (+ i k))))
   (op 'Writ.TL.eventually ['p :- F] '(Exists (fn [k :- Nat] (p e (+ i k)))))
   (list 'a/defn 'Writ.TL.leads_to ['σ :- 'Type 'p :- F 'q :- F] F
         '(Writ.TL.always σ (Writ.TL.timp σ p (Writ.TL.eventually σ q))))])

(defn- sp [f] (list 'Writ.TL.sp 'σ f))

(def ^:private leads-unfold '(unfold Writ.TL.leads_to Writ.TL.always Writ.TL.timp Writ.TL.eventually Writ.TL.sp))

(def rule-forms
  "Quint.Liveness's rules, and the lemmas writ composes them with."
  [;; ◇ q from ¬q ↝ q: either q holds already, or it follows from ¬q
   (list 'a/theorem 'Writ.Liveness.eventually_of_leads_to_not
         ['σ :- 'Type 'q :- '(=> σ Prop) 'e :- '(=> Nat σ) 'i :- 'Nat
          'h :- (list 'Writ.TL.leads_to 'σ (sp '(fn [s :- σ] (Not (q s)))) (sp 'q) 'e 'i)]
         (list 'Writ.TL.eventually 'σ (sp 'q) 'e 'i)
         '(unfold Writ.TL.leads_to Writ.TL.always Writ.TL.timp Writ.TL.eventually Writ.TL.sp at h)
         '(unfold Writ.TL.eventually Writ.TL.sp)
         '(by_cases hq :- (q (e i)))
         '(refine' (Exists.intro 0 _)) '(exact hq)
         '(exact (h 0 hq)))
   ;; □◇ q from True ↝ q
   (list 'a/theorem 'Writ.Liveness.always_eventually_of_leads_to_true
         ['σ :- 'Type 'q :- '(=> σ Prop) 'e :- '(=> Nat σ) 'i :- 'Nat
          'h :- (list 'Writ.TL.leads_to 'σ (sp '(fn [s :- σ] True)) (sp 'q) 'e 'i)]
         (list 'Writ.TL.always 'σ (list 'Writ.TL.eventually 'σ (sp 'q)) 'e 'i)
         '(unfold Writ.TL.leads_to Writ.TL.always Writ.TL.timp Writ.TL.eventually Writ.TL.sp at h)
         '(unfold Writ.TL.always Writ.TL.eventually Writ.TL.sp)
         '(intro k)
         '(exact (h k True.intro)))
   ;; P ↝ Q from a rank that every step out of P lowers, until Q holds
   (list 'a/theorem 'Writ.Liveness.leads_to_by_rank
         ['σ :- 'Type 'P :- '(=> σ Prop) 'Q :- '(=> σ Prop) 'm :- '(=> σ Nat) 'e :- '(=> Nat σ) 'i :- 'Nat
          'h :- (list 'forall '[k :- Nat]
                      (list 'Writ.TL.leads_to 'σ
                            (sp '(fn [s :- σ] (And (P s) (And (Not (Q s)) (= (m s) k)))))
                            (sp '(fn [s :- σ] (Or (Q s) (And (P s) (< (m s) k)))))
                            'e 'i))]
         (list 'Writ.TL.leads_to 'σ (sp 'P) (sp 'Q) 'e 'i)
         leads-unfold
         '(intro j0 hP0)
         '(have aux (forall [n :- Nat, k :- Nat, j :- Nat]
                      (=> (< k n) (= (m (e (+ i j))) k) (P (e (+ i j)))
                          (Exists (fn [l :- Nat] (Q (e (+ (+ i j) l))))))))
         '(intro n) '(induction n) '(intro k j hk) '(omega) '(rename_i n ih) '(intro k j hk hm hP)
         '(by_cases hQ :- (Q (e (+ i j))))
         '(refine' (Exists.intro 0 _)) '(exact hQ)
         '(specialize h k)
         (list 'unfold 'Writ.TL.leads_to 'Writ.TL.always 'Writ.TL.timp 'Writ.TL.eventually 'Writ.TL.sp 'at 'h)
         '(obtain [l hl] := (h j (And.intro hP (And.intro hQ hm))))
         '(cases hl) '(rename_i hq) '(refine' (Exists.intro l _)) '(exact hq)
         '(rename_i hr) '(obtain [hP2 hlt] := hr)
         '(have heq0 (= (+ (+ i j) l) (+ i (+ j l)))) '(omega)
         '(rw [heq0] at hP2 hlt)
         '(have hn (< (m (e (+ i (+ j l)))) n)) '(omega)
         '(obtain [l2 hl2] := (ih (m (e (+ i (+ j l)))) (+ j l) hn rfl hP2))
         '(refine' (Exists.intro (+ l l2) _))
         '(have heq (= (+ (+ i (+ j l)) l2) (+ (+ i j) (+ l l2)))) '(omega)
         '(rw [heq] at hl2) '(exact hl2)
         '(exact (aux (+ (m (e (+ i j0))) 1) (m (e (+ i j0))) j0 (Nat.lt_succ_self (m (e (+ i j0)))) rfl hP0)))
   ;; WF1 for a fairness assumption ◇□E → □◇D, with an invariant inv of every state
   (list 'a/theorem 'Writ.Liveness.wf1_inv
         '[σ :- Type, p :- (=> σ Prop), q :- (=> σ Prop), E :- (=> σ Prop), inv :- (=> σ Prop),
           D :- (=> σ σ Prop), next :- (=> σ σ Prop),
           h1 :- (forall [s :- σ, s' :- σ] (=> (p s) (inv s) (next s s') (inv s') (Or (p s') (q s')))),
           h2 :- (forall [s :- σ, s' :- σ] (=> (D s s') (p s) (inv s) (next s s') (inv s') (q s'))),
           h3 :- (forall [s :- σ] (=> (p s) (inv s) (E s))),
           e :- (=> Nat σ), i :- Nat,
           hn :- (forall [n :- Nat] (next (e n) (e (+ n 1)))),
           hi :- (forall [n :- Nat] (inv (e n))),
           hw :- (Writ.TL.timp σ (Writ.TL.eventually σ (Writ.TL.always σ (Writ.TL.sp σ E)))
                               (Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.act σ D))) e i)]
         (list 'Writ.TL.leads_to 'σ (sp 'p) (sp 'q) 'e 'i)
         leads-unfold
         '(intro k hp)
         '(apply Classical.byContradiction) '(intro hq)
         ;; without q, p holds from k on
         '(have hq2 (forall [l :- Nat] (Not (q (e (+ (+ i k) l))))))
         '(intro l hl) '(apply hq) '(refine' (Exists.intro l _)) '(exact hl)
         '(have hpl (forall [l :- Nat] (p (e (+ (+ i k) l)))))
         '(intro l) '(induction l) '(exact hp) '(rename_i l ih)
         '(have hor (Or (p (e (+ (+ (+ i k) l) 1))) (q (e (+ (+ (+ i k) l) 1))))
                := (h1 (e (+ (+ i k) l)) (e (+ (+ (+ i k) l) 1)) ih (hi (+ (+ i k) l)) (hn (+ (+ i k) l))
                       (hi (+ (+ (+ i k) l) 1))))
         '(cases hor) '(rename_i hpn) '(exact hpn) '(rename_i hqn) '(exact (False.elim (hq2 (+ l 1) hqn)))
         ;; so E holds from k on, and fairness gives a D step, which reaches q
         '(unfold Writ.TL.timp Writ.TL.eventually Writ.TL.always Writ.TL.sp Writ.TL.act at hw)
         '(have hE (Exists (fn [k2 :- Nat] (forall [l :- Nat] (E (e (+ (+ i k2) l)))))))
         '(refine' (Exists.intro k _)) '(intro l) '(exact (h3 (e (+ (+ i k) l)) (hpl l) (hi (+ (+ i k) l))))
         '(obtain [j hj] := (hw hE k))
         '(exact (hq2 (+ j 1) (h2 (e (+ (+ i k) j)) (e (+ (+ (+ i k) j) 1)) hj (hpl j) (hi (+ (+ i k) j))
                                  (hn (+ (+ i k) j)) (hi (+ (+ (+ i k) j) 1))))))
   ;; SF_v(A) implies WF_v(A): ◇□E gives □◇E
   (list 'a/theorem 'Writ.Liveness.wf_of_sf
         '[σ :- Type, E :- (=> σ Prop), D :- (=> σ σ Prop), e :- (=> Nat σ), i :- Nat,
           hs :- (Writ.TL.timp σ (Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.sp σ E)))
                               (Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.act σ D))) e i)]
         '(Writ.TL.timp σ (Writ.TL.eventually σ (Writ.TL.always σ (Writ.TL.sp σ E)))
                        (Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.act σ D))) e i)
         '(unfold Writ.TL.timp Writ.TL.eventually Writ.TL.always Writ.TL.sp Writ.TL.act at hs)
         '(unfold Writ.TL.timp Writ.TL.eventually Writ.TL.always Writ.TL.sp Writ.TL.act)
         '(intro hea)
         '(apply hs)
         '(obtain [k hk] := hea)
         '(intro j)
         '(refine' (Exists.intro k _))
         '(have heq (= (+ (+ i j) k) (+ (+ i k) j))) '(omega)
         '(rw [heq])
         '(exact (hk j)))
   ;; P ↝ Q from R ↝ Q, where P implies R or Q
   (list 'a/theorem 'Writ.Liveness.leads_to_mono
         ['σ :- 'Type 'P :- '(=> σ Prop) 'R :- '(=> σ Prop) 'Q :- '(=> σ Prop) 'e :- '(=> Nat σ) 'i :- 'Nat
          'hpr :- '(forall [s :- σ] (=> (P s) (Or (R s) (Q s))))
          'h :- (list 'Writ.TL.leads_to 'σ (sp 'R) (sp 'Q) 'e 'i)]
         (list 'Writ.TL.leads_to 'σ (sp 'P) (sp 'Q) 'e 'i)
         (list 'unfold 'Writ.TL.leads_to 'Writ.TL.always 'Writ.TL.timp 'Writ.TL.eventually 'Writ.TL.sp 'at 'h)
         leads-unfold
         '(intro k hp)
         '(have hor (Or (R (e (+ i k))) (Q (e (+ i k)))) := (hpr (e (+ i k)) hp))
         '(cases hor)
         '(rename_i hr) '(exact (h k hr))
         '(rename_i hq) '(refine' (Exists.intro 0 _)) '(exact hq))
   ;; the rules composed: P ↝ Q from a rank no step raises and a fair step lowers, where the
   ;; fair action is enabled (Quint's proof of ewd840's liveness, as a lemma)
   (list 'a/theorem 'Writ.Liveness.rank_wf
         '[σ :- Type, P :- (=> σ Prop), Q :- (=> σ Prop), m :- (=> σ Nat), E :- (=> σ Prop),
           D :- (=> σ σ Prop), next :- (=> σ σ Prop),
           hstep :- (forall [s :- σ, s' :- σ] (=> (P s) (Not (Q s)) (next s s') (Or (Q s') (And (P s') (<= (m s') (m s)))))),
           hfair :- (forall [s :- σ, s' :- σ] (=> (P s) (Not (Q s)) (D s s') (Or (Q s') (And (P s') (< (m s') (m s)))))),
           hen :- (forall [s :- σ] (=> (P s) (Not (Q s)) (E s))),
           e :- (=> Nat σ), i :- Nat,
           hn :- (forall [n :- Nat] (next (e n) (e (+ n 1)))),
           hw :- (Writ.TL.timp σ (Writ.TL.eventually σ (Writ.TL.always σ (Writ.TL.sp σ E)))
                               (Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.act σ D))) e i)]
         (list 'Writ.TL.leads_to 'σ (sp 'P) (sp 'Q) 'e 'i)
         '(apply (Writ.Liveness.leads_to_by_rank σ P Q m e i))
         '(intro k)
         '(apply (Writ.Liveness.wf1_inv σ (fn [s :- σ] (And (P s) (And (Not (Q s)) (= (m s) k))))
                                         (fn [s :- σ] (Or (Q s) (And (P s) (< (m s) k))))
                                         E (fn [s :- σ] True) D next))
         ;; a step keeps p or reaches q
         '(intro s s' hp hi hns hi2)
         '(obtain [hP [hQ hm]] := hp)
         '(have hor (Or (Q s') (And (P s') (<= (m s') (m s)))) := (hstep s s' hP hQ hns))
         '(cases hor)
         '(rename_i hq) '(right) '(left) '(exact hq)
         '(rename_i hr) '(obtain [hP2 hle] := hr)
         '(by_cases hQ2 :- (Q s'))
         '(right) '(left) '(exact hQ2)
         '(have hor2 (Or (< (m s') k) (>= (m s') k)) := (Nat.lt_or_ge (m s') k))
         '(cases hor2) '(rename_i hlt)
         '(right) '(right) '(exact (And.intro hP2 hlt))
         '(rename_i hge) '(left) '(refine' (And.intro hP2 (And.intro hQ2 _))) '(omega)
         ;; a fair step reaches q
         '(intro s s' hd hp hi hns hi2)
         '(obtain [hP [hQ hm]] := hp)
         '(have hor (Or (Q s') (And (P s') (< (m s') (m s)))) := (hfair s s' hP hQ hd))
         '(cases hor)
         '(rename_i hq) '(left) '(exact hq)
         '(rename_i hr) '(obtain [hP2 hlt] := hr)
         '(right) '(refine' (And.intro hP2 _)) '(omega)
         ;; p enables the fair action
         '(intro s hp hi)
         '(obtain [hP [hQ hm]] := hp)
         '(exact (hen s hP hQ))
         '(exact hn)
         '(intro n) '(exact True.intro)
         '(exact hw))])

(def library-forms (into operator-forms rule-forms))

(defn- declared? [n] (some? (env/lookup (a/env) (name/from-string (str n)))))

(defn install-library!
  "Admit the operators and rules on the current env.  Idempotent."
  []
  (locking #'install-library!
    (when-not (declared? "Writ.Liveness.rank_wf")
      (rch/eval-forms! library-forms)))
  :installed)

;; ── A behaviour spec's fair system and its liveness theorem ──────────────────────────────

(defn- sym [& parts] (symbol (apply str parts)))

(defn system-name
  "A Lean name for the liveness system of property `pname` whose shape is `shape`."
  [pname shape]
  (str "WritLive." (str/replace (str pname) #"[^A-Za-z0-9_]" "_") "_" (Integer/toHexString (bit-and (hash shape) 0x7fffffff))))

(defn- conj-of [props]
  (case (count props)
    0 'True
    1 (first props)
    (reduce (fn [acc p] (list 'And p acc)) (last props) (reverse (butlast props)))))

(defn- proj [h i n]
  (let [inner (nth (iterate #(list 'And.right %) h) i)]
    (if (< i (dec n)) (list 'And.left inner) inner)))

(defn- disj-of [props]
  (case (count props)
    0 'False
    1 (first props)
    (reduce (fn [acc p] (list 'Or p acc)) (last props) (reverse (butlast props)))))

(defn- forms-ctx
  "The names and the predicate forms of system G of kind (:leads-to, :eventually,
  :infinitely-often), within? whether a region R is given."
  [G kind within?]
  (let [Th (sym G ".Theory") St (sym G ".State")
        f (fn [field] (fn [p v] (list (sym G ".Theory." field) 'th p v)))
        Q (f "Q")
        Pk (case kind
             :leads-to (f "P")
             :eventually (fn [p v] (list 'Not (Q p v)))
             :infinitely-often (fn [_ _] 'True))
        Rk (if within? (f "R") Pk)
        on-s (fn [g] (list 'fn ['s :- St] (g (list (sym St ".pos") 's) (list (sym St ".v") 's))))]
    {:Th Th :St St :Q Q :Pk Pk :Rk Rk :m (f "m") :on-s on-s}))

(defn obligation-forms
  "The obligations of system G, in order, each [id form]: per position a, :within's
  `W_a` (P implies R or Q); per transition i, `O1_i` (no step from R ∧ ¬Q raises the rank
  or leaves R without reaching Q) and, for a fair one, `O2_i` (a fair step that changes the
  state lowers it or reaches Q); per position, `O3_a` (from R ∧ ¬Q the fair action is
  enabled, ENABLED ⟨A⟩_v)."
  [G ps ts fair kind within?]
  (let [{:keys [St Q Pk Rk m]} (forms-ctx G kind within?)
        pn (into {} (map-indexed (fn [i p] [p (sym "p" i)]) ps))
        P #(sym G ".Pos." (pn %))
        mk (fn [p v] (list (sym St ".mk") (P p) v))]
    (vec (concat
           (when within?
             (for [p ps]
               [[:within p] (list 'forall '[v :- CljM.V] (list '=> (Pk (P p) 'v) (list 'Or (Rk (P p) 'v) (Q (P p) 'v))))]))
           (for [[i {:keys [from to]}] (map-indexed vector ts)
                 [k ok] (cons [:step true] (when (contains? fair i) [[:fair true]]))
                 :when ok]
             [[k i]
              (list 'forall '[v :- CljM.V, v' :- CljM.V]
                    (concat (list '=> (Rk (P from) 'v) (list 'Not (Q (P from) 'v))
                                  (list (sym G ".Theory." (sym "t" i)) 'th 'v 'v'))
                            (when (= k :fair) [(list 'Not (list 'Eq (mk to 'v') (mk from 'v)))])
                            [(list 'Or (Q (P to) 'v')
                                   (list 'And (Rk (P to) 'v')
                                         (list (if (= k :fair) '< '<=) (m (P to) 'v') (m (P from) 'v))))]))])
           (for [p ps]
             [[:enabled p]
              (list 'forall '[v :- CljM.V]
                    (list '=> (Rk (P p) 'v) (list 'Not (Q (P p) 'v)) (list (sym G ".En") 'th (mk p 'v))))])))))

(defn live-form
  "The statement `holds_temporal%` of system G: under every theory that meets G's
  obligations, every behaviour of G's Next (a step or a stutter) that is fair to its fair
  action (weakly, or strongly when strong?) meets the property from its first state."
  [G kind strong?]
  (let [{:keys [Th St Q Pk on-s]} (forms-ctx G kind false)
        tl (fn [op & args] (list* (sym "Writ.TL." op) St args))
        En (list (sym G ".En") 'th) D (list (sym G ".D") 'th)
        left (if strong?
               (tl "always" (tl "eventually" (tl "sp" En)))
               (tl "eventually" (tl "always" (tl "sp" En))))
        fairness (list (sym "Writ.TL.timp") St left (tl "always" (tl "eventually" (tl "act" D))) 'e 0)
        Qs (tl "sp" (on-s Q))
        concl (case kind
                :leads-to (list (sym "Writ.TL.leads_to") St (tl "sp" (on-s Pk)) Qs 'e 0)
                :eventually (list (sym "Writ.TL.eventually") St Qs 'e 0)
                :infinitely-often (list (sym "Writ.TL.always") St (list (sym "Writ.TL.eventually") St Qs) 'e 0))]
    (list 'forall ['th :- Th]
          (list '=> (list (sym G ".assumptions") 'th)
                (list 'forall ['e :- (list '=> 'Nat St)]
                      (list '=> (list 'forall '[n :- Nat] (list (sym G ".Next") 'th '(e n) '(e (+ n 1))))
                            fairness concl))))))

(defn- live-theorem-form
  "G.live, by Quint's rules: the property's leads-to (◇q from ¬q ↝ q, □◇q from True ↝ q),
  :within's region by leads_to_mono, then rank_wf, its three premises split by cases on
  Step, Fair and the positions, each closed by its own obligation."
  [G ps ts fair kind within? strong?]
  (let [{:keys [St Q Pk Rk m on-s]} (forms-ctx G kind within?)
        obs (obligation-forms G ps ts fair kind within?)
        n (count obs)
        idx (into {} (map-indexed (fn [i [id]] [id i]) obs))
        ob #(proj 'has (idx %) n)
        Qs (on-s Q) Rs (on-s Rk) Ps (on-s Pk) ms (on-s m)
        pn (into {} (map-indexed (fn [i p] [p (sym "p" i)]) ps))
        by-pos (fn [k]
                 [(list 'cases 's :with [(list 'mk 'pos 'v)
                                         (list* 'cases 'pos :with
                                                (for [p ps] [(list (pn p)) (list 'exact (list (ob [k p]) 'v 'hP 'hQ))]))])])
        fair-ts (filter #(contains? fair %) (range (count ts)))]
    (list* 'a/theorem (sym G ".live") [] (live-form G kind strong?)
           (concat
             ['(intro th has e hn hw0)]
             (when strong?
               [(list 'have 'hw (list (sym "Writ.TL.timp") St
                                      (list (sym "Writ.TL.eventually") St (list (sym "Writ.TL.always") St (list (sym "Writ.TL.sp") St (list (sym G ".En") 'th))))
                                      (list (sym "Writ.TL.always") St (list (sym "Writ.TL.eventually") St (list (sym "Writ.TL.act") St (list (sym G ".D") 'th))))
                                      'e 0)
                      := (list 'Writ.Liveness.wf_of_sf St (list (sym G ".En") 'th) (list (sym G ".D") 'th) 'e 0 'hw0))])
             (case kind
               :leads-to []
               :eventually [(list 'apply (list 'Writ.Liveness.eventually_of_leads_to_not St Qs 'e 0))]
               :infinitely-often [(list 'apply (list 'Writ.Liveness.always_eventually_of_leads_to_true St Qs 'e 0))])
             (when within?
               (concat [(list 'apply (list 'Writ.Liveness.leads_to_mono St Ps Rs Qs 'e 0))
                        '(intro s hP)]
                       [(list 'cases 's :with [(list 'mk 'pos 'v)
                                               (list* 'cases 'pos :with
                                                      (for [p ps] [(list (pn p)) (list 'exact (list (ob [:within p]) 'v 'hP))]))])]))
             [(list 'apply (list 'Writ.Liveness.rank_wf St Rs Qs ms (list (sym G ".En") 'th) (list (sym G ".D") 'th) (list (sym G ".Next") 'th)))
              ;; no step raises the rank: a step of a transition by its obligation, a stutter keeps it
              '(intro s s' hP hQ hns)
              (list 'cases 'hns :with
                    ['(inl hst)
                     (list* 'cases 'hst :with
                            (for [i (range (count ts))]
                              [(list (sym "t" i) 'v 'v' 'h) (list 'exact (list (ob [:step i]) 'v 'v' 'hP 'hQ 'h))]))]
                    ['(inr heq) '(subst heq) '(right) '(exact (And.intro hP (Nat.le_refl _)))])
              ;; a fair step that changes the state lowers it
              '(intro s s' hP hQ hd)
              '(obtain [hf hne] := hd)
              (if (seq fair-ts)
                (list* 'cases 'hf :with
                       (for [i fair-ts]
                         [(list (sym "f" i) 'v 'v' 'h) (list 'exact (list (ob [:fair i]) 'v 'v' 'hP 'hQ 'h 'hne))]))
                '(cases hf))
              ;; the fair action is enabled
              '(intro s hP hQ)]
             (by-pos :enabled)
             ['(exact hn)
              (if strong? '(exact hw) '(exact hw0))]))))

(defn system-forms
  "The declaration forms of liveness system G: positions ps (the first the first step),
  transitions ts ([{:from :to}], in order), fair the indices of the helpful fair action's
  transitions, the property's kind, within? (a region R the rank stays in), strong?
  (strong fairness)."
  [G ps ts fair kind within? strong?]
  (let [pn (into {} (map-indexed (fn [i p] [p (sym "p" i)]) ps))
        P #(sym G ".Pos." (pn %))
        Th (sym G ".Theory") St (sym G ".State")
        mk (fn [p v] (list (sym St ".mk") (P p) v))
        obs (obligation-forms G ps ts fair kind within?)
        rel (fn [nm only cname]
              (list* 'a/inductive (sym G "." nm) ['th Th] :in 'Prop :indices ['s St 's' St]
                     (for [[i {:keys [from to]}] (map-indexed vector ts) :when (only i)]
                       (list (sym cname i) '[v CljM.V] '[v' CljM.V]
                             ['h (list (sym G ".Theory." (sym "t" i)) 'th 'v 'v')]
                             :where [(mk from 'v) (mk to 'v')]))))]
    [(list* 'a/inductive (sym G ".Pos") [] (map #(list (pn %)) ps))
     (list 'a/structure St [] (list 'pos (sym G ".Pos")) '(v CljM.V))
     (list* 'a/structure Th []
            (list 'P (list '=> (sym G ".Pos") 'CljM.V 'Prop))
            (list 'Q (list '=> (sym G ".Pos") 'CljM.V 'Prop))
            (list 'R (list '=> (sym G ".Pos") 'CljM.V 'Prop))
            (list 'm (list '=> (sym G ".Pos") 'CljM.V 'Nat))
            (for [i (range (count ts))] (list (sym "t" i) '(=> CljM.V CljM.V Prop))))
     (rel "Step" (constantly true) "t")
     (rel "Fair" #(contains? fair %) "f")
     (list 'a/defn (sym G ".Next") ['th :- Th 's :- St 's' :- St] 'Prop
           (list 'Or (list (sym G ".Step") 'th 's 's') '(Eq s' s)))
     (list 'a/defn (sym G ".D") ['th :- Th 's :- St 's' :- St] 'Prop
           (list 'And (list (sym G ".Fair") 'th 's 's') '(Not (Eq s' s))))
     (list 'a/defn (sym G ".En") ['th :- Th 's :- St] 'Prop
           (list 'Exists (list 'fn ['s' :- St] (list (sym G ".D") 'th 's 's'))))
     (list 'a/defn (sym G ".assumptions") ['th :- Th] 'Prop (conj-of (map second obs)))
     (live-theorem-form G ps ts fair kind within? strong?)]))

(def allowed-axioms rch/allowed-axioms)

(defn check-live!
  "Hold theorem thm to `holds_temporal%` of system G (live-form of kind and strong?), as
  Quint holds a temporal proof to `holds_temporal% p`: its statement exactly that one, on
  the standard axioms only.  {:theorem :axioms}, or throws ex-info {::refused why}."
  [G thm kind strong?]
  (when-not (declared? thm)
    (throw (ex-info (str "no theorem " thm) {::refused :missing})))
  (let [probe (str G ".live_statement_" (name kind) (when strong? "_sf"))]
    (when-not (declared? probe)
      (rch/eval-forms! [(list 'a/defn (symbol probe) [] 'Prop (live-form G kind strong?))]))
    (when-not (= (str (rch/statement thm)) (str (:value (env/lookup (a/env) (name/from-string probe)))))
      (throw (ex-info (str thm " does not state holds_temporal% of " G "'s property") {::refused :statement}))))
  (let [axioms (vec (sort (distinct (a/collect-axioms (str thm)))))
        bad (remove allowed-axioms axioms)]
    (when (seq bad)
      (throw (ex-info (str thm " rests on " (str/join ", " bad)) {::refused :axioms :axioms (vec bad)})))
    {:theorem (str thm) :axioms axioms}))

(defn spec-system!
  "Build and check the liveness system of property pname (system-forms) and its theorem.
  Needs the model, writ.lean.reachable's library and this one installed (installs them
  but the model).  {:system G :theorem :axioms}; throws when the kernel refuses."
  [pname ps ts fair kind within? strong?]
  (rch/install-library!)
  (install-library!)
  (let [G (system-name pname [ps ts (sort fair) kind within? strong?])]
    (when-not (declared? (str G ".live"))
      (rch/eval-forms! (system-forms G ps ts (set fair) kind within? strong?)))
    (assoc (check-live! G (str G ".live") kind strong?) :system G)))
