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
  `G.State` (a position, the value passed there and the vars' map, as writ.lean.action's
  state is; a spec without vars has none, and its obligations do not read it), a theory
  whose transitions `t_i` and whose P, Q, R and rank m are left abstract, `G.Step` with a constructor per transition,
  `G.Next` a step or a stutter, `G.Fair` with a constructor per transition of the helpful
  fair action, `G.D` (a fair step that changes the state, ⟨A⟩_v) and `G.En` (ENABLED ⟨A⟩_v).
  The obligations are hypotheses of the theory (`G.assumptions`), each discharged as an
  ordinary writ law over the code (writ.spec.liveness-rank); the kernel checks that they,
  with the fairness the spec declares, make the property hold of every behaviour."
  (:require [clojure.string :as str]
            [writ.lean.config :as config]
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

(def region-rule-forms
  "The rules a rank's region needs (writ-c7d.23): Quint's `wf1_inv` takes an invariant of
  every state as a hypothesis, `□⌜inv⌝`, which Quint's `holds_by_temporal_proof` discharges
  from the invariants' own `holds%` proofs.  Here the region is two parts: T, which every
  step keeps (the type of the values at a position, so `always_inv` gives □T from the
  first state), and J, an invariant the spec establishes elsewhere, assumed as □J."
  [;; □inv from inv at the first state and a step that keeps it, given □J
   (list 'a/theorem 'Writ.Liveness.always_inv
         '[σ :- Type, inv :- (=> σ Prop), J :- (=> σ Prop), next :- (=> σ σ Prop), e :- (=> Nat σ),
           h0 :- (inv (e 0)),
           hk :- (forall [s :- σ, s' :- σ] (=> (inv s) (J s) (next s s') (inv s'))),
           hn :- (forall [n :- Nat] (next (e n) (e (+ n 1)))),
           hJ :- (forall [n :- Nat] (J (e n)))]
         '(forall [n :- Nat] (inv (e n)))
         '(intro n) '(induction n) '(exact h0) '(rename_i n ih)
         '(exact (hk (e n) (e (+ n 1)) ih (hJ n) (hn n))))
   ;; P ↝ Q from R ↝ Q, where P implies R or Q in the region
   (list 'a/theorem 'Writ.Liveness.leads_to_mono_inv
         ['σ :- 'Type 'P :- '(=> σ Prop) 'R :- '(=> σ Prop) 'Q :- '(=> σ Prop) 'inv :- '(=> σ Prop)
          'e :- '(=> Nat σ) 'i :- 'Nat
          'hi :- '(forall [n :- Nat] (inv (e n)))
          'hpr :- '(forall [s :- σ] (=> (inv s) (P s) (Or (R s) (Q s))))
          'h :- (list 'Writ.TL.leads_to 'σ (sp 'R) (sp 'Q) 'e 'i)]
         (list 'Writ.TL.leads_to 'σ (sp 'P) (sp 'Q) 'e 'i)
         (list 'unfold 'Writ.TL.leads_to 'Writ.TL.always 'Writ.TL.timp 'Writ.TL.eventually 'Writ.TL.sp 'at 'h)
         leads-unfold
         '(intro k hp)
         '(have hor (Or (R (e (+ i k))) (Q (e (+ i k)))) := (hpr (e (+ i k)) (hi (+ i k)) hp))
         '(cases hor)
         '(rename_i hr) '(exact (h k hr))
         '(rename_i hq) '(refine' (Exists.intro 0 _)) '(exact hq))
   ;; rank_wf with wf1_inv's invariant: each premise may assume inv before and after the step
   (list 'a/theorem 'Writ.Liveness.rank_wf_inv
         '[σ :- Type, P :- (=> σ Prop), Q :- (=> σ Prop), m :- (=> σ Nat), E :- (=> σ Prop),
           D :- (=> σ σ Prop), next :- (=> σ σ Prop), inv :- (=> σ Prop),
           hstep :- (forall [s :- σ, s' :- σ] (=> (inv s) (P s) (Not (Q s)) (next s s') (inv s')
                                                  (Or (Q s') (And (P s') (<= (m s') (m s)))))),
           hfair :- (forall [s :- σ, s' :- σ] (=> (inv s) (P s) (Not (Q s)) (D s s') (inv s')
                                                  (Or (Q s') (And (P s') (< (m s') (m s)))))),
           hen :- (forall [s :- σ] (=> (inv s) (P s) (Not (Q s)) (E s))),
           e :- (=> Nat σ), i :- Nat,
           hn :- (forall [n :- Nat] (next (e n) (e (+ n 1)))),
           hi :- (forall [n :- Nat] (inv (e n))),
           hw :- (Writ.TL.timp σ (Writ.TL.eventually σ (Writ.TL.always σ (Writ.TL.sp σ E)))
                               (Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.act σ D))) e i)]
         (list 'Writ.TL.leads_to 'σ (sp 'P) (sp 'Q) 'e 'i)
         '(apply (Writ.Liveness.leads_to_by_rank σ P Q m e i))
         '(intro k)
         '(apply (Writ.Liveness.wf1_inv σ (fn [s :- σ] (And (P s) (And (Not (Q s)) (= (m s) k))))
                                         (fn [s :- σ] (Or (Q s) (And (P s) (< (m s) k))))
                                         E inv D next))
         '(intro s s' hp hiv hns hiv2)
         '(obtain [hP [hQ hm]] := hp)
         '(have hor (Or (Q s') (And (P s') (<= (m s') (m s)))) := (hstep s s' hiv hP hQ hns hiv2))
         '(cases hor)
         '(rename_i hq) '(right) '(left) '(exact hq)
         '(rename_i hr) '(obtain [hP2 hle] := hr)
         '(by_cases hQ2 :- (Q s'))
         '(right) '(left) '(exact hQ2)
         '(have hor2 (Or (< (m s') k) (>= (m s') k)) := (Nat.lt_or_ge (m s') k))
         '(cases hor2) '(rename_i hlt)
         '(right) '(right) '(exact (And.intro hP2 hlt))
         '(rename_i hge) '(left) '(refine' (And.intro hP2 (And.intro hQ2 _))) '(omega)
         '(intro s s' hd hp hiv hns hiv2)
         '(obtain [hP [hQ hm]] := hp)
         '(have hor (Or (Q s') (And (P s') (< (m s') (m s)))) := (hfair s s' hiv hP hQ hd hiv2))
         '(cases hor)
         '(rename_i hq) '(left) '(exact hq)
         '(rename_i hr) '(obtain [hP2 hlt] := hr)
         '(right) '(refine' (And.intro hP2 _)) '(omega)
         '(intro s hp hiv)
         '(obtain [hP [hQ hm]] := hp)
         '(exact (hen s hiv hP hQ))
         '(exact hn)
         '(exact hi)
         '(exact hw))])

(def ^:private wf-at
  (fn [E D e]
    (list 'Writ.TL.timp 'σ (list 'Writ.TL.eventually 'σ (list 'Writ.TL.always 'σ (list 'Writ.TL.sp 'σ E)))
          (list 'Writ.TL.always 'σ (list 'Writ.TL.eventually 'σ (list 'Writ.TL.act 'σ D))) e 0)))

(def ^:private sf-at
  (fn [E D e i]
    (list 'Writ.TL.timp 'σ (list 'Writ.TL.always 'σ (list 'Writ.TL.eventually 'σ (list 'Writ.TL.sp 'σ E)))
          (list 'Writ.TL.always 'σ (list 'Writ.TL.eventually 'σ (list 'Writ.TL.act 'σ D))) e i)))

(def ^:private fair-unfold '(unfold Writ.TL.timp Writ.TL.eventually Writ.TL.always Writ.TL.sp Writ.TL.act))

(def suffix-rule-forms
  "A behaviour's suffix from position j: its fairness, and ◇q, □◇q of it carried back."
  [;; WF of the behaviour from 0 gives WF of its suffix from j
   (list 'a/theorem 'Writ.Liveness.wf_from
         ['σ :- 'Type 'E :- '(=> σ Prop) 'D :- '(=> σ σ Prop) 'e :- '(=> Nat σ) 'j :- 'Nat
          'hw :- (wf-at 'E 'D 'e)]
         (wf-at 'E 'D '(fn [n :- Nat] (e (+ j n))))
         (concat fair-unfold '(at hw)) fair-unfold
         '(intro hea j2)
         '(obtain [k2 hk2] := hea)
         '(have hE (Exists (fn [k3 :- Nat] (forall [l :- Nat] (E (e (+ (+ 0 k3) l)))))))
         '(refine' (Exists.intro (+ j k2) _)) '(intro l)
         '(have heq (= (+ (+ 0 (+ j k2)) l) (+ j (+ (+ 0 k2) l)))) '(omega)
         '(rw [heq]) '(exact (hk2 l))
         '(obtain [l hl] := (hw hE (+ j j2)))
         '(refine' (Exists.intro l _))
         '(have heq (= (+ (+ 0 (+ j j2)) l) (+ j (+ (+ 0 j2) l)))) '(omega)
         '(rw [heq] at hl) '(exact hl))
   ;; SF of the behaviour from 0 gives SF of its suffix from j
   (list 'a/theorem 'Writ.Liveness.sf_from
         ['σ :- 'Type 'E :- '(=> σ Prop) 'D :- '(=> σ σ Prop) 'e :- '(=> Nat σ) 'j :- 'Nat
          'hs :- (sf-at 'E 'D 'e 0)]
         (sf-at 'E 'D '(fn [n :- Nat] (e (+ j n))) 0)
         (concat fair-unfold '(at hs)) fair-unfold
         '(intro hae j2)
         '(have hE (forall [j3 :- Nat] (Exists (fn [l :- Nat] (E (e (+ (+ 0 j3) l)))))))
         '(intro j3) '(obtain [l hl] := (hae j3))
         '(refine' (Exists.intro (+ j l) _))
         '(have heq (= (+ (+ 0 j3) (+ j l)) (+ j (+ (+ 0 j3) l)))) '(omega)
         '(rw [heq]) '(exact hl)
         '(obtain [l hl] := (hs hE (+ j j2)))
         '(refine' (Exists.intro l _))
         '(have heq (= (+ (+ 0 (+ j j2)) l) (+ j (+ (+ 0 j2) l)))) '(omega)
         '(rw [heq] at hl) '(exact hl))
   ;; a predicate that every step keeps holds from j on once it holds at j
   (list 'a/theorem 'Writ.Liveness.always_from
         '[σ :- Type, O :- (=> σ Prop), next :- (=> σ σ Prop), e :- (=> Nat σ), j :- Nat,
           hn :- (forall [n :- Nat] (next (e n) (e (+ n 1)))),
           hk :- (forall [s :- σ, s' :- σ] (=> (O s) (next s s') (O s'))),
           hj :- (O (e j))]
         '(forall [n :- Nat] (O (e (+ j n))))
         '(intro n) '(induction n) '(exact hj) '(rename_i n ih)
         '(exact (hk _ _ ih (hn _))))
   (list 'a/theorem 'Writ.Action.eventually_of_suffix
         '[σ :- Type, q :- (=> σ Prop), e :- (=> Nat σ), k0 :- Nat,
           h :- (Writ.TL.eventually σ (Writ.TL.sp σ q) (fn [n :- Nat] (e (+ k0 n))) 0)]
         '(Writ.TL.eventually σ (Writ.TL.sp σ q) e 0)
         '(unfold Writ.TL.eventually Writ.TL.sp at h)
         '(unfold Writ.TL.eventually Writ.TL.sp)
         '(obtain [l hl] := h)
         '(refine' (Exists.intro (+ k0 l) _))
         '(have heq (= (+ 0 (+ k0 l)) (+ k0 (+ 0 l)))) '(omega)
         '(rw [heq]) '(exact hl))
   (list 'a/theorem 'Writ.Action.always_eventually_of_suffix
         '[σ :- Type, q :- (=> σ Prop), e :- (=> Nat σ), k0 :- Nat,
           h :- (Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.sp σ q)) (fn [n :- Nat] (e (+ k0 n))) 0)]
         '(Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.sp σ q)) e 0)
         '(unfold Writ.TL.always Writ.TL.eventually Writ.TL.sp at h)
         '(unfold Writ.TL.always Writ.TL.eventually Writ.TL.sp)
         '(intro k)
         '(obtain [l hl] := (h k))
         '(refine' (Exists.intro (+ k0 l) _))
         '(have heq (= (+ (+ 0 k) (+ k0 l)) (+ k0 (+ (+ 0 k) l)))) '(omega)
         '(rw [heq]) '(exact hl))
   ;; P ↝ Q from P ↝ Q of each suffix that starts in O, every step keeping O, where P
   ;; implies Q outside O
   (list 'a/theorem 'Writ.Liveness.leads_to_of_suffixes
         ['σ :- 'Type 'P :- '(=> σ Prop) 'Q :- '(=> σ Prop) 'O :- '(=> σ Prop) 'inv :- '(=> σ Prop) 'e :- '(=> Nat σ)
          'hi :- '(forall [n :- Nat] (inv (e n)))
          'hout :- '(forall [s :- σ] (=> (inv s) (Not (O s)) (P s) (Q s)))
          'hsuf :- (list 'forall '[j :- Nat] (list '=> '(O (e j)) (list 'Writ.TL.leads_to 'σ (sp 'P) (sp 'Q) '(fn [n :- Nat] (e (+ j n))) 0)))]
         (list 'Writ.TL.leads_to 'σ (sp 'P) (sp 'Q) 'e 0)
         leads-unfold
         '(intro k hp)
         '(by_cases ho :- (O (e (+ 0 k))))
         '(have h (Writ.TL.leads_to σ (Writ.TL.sp σ P) (Writ.TL.sp σ Q) (fn [n :- Nat] (e (+ (+ 0 k) n))) 0) := (hsuf (+ 0 k) ho))
         '(unfold Writ.TL.leads_to Writ.TL.always Writ.TL.timp Writ.TL.eventually Writ.TL.sp at h)
         '(have hp0 (P (e (+ (+ 0 k) (+ 0 0))))) '(exact hp)
         '(obtain [l hl] := (h 0 hp0))
         '(refine' (Exists.intro l _))
         '(have heq (= (+ (+ 0 k) (+ (+ 0 0) l)) (+ (+ 0 k) l))) '(omega)
         '(have hl2 (Q (e (+ (+ 0 k) (+ (+ 0 0) l)))) := hl)
         '(rw [heq] at hl2) '(exact hl2)
         '(refine' (Exists.intro 0 _)) '(exact (hout _ (hi _) ho hp)))])

(def sf-rule-forms
  "Strong fairness's rule, SF1, ported from Lentil (Lentil/Rules/SF.lean, Apache-2.0,
  verse-lab), and the rank arguments writ composes it with."
  [;; SF1 with an invariant: p ↝ q where a's step from p reaches q and □p gives ◇(ENABLED a ∨ q)
   (list 'a/theorem 'Writ.Liveness.sf1_inv
         (into '[σ :- Type, p :- (=> σ Prop), q :- (=> σ Prop), E :- (=> σ Prop), inv :- (=> σ Prop),
                 D :- (=> σ σ Prop), next :- (=> σ σ Prop),
                 h1 :- (forall [s :- σ, s' :- σ] (=> (p s) (inv s) (next s s') (inv s') (Or (p s') (q s')))),
                 h2 :- (forall [s :- σ, s' :- σ] (=> (D s s') (p s) (inv s) (next s s') (inv s') (q s'))),
                 e :- (=> Nat σ), i :- Nat,
                 h3 :- (forall [k :- Nat] (=> (forall [l :- Nat] (p (e (+ (+ i k) l))))
                                              (Exists (fn [l :- Nat] (Or (E (e (+ (+ i k) l))) (q (e (+ (+ i k) l)))))))),
                 hn :- (forall [n :- Nat] (next (e n) (e (+ n 1)))),
                 hi :- (forall [n :- Nat] (inv (e n)))]
               ['hs :- (sf-at 'E 'D 'e 'i)])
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
         ;; so a is enabled again and again
         '(unfold Writ.TL.timp Writ.TL.eventually Writ.TL.always Writ.TL.sp Writ.TL.act at hs)
         '(have hE (forall [j :- Nat] (Exists (fn [l :- Nat] (E (e (+ (+ i j) l)))))))
         '(intro j)
         '(have hpj (forall [l :- Nat] (p (e (+ (+ i (+ k j)) l)))))
         '(intro l) '(have heq (= (+ (+ i (+ k j)) l) (+ (+ i k) (+ j l)))) '(omega)
         '(rw [heq]) '(exact (hpl (+ j l)))
         '(obtain [l hl] := (h3 (+ k j) hpj))
         '(cases hl)
         '(rename_i he) '(refine' (Exists.intro (+ k l) _))
         '(have heq (= (+ (+ i j) (+ k l)) (+ (+ i (+ k j)) l))) '(omega)
         '(rw [heq]) '(exact he)
         '(rename_i hql)
         '(have heq (= (+ (+ i (+ k j)) l) (+ (+ i k) (+ j l)))) '(omega)
         '(rw [heq] at hql) '(exact (False.elim (hq2 (+ j l) hql)))
         ;; so strong fairness gives a step of a, which reaches q
         '(obtain [j hj] := (hs hE k))
         '(exact (hq2 (+ j 1) (h2 (e (+ (+ i k) j)) (e (+ (+ (+ i k) j) 1)) hj (hpl j) (hi (+ (+ i k) j))
                                  (hn (+ (+ i k) j)) (hi (+ (+ (+ i k) j) 1))))))
   ;; rank_wf_inv under strong fairness, by sf1_inv: a's enabling need only recur while R ∧ ¬Q
   (list 'a/theorem 'Writ.Liveness.rank_sf_inv
         (into '[σ :- Type, P :- (=> σ Prop), Q :- (=> σ Prop), m :- (=> σ Nat), E :- (=> σ Prop),
                 D :- (=> σ σ Prop), next :- (=> σ σ Prop), inv :- (=> σ Prop),
                 hstep :- (forall [s :- σ, s' :- σ] (=> (inv s) (P s) (Not (Q s)) (next s s') (inv s')
                                                        (Or (Q s') (And (P s') (<= (m s') (m s)))))),
                 hfair :- (forall [s :- σ, s' :- σ] (=> (inv s) (P s) (Not (Q s)) (D s s') (inv s')
                                                        (Or (Q s') (And (P s') (< (m s') (m s)))))),
                 e :- (=> Nat σ),
                 hen :- (forall [k :- Nat] (=> (forall [l :- Nat] (And (P (e (+ (+ 0 k) l))) (Not (Q (e (+ (+ 0 k) l))))))
                                               (Exists (fn [l :- Nat] (Or (E (e (+ (+ 0 k) l))) (Q (e (+ (+ 0 k) l)))))))),
                 hn :- (forall [n :- Nat] (next (e n) (e (+ n 1)))),
                 hi :- (forall [n :- Nat] (inv (e n)))]
               ['hs :- (sf-at 'E 'D 'e 0)])
         (list 'Writ.TL.leads_to 'σ (sp 'P) (sp 'Q) 'e 0)
         '(apply (Writ.Liveness.leads_to_by_rank σ P Q m e 0))
         '(intro k)
         '(apply (Writ.Liveness.sf1_inv σ (fn [s :- σ] (And (P s) (And (Not (Q s)) (= (m s) k))))
                                        (fn [s :- σ] (Or (Q s) (And (P s) (< (m s) k))))
                                        E inv D next))
         '(intro s s' hp hiv hns hiv2)
         '(obtain [hP [hQ hm]] := hp)
         '(have hor (Or (Q s') (And (P s') (<= (m s') (m s)))) := (hstep s s' hiv hP hQ hns hiv2))
         '(cases hor)
         '(rename_i hq) '(right) '(left) '(exact hq)
         '(rename_i hr) '(obtain [hP2 hle] := hr)
         '(by_cases hQ2 :- (Q s'))
         '(right) '(left) '(exact hQ2)
         '(have hor2 (Or (< (m s') k) (>= (m s') k)) := (Nat.lt_or_ge (m s') k))
         '(cases hor2) '(rename_i hlt)
         '(right) '(right) '(exact (And.intro hP2 hlt))
         '(rename_i hge) '(left) '(refine' (And.intro hP2 (And.intro hQ2 _))) '(omega)
         '(intro s s' hd hp hiv hns hiv2)
         '(obtain [hP [hQ hm]] := hp)
         '(have hor (Or (Q s') (And (P s') (< (m s') (m s)))) := (hfair s s' hiv hP hQ hd hiv2))
         '(cases hor)
         '(rename_i hq) '(left) '(exact hq)
         '(rename_i hr) '(obtain [hP2 hlt] := hr)
         '(right) '(refine' (And.intro hP2 _)) '(omega)
         ;; □(P ∧ ¬Q ∧ m = k) gives □(P ∧ ¬Q), so ◇(ENABLED a ∨ Q)
         '(intro k2 hpk)
         '(have hu (forall [l :- Nat] (And (P (e (+ (+ 0 k2) l))) (Not (Q (e (+ (+ 0 k2) l)))))))
         '(intro l) '(exact (And.intro (And.left (hpk l)) (And.left (And.right (hpk l)))))
         '(obtain [l hl] := (hen k2 hu))
         '(refine' (Exists.intro l _))
         '(cases hl) '(rename_i he) '(left) '(exact he)
         '(rename_i hq) '(right) '(left) '(exact hq)
         '(exact hn) '(exact hi) '(exact hs))
   ;; no infinite descent: a rank no step raises and a weakly fair, always enabled step lowers
   (list 'a/theorem 'Writ.Liveness.rank_down
         '[σ :- Type, m :- (=> σ Nat), E :- (=> σ Prop), D :- (=> σ σ Prop), next :- (=> σ σ Prop), inv :- (=> σ Prop),
           hstep :- (forall [s :- σ, s' :- σ] (=> (inv s) (next s s') (inv s') (<= (m s') (m s)))),
           hfair :- (forall [s :- σ, s' :- σ] (=> (inv s) (D s s') (inv s') (< (m s') (m s)))),
           hen :- (forall [s :- σ] (=> (inv s) (E s))),
           e :- (=> Nat σ),
           hn :- (forall [n :- Nat] (next (e n) (e (+ n 1)))),
           hi :- (forall [n :- Nat] (inv (e n))),
           hw :- (Writ.TL.timp σ (Writ.TL.eventually σ (Writ.TL.always σ (Writ.TL.sp σ E)))
                               (Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.act σ D))) e 0)]
         'False
         '(unfold Writ.TL.timp Writ.TL.eventually Writ.TL.always Writ.TL.sp Writ.TL.act at hw)
         '(have hE (Exists (fn [k2 :- Nat] (forall [l :- Nat] (E (e (+ (+ 0 k2) l)))))))
         '(refine' (Exists.intro 0 _)) '(intro l) '(exact (hen _ (hi _)))
         '(have mono (forall [j :- Nat, l :- Nat] (<= (m (e (+ j l))) (m (e j)))))
         '(intro j l) '(induction l) '(exact (Nat.le_refl _)) '(rename_i l ih)
         '(have hle (<= (m (e (+ (+ j l) 1))) (m (e (+ j l)))) := (hstep (e (+ j l)) (e (+ (+ j l) 1)) (hi _) (hn _) (hi _)))
         '(exact (Nat.le_trans hle ih))
         '(have aux (forall [n :- Nat, j :- Nat] (=> (< (m (e j)) n) False)))
         '(intro n) '(induction n) '(intro j h) '(omega) '(rename_i n ih) '(intro j h)
         '(obtain [l hl] := (hw hE j))
         '(have heq (= (+ (+ 0 j) l) (+ j l))) '(omega)
         '(rw [heq] at hl)
         '(have hlt (< (m (e (+ (+ j l) 1))) (m (e (+ j l)))) := (hfair (e (+ j l)) (e (+ (+ j l) 1)) (hi _) hl (hi _)))
         '(have hm (<= (m (e (+ j l))) (m (e j))) := (mono j l))
         '(apply (ih (+ (+ j l) 1)))
         '(omega)
         '(exact (aux (+ (m (e 0)) 1) 0 (Nat.lt_succ_self _))))
   ;; SF1's third premise from a second rank l: while R ∧ ¬Q holds, no step raises l, a
   ;; weakly fair W step lowers it, W is enabled where l > 0, and a is where l = 0
   (list 'a/theorem 'Writ.Liveness.enabled_by_rank
         '[σ :- Type, R :- (=> σ Prop), Q :- (=> σ Prop), E :- (=> σ Prop), l :- (=> σ Nat),
           Ew :- (=> σ Prop), Dw :- (=> σ σ Prop), next :- (=> σ σ Prop), inv :- (=> σ Prop),
           hl1 :- (forall [s :- σ, s' :- σ] (=> (inv s) (R s) (Not (Q s)) (Not (= (l s) 0)) (next s s') (inv s') (R s') (Not (Q s'))
                                                (<= (l s') (l s)))),
           hl2 :- (forall [s :- σ, s' :- σ] (=> (inv s) (R s) (Not (Q s)) (Not (= (l s) 0)) (Dw s s') (inv s') (R s') (Not (Q s'))
                                                (< (l s') (l s)))),
           hl3 :- (forall [s :- σ] (=> (inv s) (R s) (Not (Q s)) (Not (= (l s) 0)) (Ew s))),
           hl0 :- (forall [s :- σ] (=> (inv s) (R s) (Not (Q s)) (= (l s) 0) (E s))),
           e :- (=> Nat σ),
           hn :- (forall [n :- Nat] (next (e n) (e (+ n 1)))),
           hi :- (forall [n :- Nat] (inv (e n))),
           hw :- (Writ.TL.timp σ (Writ.TL.eventually σ (Writ.TL.always σ (Writ.TL.sp σ Ew)))
                               (Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.act σ Dw))) e 0)]
         '(forall [k :- Nat] (=> (forall [j :- Nat] (And (R (e (+ (+ 0 k) j))) (Not (Q (e (+ (+ 0 k) j))))))
                                 (Exists (fn [j :- Nat] (Or (E (e (+ (+ 0 k) j))) (Q (e (+ (+ 0 k) j))))))))
         '(intro k hU)
         '(apply Classical.byContradiction) '(intro hno)
         '(have hne (forall [j :- Nat] (Not (= (l (e (+ (+ 0 k) j))) 0))))
         '(intro j h0) '(apply hno) '(refine' (Exists.intro j _)) '(left)
         '(exact (hl0 _ (hi _) (And.left (hU j)) (And.right (hU j)) h0))
         '(refine' (Writ.Liveness.rank_down σ l Ew Dw next
                    (fn [s :- σ] (And (inv s) (And (R s) (And (Not (Q s)) (Not (= (l s) 0))))))
                    _ _ _ (fn [n :- Nat] (e (+ (+ 0 k) n))) _ _ _))
         '(intro s s' h hns h2)
         '(obtain [hi1 [hR [hQ hm]]] := h) '(obtain [hi2 [hR2 [hQ2 hm2]]] := h2)
         '(exact (hl1 s s' hi1 hR hQ hm hns hi2 hR2 hQ2))
         '(intro s s' h hd h2)
         '(obtain [hi1 [hR [hQ hm]]] := h) '(obtain [hi2 [hR2 [hQ2 hm2]]] := h2)
         '(exact (hl2 s s' hi1 hR hQ hm hd hi2 hR2 hQ2))
         '(intro s h)
         '(obtain [hi1 [hR [hQ hm]]] := h)
         '(exact (hl3 s hi1 hR hQ hm))
         '(intro n) '(exact (hn (+ (+ 0 k) n)))
         '(intro n) '(exact (And.intro (hi _) (And.intro (And.left (hU n)) (And.intro (And.right (hU n)) (hne n)))))
         '(exact (Writ.Liveness.wf_from σ Ew Dw e (+ 0 k) hw)))])

(def entry-rule-forms
  "The way out of the positions no transition enters, under the fairness of the step that
  leaves them (writ-c7d.58): WF1 with p the entry and q the rest."
  [(list 'a/theorem 'Writ.Liveness.entry_left
         '[σ :- Type, O :- (=> σ Prop), E :- (=> σ Prop), D :- (=> σ σ Prop), next :- (=> σ σ Prop), inv :- (=> σ Prop),
           e :- (=> Nat σ),
           hn :- (forall [n :- Nat] (next (e n) (e (+ n 1)))),
           hi :- (forall [n :- Nat] (inv (e n))),
           hd :- (forall [s :- σ, s' :- σ] (=> (D s s') (O s'))),
           hen :- (forall [s :- σ] (=> (inv s) (Not (O s)) (E s))),
           hw :- (Writ.TL.timp σ (Writ.TL.eventually σ (Writ.TL.always σ (Writ.TL.sp σ E)))
                               (Writ.TL.always σ (Writ.TL.eventually σ (Writ.TL.act σ D))) e 0)]
         '(Exists (fn [k0 :- Nat] (O (e k0))))
         '(have hl (Writ.TL.leads_to σ (Writ.TL.sp σ (fn [s :- σ] (Not (O s)))) (Writ.TL.sp σ O) e 0))
         '(apply (Writ.Liveness.wf1_inv σ (fn [s :- σ] (Not (O s))) O E inv D next))
         '(intro s s' hp hiv hns hiv2) '(by_cases ho :- (O s')) '(right) '(exact ho) '(left) '(exact ho)
         '(intro s s' hds hp hiv hns hiv2) '(exact (hd s s' hds))
         '(intro s hp hiv) '(exact (hen s hiv hp))
         '(exact hn) '(exact hi) '(exact hw)
         '(have hev (Writ.TL.eventually σ (Writ.TL.sp σ O) e 0) := (Writ.Liveness.eventually_of_leads_to_not σ O e 0 hl))
         '(unfold Writ.TL.eventually Writ.TL.sp at hev)
         '(obtain [k hk] := hev)
         '(refine' (Exists.intro (+ 0 k) _)) '(exact hk))])

(def library-forms (-> operator-forms (into rule-forms) (into region-rule-forms)
                       (into suffix-rule-forms) (into sf-rule-forms) (into entry-rule-forms)))

(defn- declared? [n] (some? (env/lookup (a/env) (name/from-string (str n)))))

(defn install-library!
  "Admit the operators and rules on the current env.  Idempotent."
  []
  (locking #'install-library!
    (when-not (declared? "Writ.Liveness.entry_left")
      (rch/eval-forms! (remove #(declared? (second %)) library-forms))))
  :installed)

;; ── A behaviour spec's fair system and its liveness theorem ──────────────────────────────

(defn- sym [& parts] (symbol (apply str parts)))

(defn system-name
  "A Lean name for the liveness system of property `pname` whose shape is `shape`."
  [pname shape]
  (str "WritLive." (str/replace (str pname) #"[^A-Za-z0-9_]" "_") "_" (Integer/toHexString (bit-and (hash shape) 0x7fffffff))))

(defn conj-of [props]
  (case (count props)
    0 'True
    1 (first props)
    (reduce (fn [acc p] (list 'And p acc)) (last props) (reverse (butlast props)))))

(defn proj [h i n]
  (let [inner (nth (iterate #(list 'And.right %) h) i)]
    (if (< i (dec n)) (list 'And.left inner) inner)))

;; The region (writ-c7d.23).  Each obligation assumes the state is in the region, before
;; and after a step, as Quint's wf1_inv lets it: T, the values a position's type allows,
;; which the keep obligations show every step keeps, so it holds of the first state on
;; (always_inv); and J, invariants the spec establishes by their own proofs, assumed of
;; every state (Quint's □⌜inv⌝, from holds%).  writ reads T as the position's type and J
;; as the conjunction of the invariants :invariant names (True for none).

(defn forms-ctx
  "The names and the predicate forms of system G of kind (:leads-to, :eventually,
  :infinitely-often), within? whether a region R is given."
  [G kind within?]
  (let [Th (sym G ".Theory") St (sym G ".State")
        f (fn [field] (fn [p v st] (list (sym G ".Theory." field) 'th p v st)))
        Q (f "Q")
        Pk (case kind
             :leads-to (f "P")
             :eventually (fn [p v st] (list 'Not (Q p v st)))
             :infinitely-often (fn [_ _ _] 'True))
        Rk (if within? (f "R") Pk)
        on-s (fn [g] (list 'fn ['s :- St] (g (list (sym St ".pos") 's) (list (sym St ".v") 's) (list (sym St ".st") 's))))]
    {:Th Th :St St :Q Q :Pk Pk :Rk Rk :m (f "m") :T (f "T") :J (f "J") :on-s on-s}))

(defn pos-names [ps] (into {} (map-indexed (fn [i p] [p (sym "p" i)]) ps)))

(defn fair-hyp
  "WF_v (or SF_v, when strong?) of the fair action whose ENABLED and step are En and D, over
  execution e from 0."
  [St En D strong?]
  (let [tl (fn [op & args] (list* (sym "Writ.TL." op) St args))]
    (list (sym "Writ.TL.timp") St
          (if strong? (tl "always" (tl "eventually" (tl "sp" En))) (tl "eventually" (tl "always" (tl "sp" En))))
          (tl "always" (tl "eventually" (tl "act" D))) 'e 0)))

(defn obligation-forms
  "The obligations of system G, in order, each [id form], every one assuming the state is
  in the region (T and J at it): per position a, :within's `W_a` (P implies R or Q); per
  transition i, `K_i` (the step keeps T), `O1_i` (no step from R ∧ ¬Q raises the rank or
  leaves R without reaching Q, assuming the region after it) and, for a fair one, `O2_i` (a
  fair step that changes the state lowers it or reaches Q); per position, `O3_a` (from R ∧
  ¬Q the fair action is enabled, ENABLED ⟨A⟩_v).

  opts: :entry, positions no transition enters (writ-c7d.58), which O1, O2, O3 and W skip:
  for ◇ and □◇, `E_a` there (the entry action, :fair0, is enabled); for a leads-to, `X_a`
  (P implies Q there).  :lead {:fair}, SF1's second rank l (writ-c7d.25): per transition
  from R ∧ ¬Q with l > 0 into R ∧ ¬Q, `L1_i` (l rises not) and for one of the lead action
  `L2_i` (a step that changes the state lowers it); `L3_a` (the lead action is enabled
  where l > 0); and O3_a only where l = 0."
  [G ps ts fair kind within? & [opts]]
  (let [{:keys [St Q Pk Rk m T J]} (forms-ctx G kind within?)
        {:keys [lead fair0]} opts
        entry (set (:entry opts))
        inner? #(not (contains? entry %))
        pn (pos-names ps)
        P #(sym G ".Pos." (pn %))
        mk (fn [p v st] (list (sym St ".mk") (P p) v st))
        t-of (fn [i] (list (sym G ".Theory." (sym "t" i)) 'th 'v 'st 'v' 'st'))
        l (fn [p v st] (list (sym G ".Theory.l") 'th p v st))
        zero (fn [p v st] (list 'Eq (l p v st) 0))
        one '[v :- CljM.V, st :- CljM.V]
        two '[v :- CljM.V, st :- CljM.V, v' :- CljM.V, st' :- CljM.V]
        region (fn [p v st] [(T (P p) v st) (J (P p) v st)])
        open (fn [p v st] [(Rk (P p) v st) (list 'Not (Q (P p) v st))])]
    (vec (concat
           (when within?
             (for [p ps :when (inner? p)]
               [[:within p] (list 'forall one
                                  (list '=> (T (P p) 'v 'st) (J (P p) 'v 'st) (Pk (P p) 'v 'st)
                                        (list 'Or (Rk (P p) 'v 'st) (Q (P p) 'v 'st))))]))
           (when (= :leads-to kind)
             (for [p ps :when (not (inner? p))]
               [[:entry p] (list 'forall one (list '=> (T (P p) 'v 'st) (J (P p) 'v 'st) (Pk (P p) 'v 'st) (Q (P p) 'v 'st)))]))
           (for [[i {:keys [from to]}] (map-indexed vector ts)]
             [[:keep i] (list 'forall two
                              (list '=> (T (P from) 'v 'st) (J (P from) 'v 'st) (t-of i) (T (P to) 'v' 'st')))])
           (for [[i {:keys [from to]}] (map-indexed vector ts)
                 :when (inner? from)
                 [k ok] (cons [:step true] (when (contains? fair i) [[:fair true]]))
                 :when ok]
             [[k i]
              (list 'forall two
                    (concat (list '=> (T (P from) 'v 'st) (J (P from) 'v 'st) (Rk (P from) 'v 'st) (list 'Not (Q (P from) 'v 'st)) (t-of i))
                            (when (= k :fair) [(list 'Not (list 'Eq (mk to 'v' 'st') (mk from 'v 'st)))])
                            [(T (P to) 'v' 'st') (J (P to) 'v' 'st')
                             (list 'Or (Q (P to) 'v' 'st')
                                   (list 'And (Rk (P to) 'v' 'st')
                                         (list (if (= k :fair) '< '<=) (m (P to) 'v' 'st') (m (P from) 'v 'st))))]))])
           (when lead
             (concat
               (for [[i {:keys [from to]}] (map-indexed vector ts)
                     :when (inner? from)
                     k (if (contains? (set (:fair lead)) i) [:lead-step :lead-fair] [:lead-step])]
                 [[k i]
                  (list 'forall two
                        (concat (list '=>) (region from 'v 'st) (open from 'v 'st)
                                [(list 'Not (zero (P from) 'v 'st)) (t-of i)]
                                (when (= k :lead-fair) [(list 'Not (list 'Eq (mk to 'v' 'st') (mk from 'v 'st)))])
                                (region to 'v' 'st') (open to 'v' 'st')
                                [(list (if (= k :lead-fair) '< '<=) (l (P to) 'v' 'st') (l (P from) 'v 'st))]))])
               (for [p ps :when (inner? p)]
                 [[:lead-enabled p]
                  (list 'forall one (concat (list '=>) (region p 'v 'st) (open p 'v 'st)
                                            [(list 'Not (zero (P p) 'v 'st)) (list (sym G ".EnL") 'th (mk p 'v 'st))]))])))
           (for [p ps :when (inner? p)]
             [[:enabled p]
              (list 'forall one
                    (concat (list '=>) (region p 'v 'st) (open p 'v 'st)
                            (when lead [(zero (P p) 'v 'st)])
                            [(list (sym G ".En") 'th (mk p 'v 'st))]))])
           (when (seq fair0)
             (for [p ps :when (not (inner? p))]
               [[:entry-enabled p]
                (list 'forall one (list '=> (T (P p) 'v 'st) (J (P p) 'v 'st) (list (sym G ".En0") 'th (mk p 'v 'st))))]))))))

(defn live-form
  "The statement `holds_temporal%` of system G: under every theory that meets G's
  obligations, every behaviour of G's Next (a step or a stutter) that starts in T, keeps J
  throughout and is fair to its fair action (weakly, or strongly when strong?) meets the
  property from its first state.  With opts' :lead, fair to SF1's lead action too, and
  with :fair0, to the action that leaves the entry positions."
  [G kind strong? & [opts]]
  (let [{:keys [Th St Q Pk T J on-s]} (forms-ctx G kind false)
        {:keys [lead fair0 strong0?]} opts
        tl (fn [op & args] (list* (sym "Writ.TL." op) St args))
        en (fn [x] (list (sym G ".En" x) 'th)) d (fn [x] (list (sym G ".D" x) 'th))
        Qs (tl "sp" (on-s Q))
        concl (case kind
                :leads-to (list (sym "Writ.TL.leads_to") St (tl "sp" (on-s Pk)) Qs 'e 0)
                :eventually (list (sym "Writ.TL.eventually") St Qs 'e 0)
                :infinitely-often (list (sym "Writ.TL.always") St (list (sym "Writ.TL.eventually") St Qs) 'e 0))]
    (list 'forall ['th :- Th]
          (list '=> (list (sym G ".assumptions") 'th)
                (list 'forall ['e :- (list '=> 'Nat St)]
                      (concat (list '=> (list 'forall '[n :- Nat] (list (sym G ".Next") 'th '(e n) '(e (+ n 1))))
                                    (list (on-s T) '(e 0))
                                    (list 'forall '[n :- Nat] (list (on-s J) '(e n)))
                                    (fair-hyp St (en "") (d "") strong?))
                              (when lead [(fair-hyp St (en "L") (d "L") (:strong? lead))])
                              (when (seq fair0) [(fair-hyp St (en "0") (d "0") strong0?)])
                              [concl]))))))

(defn by-position
  "Tactics closing a goal over a state s by cases on its position, at p by (exact (f p))."
  [ps f]
  (let [pn (pos-names ps)]
    [(list 'cases 's :with [(list 'mk 'pos 'v 'st)
                            (list* 'cases 'pos :with (for [p ps] [(list (pn p)) (list 'exact (f p))]))])]))

(defn sf-tactics
  "SF's premise, hw0, weakened to WF's, hw, by wf_of_sf."
  [G St]
  (let [tl #(sym "Writ.TL." %)
        En (list (sym G ".En") 'th)
        D (list (sym G ".D") 'th)]
    [(list 'have 'hw (list (tl "timp") St
                           (list (tl "eventually") St (list (tl "always") St (list (tl "sp") St En)))
                           (list (tl "always") St (list (tl "eventually") St (list (tl "act") St D)))
                           'e 0)
           := (list 'Writ.Liveness.wf_of_sf St En D 'e 0 'hw0))]))

(defn weak-of
  "Fairness hypothesis h0 of the action whose ENABLED and step are En and D, as WF named h:
  by wf_of_sf when it is SF (strong?)."
  [St En D strong? h0 h]
  [(list 'have h (fair-hyp St En D false)
         := (if strong? (list 'Writ.Liveness.wf_of_sf St En D 'e 0 h0) h0))])

(def ^:private in-T '(And.left hiv))
(def ^:private in-J '(And.right hiv))
(def ^:private in-T' '(And.left hiv2))
(def ^:private in-J' '(And.right hiv2))

(defn region-names
  "How a tactic reads the region from hiv (before a step) and hiv2 (after): T, J and, with
  entry positions, Out, the state past them."
  [entry?]
  (if entry?
    {:in-T '(And.left hiv) :in-J '(And.left (And.right hiv)) :in-O '(And.right (And.right hiv))
     :in-T' '(And.left hiv2) :in-J' '(And.left (And.right hiv2))}
    {:in-T in-T :in-J in-J :in-T' in-T' :in-J' in-J'}))

(defn transition-arms
  "cases arms over relation rel's constructors (cname i) for the transitions is, each closed
  by (close i), or by False from Out when it starts at an entry position."
  [G ps ts is cname close entry {:keys [in-O]}]
  (let [pn (pos-names ps)]
    (for [i is
          :let [from (:from (nth ts i))]]
      [(list (sym cname i) 'v 'st 'v' 'st' 'h)
       (if (contains? entry from)
         (list 'exact (list 'False.elim (list (sym G ".out_" (pn from)) 'v 'st in-O)))
         (close i))])))

(defn- rank-tactics
  "rank_wf_inv's first two premises: no step raises the rank (a transition by its
  obligation, a stutter keeps it), and a fair step that changes the state lowers it."
  [G ps ts fair ob entry rn]
  (let [{:keys [in-T in-J in-T' in-J']} rn
        fair-ts (filter #(contains? fair %) (range (count ts)))]
    ['(intro s s' hiv hP hQ hns hiv2)
     (list 'cases 'hns :with
           ['(inl hst)
            (list* 'cases 'hst :with
                   (transition-arms G ps ts (range (count ts)) "t"
                                    (fn [i] (list 'exact (list (ob [:step i]) 'v 'st 'v' 'st' in-T in-J 'hP 'hQ 'h in-T' in-J')))
                                    entry rn))]
           ['(inr heq) '(subst heq) '(right) '(exact (And.intro hP (Nat.le_refl _)))])
     '(intro s s' hiv hP hQ hd hiv2)
     '(obtain [hf hne] := hd)
     (if (seq fair-ts)
       (list* 'cases 'hf :with
              (transition-arms G ps ts fair-ts "f"
                               (fn [i] (list 'exact (list (ob [:fair i]) 'v 'st 'v' 'st' in-T in-J 'hP 'hQ 'h 'hne in-T' in-J')))
                               entry rn))
       '(cases hf))]))

(defn keep-theorem-form
  "G.keep: under the obligations, a step or a stutter from a state in T and J reaches one
  in T, a transition by its keep obligation."
  [G ts ob]
  (let [{:keys [Th St T J on-s]} (forms-ctx G :leads-to false)]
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

(defn entry-forms
  "Out, the state past the entry positions (G.Inner of its position), and for each entry
  position p a theorem that no state there is past them."
  [G ps entry]
  (let [pn (pos-names ps)
        St (sym G ".State")]
    (into [(list* 'a/inductive (sym G ".Inner") [] :in 'Prop :indices ['p (sym G ".Pos")]
                  (for [p ps :when (not (contains? entry p))]
                    (list (sym "c_" (pn p)) :where [(sym G ".Pos." (pn p))])))
           (list 'a/defn (sym G ".Out") ['s :- St] 'Prop (list (sym G ".Inner") (list (sym St ".pos") 's)))]
          (for [p ps :when (contains? entry p)]
            (list 'a/theorem (sym G ".out_" (pn p)) '[v :- CljM.V, st :- CljM.V]
                  (list 'Not (list (sym G ".Out") (list (sym St ".mk") (sym G ".Pos." (pn p)) 'v 'st)))
                  '(intro h) (list 'unfold (sym G ".Out") 'at 'h) '(cases h))))))

(defn entry-tactics
  "With entry positions: hkO, every step keeps Out (no transition goes back), and for ◇ and
  □◇ (suffix?) the position k0 past them (entry_left, under the fairness of the action
  that leaves them, hwe), then hO, hi2 and hn2: Out, the region and Next over the suffix
  from k0.  For a leads-to (not suffix?), leads_to_of_suffixes: P implies Q at an entry
  position, and each suffix from a position past them is the rank's."
  [G ps ts kind ob {:keys [fair0]} entry]
  (let [{:keys [St Q Pk T J on-s]} (forms-ctx G (if (= :leads-to kind) kind :eventually) false)
        pn (pos-names ps)
        Next (list (sym G ".Next") 'th)
        Out (fn [s] (list (sym G ".Out") s))
        Outf (sym G ".Out")
        inner (fn [p] (sym G ".Inner.c_" (pn p)))
        to-of (fn [i] (:to (nth ts i)))
        Ib (list 'fn ['s :- St] (list 'And (list (on-s T) 's) (list (on-s J) 's)))
        Is (list 'fn ['s :- St] (list 'And (list (on-s T) 's) (list 'And (list (on-s J) 's) (Out 's))))
        fair0-ts (sort fair0)
        suffix [(list 'have 'hO (list 'forall '[n :- Nat] (Out '(e (+ k0 n))))
                      := (list 'Writ.Liveness.always_from St Outf Next 'e 'k0 'hn 'hkO 'hk0))
                (list 'have 'hi2 (list 'forall '[n :- Nat] (list Is '(e (+ k0 n)))))
                '(intro n) '(exact (And.intro (hT (+ k0 n)) (And.intro (hJ (+ k0 n)) (hO n))))
                (list 'have 'hn2 (list 'forall '[n :- Nat] (list Next '(e (+ k0 n)) '(e (+ k0 (+ n 1))))))
                '(intro n) '(exact (hn (+ k0 n)))]]
    (concat
      [(list 'have 'hkO (list 'forall ['s :- St 's' :- St] (list '=> (Out 's) (list Next 's 's') (Out 's'))))
       '(intro s s' ho hns)
       (list 'cases 'hns :with
             ['(inl hst)
              (list* 'cases 'hst :with
                     (for [i (range (count ts))]
                       [(list (sym "t" i) 'v 'st 'v' 'st' 'h) (list 'exact (inner (to-of i)))]))]
             ['(inr heq) '(subst heq) '(exact ho)])]
      (if (= :leads-to kind)
        (concat
          [(list 'apply (list 'Writ.Liveness.leads_to_of_suffixes St (on-s Pk) (on-s Q) Outf Ib 'e 'hi))
           '(intro s hiv ho hP)]
          (by-position ps (fn [p] (if (contains? entry p)
                                    (list (ob [:entry p]) 'v 'st '(And.left hiv) '(And.right hiv) 'hP)
                                    (list 'False.elim (list 'ho (inner p))))))
          ['(intro k0 hk0)]
          suffix)
        (concat
          [(list 'have 'hd0 (list 'forall ['s :- St 's' :- St] (list '=> (list (sym G ".D0") 'th 's 's') (Out 's'))))
           '(intro s s' hd) '(obtain [hf hne] := hd)
           (list* 'cases 'hf :with
                  (for [i fair0-ts] [(list (sym "h" i) 'v 'st 'v' 'st' 'h) (list 'exact (inner (to-of i)))]))
           (list 'have 'hen0 (list 'forall ['s :- St] (list '=> (list Ib 's) (list 'Not (Out 's)) (list (sym G ".En0") 'th 's))))
           '(intro s hiv ho)]
          (by-position ps (fn [p] (if (contains? entry p)
                                    (list (ob [:entry-enabled p]) 'v 'st '(And.left hiv) '(And.right hiv))
                                    (list 'False.elim (list 'ho (inner p))))))
          [(list 'obtain '[k0 hk0] := (list 'Writ.Liveness.entry_left St Outf (list (sym G ".En0") 'th) (list (sym G ".D0") 'th)
                                            Next Ib 'e 'hn 'hi 'hd0 'hen0 'hwe))]
          suffix
          [(case kind
             :eventually (list 'apply (list 'Writ.Action.eventually_of_suffix St (on-s Q) 'e 'k0))
             :infinitely-often (list 'apply (list 'Writ.Action.always_eventually_of_suffix St (on-s Q) 'e 'k0))
             :action-recurrent (list 'apply (list 'Writ.Action.recurrent_of_suffix St (list (sym G ".Goal") 'th) 'e 'k0)))])))))

(defn- live-theorem-form
  "G.live, by Quint's rules: the region holds throughout (always_inv, from G.keep), the
  property's leads-to (◇q from ¬q ↝ q, □◇q from True ↝ q), :within's region by
  leads_to_mono_inv, then rank_wf_inv, its three premises split by cases on Step, Fair and
  the positions, each closed by its own obligation.  With :lead, rank_sf_inv (SF1) in its
  place, its third premise by enabled_by_rank; with :entry, all of it over the suffix past
  the entry positions (entry-tactics)."
  [G ps ts fair kind within? strong? opts]
  (let [{:keys [St Q Pk Rk m T J on-s]} (forms-ctx G kind within?)
        {:keys [lead fair0 strong0?]} opts
        entry (set (:entry opts))
        entry? (boolean (seq entry))
        rn (region-names entry?)
        {:keys [in-T in-J in-T' in-J']} rn
        obs (obligation-forms G ps ts fair kind within? opts)
        idx (into {} (map-indexed (fn [i [id]] [id i]) obs))
        ob #(proj 'has (idx %) (count obs))
        Qs (on-s Q) Rs (on-s Rk) Ps (on-s Pk) ms (on-s m) Ts (on-s T) Js (on-s J)
        Out (fn [s] (list (sym G ".Out") s))
        Is (if entry?
             (list 'fn ['s :- St] (list 'And (list Ts 's) (list 'And (list Js 's) (Out 's))))
             (list 'fn ['s :- St] (list 'And (list Ts 's) (list Js 's))))
        e' (if entry? '(fn [n :- Nat] (e (+ k0 n))) 'e)
        hi' (if entry? 'hi2 'hi) hn' (if entry? 'hn2 'hn)
        En (list (sym G ".En") 'th) D (list (sym G ".D") 'th)
        EnL (list (sym G ".EnL") 'th) DL (list (sym G ".DL") 'th)
        Next (list (sym G ".Next") 'th)
        on-suffix (fn [lemma E D h] (if entry? (list lemma St E D 'e 'k0 h) h))
        no-entry (fn [p] (list 'False.elim (list (sym G ".out_" ((pos-names ps) p)) 'v 'st (:in-O rn))))
        at-inner (fn [f] (fn [p] (if (contains? entry p) (no-entry p) (f p))))
        lead-ts (filter #(contains? (set (:fair lead)) %) (range (count ts)))]
    (list* 'a/theorem (sym G ".live") [] (live-form G kind strong? opts)
           (concat
             [(list* 'intro 'th 'has 'e 'hn 'hT0 'hJ 'hw0 (concat (when lead ['hwl0]) (when (seq fair0) ['hwe0])))]
             (when-not lead (weak-of St En D strong? 'hw0 'hw))
             (when lead (weak-of St EnL DL (:strong? lead) 'hwl0 'hwl))
             (when (seq fair0) (weak-of St (list (sym G ".En0") 'th) (list (sym G ".D0") 'th) strong0? 'hwe0 'hwe))
             [(list 'have 'hT (list 'forall '[n :- Nat] (list Ts '(e n)))
                    := (list 'Writ.Liveness.always_inv St Ts Js Next 'e 'hT0
                             (list (sym G ".keep") 'th 'has) 'hn 'hJ))
              (list 'have 'hi (list 'forall '[n :- Nat] (list (list 'fn ['s :- St] (list 'And (list Ts 's) (list Js 's))) '(e n))))
              '(intro n) '(exact (And.intro (hT n) (hJ n)))]
             (when entry? (entry-tactics G ps ts kind ob opts entry))
             (case kind
               :leads-to []
               :eventually [(list 'apply (list 'Writ.Liveness.eventually_of_leads_to_not St Qs e' 0))]
               :infinitely-often [(list 'apply (list 'Writ.Liveness.always_eventually_of_leads_to_true St Qs e' 0))])
             (when within?
               (concat [(list 'apply (list 'Writ.Liveness.leads_to_mono_inv St Ps Rs Qs Is e' 0 hi')) '(intro s hiv hP)]
                       (by-position ps (at-inner (fn [p] (list (ob [:within p]) 'v 'st in-T in-J 'hP))))))
             [(list 'apply (list (if lead 'Writ.Liveness.rank_sf_inv 'Writ.Liveness.rank_wf_inv)
                                 St Rs Qs ms En D Next Is))]
             (rank-tactics G ps ts fair ob entry rn)
             (if lead
               ;; SF1's third premise: the lead rank l reaches 0, where the fair action is enabled
               (concat
                 [(list 'refine' (list 'Writ.Liveness.enabled_by_rank St Rs Qs En (on-s (fn [p v st] (list (sym G ".Theory.l") 'th p v st)))
                                       EnL DL Next Is '_ '_ '_ '_ e' '_ '_ '_))
                  '(intro s s' hiv hR hQ hl hns hiv2 hR2 hQ2)
                  (list 'cases 'hns :with
                        ['(inl hst)
                         (list* 'cases 'hst :with
                                (transition-arms G ps ts (range (count ts)) "t"
                                                 (fn [i] (list 'exact (list (ob [:lead-step i]) 'v 'st 'v' 'st' in-T in-J 'hR 'hQ 'hl 'h
                                                                            in-T' in-J' 'hR2 'hQ2)))
                                                 entry rn))]
                        ['(inr heq) '(subst heq) '(exact (Nat.le_refl _))])
                  '(intro s s' hiv hR hQ hl hd hiv2 hR2 hQ2)
                  '(obtain [hf hne] := hd)
                  (if (seq lead-ts)
                    (list* 'cases 'hf :with
                           (transition-arms G ps ts lead-ts "g"
                                            (fn [i] (list 'exact (list (ob [:lead-fair i]) 'v 'st 'v' 'st' in-T in-J 'hR 'hQ 'hl 'h 'hne
                                                                       in-T' in-J' 'hR2 'hQ2)))
                                            entry rn))
                    '(cases hf))
                  '(intro s hiv hR hQ hl)]
                 (by-position ps (at-inner (fn [p] (list (ob [:lead-enabled p]) 'v 'st in-T in-J 'hR 'hQ 'hl))))
                 ['(intro s hiv hR hQ hl)]
                 (by-position ps (at-inner (fn [p] (list (ob [:enabled p]) 'v 'st in-T in-J 'hR 'hQ 'hl))))
                 [(list 'exact hn') (list 'exact hi') (list 'exact (on-suffix 'Writ.Liveness.wf_from EnL DL 'hwl))])
               (concat
                 ['(intro s hiv hP hQ)]
                 (by-position ps (at-inner (fn [p] (list (ob [:enabled p]) 'v 'st in-T in-J 'hP 'hQ))))))
             [(list 'exact hn')
              (list 'exact hi')
              (if lead
                (list 'exact (on-suffix 'Writ.Liveness.sf_from En D 'hw0))
                (list 'exact (on-suffix 'Writ.Liveness.wf_from En D 'hw)))]))))

(defn- fair-relation
  "Relation nm of G with constructor (cname i) per transition i that (only i)."
  [G ts nm only cname]
  (let [Th (sym G ".Theory") St (sym G ".State")]
    (fn [mk]
      (list* 'a/inductive (sym G "." nm) ['th Th] :in 'Prop :indices ['s St 's' St]
             (for [[i {:keys [from to]}] (map-indexed vector ts) :when (only i)]
               (list (sym cname i) '[v CljM.V] '[st CljM.V] '[v' CljM.V] '[st' CljM.V]
                     ['h (list (sym G ".Theory." (sym "t" i)) 'th 'v 'st 'v' 'st')]
                     :where [(mk from 'v 'st) (mk to 'v' 'st')]))))))

(defn step-defs
  "D (a fair step that changes the state) and En (ENABLED of it) over fair relation Fair<x>."
  [G x]
  (let [Th (sym G ".Theory") St (sym G ".State")]
    [(list 'a/defn (sym G ".D" x) ['th :- Th 's :- St 's' :- St] 'Prop
           (list 'And (list (sym G ".Fair" x) 'th 's 's') '(Not (Eq s' s))))
     (list 'a/defn (sym G ".En" x) ['th :- Th 's :- St] 'Prop
           (list 'Exists (list 'fn ['s' :- St] (list (sym G ".D" x) 'th 's 's'))))]))

(defn system-forms
  "The declaration forms of liveness system G: positions ps (the first the first step),
  transitions ts ([{:from :to}], in order), fair the indices of the helpful fair action's
  transitions, the property's kind, within? (a region R the rank stays in), strong?
  (strong fairness).  opts: :entry (positions no transition enters) with :fair0 (the
  indices of the transitions of the action that leaves them) and :strong0?, and :lead
  {:fair :strong?}, SF1's lead action (obligation-forms)."
  [G ps ts fair kind within? strong? & [opts]]
  (let [pn (pos-names ps)
        P #(sym G ".Pos." (pn %))
        Th (sym G ".Theory") St (sym G ".State")
        mk (fn [p v st] (list (sym St ".mk") (P p) v st))
        {:keys [lead fair0]} opts
        entry (set (:entry opts))
        obs (obligation-forms G ps ts fair kind within? opts)
        idx (into {} (map-indexed (fn [i [id]] [id i]) obs))
        ob #(proj 'has (idx %) (count obs))
        rel (fn [nm only cname] ((fair-relation G ts nm only cname) mk))]
    (vec
      (concat
        [(list* 'a/inductive (sym G ".Pos") [] (map #(list (pn %)) ps))
         (list 'a/structure St [] (list 'pos (sym G ".Pos")) '(v CljM.V) '(st CljM.V))
         (list* 'a/structure Th []
                (concat
                  [(list 'P (list '=> (sym G ".Pos") 'CljM.V 'CljM.V 'Prop))
                   (list 'Q (list '=> (sym G ".Pos") 'CljM.V 'CljM.V 'Prop))
                   (list 'R (list '=> (sym G ".Pos") 'CljM.V 'CljM.V 'Prop))
                   (list 'T (list '=> (sym G ".Pos") 'CljM.V 'CljM.V 'Prop))
                   (list 'J (list '=> (sym G ".Pos") 'CljM.V 'CljM.V 'Prop))
                   (list 'm (list '=> (sym G ".Pos") 'CljM.V 'CljM.V 'Nat))]
                  (when lead [(list 'l (list '=> (sym G ".Pos") 'CljM.V 'CljM.V 'Nat))])
                  (for [i (range (count ts))] (list (sym "t" i) '(=> CljM.V CljM.V CljM.V CljM.V Prop)))))
         (rel "Step" (constantly true) "t")
         (rel "Fair" #(contains? fair %) "f")
         (list 'a/defn (sym G ".Next") ['th :- Th 's :- St 's' :- St] 'Prop
               (list 'Or (list (sym G ".Step") 'th 's 's') '(Eq s' s)))]
        (step-defs G "")
        (when lead (cons (rel "FairL" #(contains? (set (:fair lead)) %) "g") (step-defs G "L")))
        (when (seq fair0) (cons (rel "Fair0" #(contains? (set fair0) %) "h") (step-defs G "0")))
        (when (seq entry) (entry-forms G ps entry))
        [(list 'a/defn (sym G ".assumptions") ['th :- Th] 'Prop (conj-of (map second obs)))
         (keep-theorem-form G ts ob)
         (live-theorem-form G ps ts fair kind within? strong? opts)]))))

(defn build-system!
  "Declare system G's forms, unless its theorem thm is declared already.  The forms go in as
  one build (rch/eval-forms!): a build that fails leaves none of them, so building again
  fails for the reason it failed the first time, or succeeds once that is fixed."
  [G thm forms]
  (when-not (declared? thm)
    (rch/eval-forms! forms)))

(def allowed-axioms rch/allowed-axioms)

(defn check-live!
  "Hold theorem thm to `holds_temporal%` of system G (live-form of kind and strong?), as
  Quint holds a temporal proof to `holds_temporal% p`: its statement exactly that one, on
  the standard axioms only.  {:theorem :axioms}, or throws ex-info {::refused why}."
  [G thm kind strong? & [opts]]
  (when-not (declared? thm)
    (throw (ex-info (str "no theorem " thm) {::refused :missing})))
  (let [probe (str G ".live_statement_" (name kind) (when strong? "_sf")
                   (when (seq opts) (str "_" (Integer/toHexString (bit-and (hash opts) 0x7fffffff)))))]
    (when-not (declared? probe)
      (rch/eval-forms! [(list 'a/defn (symbol probe) [] 'Prop (live-form G kind strong? opts))]))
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
  but the model).  opts as system-forms'.  {:system G :theorem :axioms}; throws when the
  kernel refuses."
  [pname ps ts fair kind within? strong? & [opts]]
  (config/off-the-clock #(do (rch/install-library!) (install-library!)))
  (let [opts (not-empty (into {} (remove (comp nil? val)) (select-keys opts [:entry :fair0 :strong0? :lead])))
        shape (cond-> [ps ts (sort fair) kind within? strong? :region :st]
                opts (conj (-> opts (update :entry #(sort-by str %)) (update :fair0 sort)
                               (update :lead #(some-> % (update :fair sort))))))
        G (system-name pname shape)]
    (build-system! G (str G ".live") (system-forms G ps ts (set fair) kind within? strong? opts))
    (assoc (check-live! G (str G ".live") kind strong? opts) :system G)))
