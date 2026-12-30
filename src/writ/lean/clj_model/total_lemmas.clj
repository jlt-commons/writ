(ns writ.lean.clj-model.total-lemmas
  "The lemmas `clj_model_total` (writ.lean.clj-model.total) applies, as the forms that prove
   them: each a kernel theorem (writ.lean.core/theorem: no axiom, no sorry, no native_decide),
   proved when the tactic first runs (`writ.lean.clj-model.total/install!`)."
  (:require [writ.lean.clj-model.lists :as lists]))

(defn- thm [nm params stmt tactics]
  (list* 'writ.lean.core/theorem nm params stmt tactics))

(def ^:private P-of
  "P applied to x, `P x = true`."
  (fn [P x] (list '= 'Bool (list P x) 'true)))

(def lemma-forms
  "The lemmas `clj_model_total` applies, in dependency order. None is a simp lemma."
  (lists/at-syms
   [;; an `if` on a Bool: both branches, or the one its condition picks
    (thm 'CljM.ans_cond '[α :- Type, P :- (=> α Bool), a :- α, b :- α, c :- Bool,
                          ha :- (=> (= Bool c false) (= Bool (P a) true)),
                          hb :- (=> (= Bool c true) (= Bool (P b) true))]
         (P-of 'P '(AT-Bool.rec (fn [_ :- Bool] α) a b c))
         '[(cases c) (exact (ha rfl)) (exact (hb rfl))])
    (thm 'CljM.ans_cond_true '[α :- Type, P :- (=> α Bool), a :- α, b :- α, c :- Bool,
                               hc :- (= Bool c true), hb :- (= Bool (P b) true)]
         (P-of 'P '(AT-Bool.rec (fn [_ :- Bool] α) a b c))
         '[(rw [hc]) (exact hb)])
    (thm 'CljM.ans_cond_false '[α :- Type, P :- (=> α Bool), a :- α, b :- α, c :- Bool,
                                hc :- (= Bool c false), ha :- (= Bool (P a) true)]
         (P-of 'P '(AT-Bool.rec (fn [_ :- Bool] α) a b c))
         '[(rw [hc]) (exact ha)])
    (thm 'CljM.ans_cond_true_hyp '[α :- Type, P :- (=> α Bool), a :- α, b :- α, c :- Bool,
                                   hc :- (= Bool c true), hb :- (=> (= Bool c true) (= Bool (P b) true))]
         (P-of 'P '(AT-Bool.rec (fn [_ :- Bool] α) a b c))
         '[(rw [hc]) (exact (hb hc))])
    (thm 'CljM.ans_cond_false_hyp '[α :- Type, P :- (=> α Bool), a :- α, b :- α, c :- Bool,
                                    hc :- (= Bool c false), ha :- (=> (= Bool c false) (= Bool (P a) true))]
         (P-of 'P '(AT-Bool.rec (fn [_ :- Bool] α) a b c))
         '[(rw [hc]) (exact (ha hc))])
    ;; an `if` on a Prop
    (thm 'CljM.ans_ite '[α :- Type, P :- (=> α Bool), p :- Prop, inst :- (Decidable p), a :- α, b :- α,
                         ha :- (=> p (= Bool (P a) true)), hb :- (=> (Not p) (= Bool (P b) true))]
         (P-of 'P '(AT-ite α p inst a b))
         '[(split_ifs) (exact (ha h)) (exact (hb h))])
    (thm 'CljM.ans_ite_pos '[α :- Type, P :- (=> α Bool), p :- Prop, inst :- (Decidable p), a :- α, b :- α,
                             hp :- p, ha :- (= Bool (P a) true)]
         (P-of 'P '(AT-ite α p inst a b))
         '[(split_ifs) (exact ha) (exact (absurd hp h))])
    (thm 'CljM.ans_ite_neg '[α :- Type, P :- (=> α Bool), p :- Prop, inst :- (Decidable p), a :- α, b :- α,
                             hp :- (Not p), hb :- (= Bool (P b) true)]
         (P-of 'P '(AT-ite α p inst a b))
         '[(split_ifs) (exact (absurd h hp)) (exact hb)])
    ;; a subterm replaced by what it equals
    (thm 'CljM.ans_congr '[α :- Type, P :- (=> α Bool), t :- α, u :- α, h :- (= α t u), g :- (= Bool (P u) true)]
         (P-of 'P 't)
         '[(rw [h]) (exact g)])
    ;; an op applied to an `if`: the `if` of the op applied to each branch
    (thm 'CljM.ans_app_cond '[α :- Type, β :- Type, P :- (=> β Bool), f :- (=> α β), a :- α, b :- α, c :- Bool,
                              h :- (= Bool (P (AT-Bool.rec (fn [_ :- Bool] β) (f a) (f b) c)) true)]
         (P-of 'P '(f (AT-Bool.rec (fn [_ :- Bool] α) a b c)))
         '[(cases c) (exact h) (exact h)])
    ;; a term over an optional value (a list element by index): each case of the value
    (thm 'CljM.ans_opt '[α :- Type, β :- Type, P :- (=> β Bool), F :- (=> (Option α) β), o :- (Option α),
                         h1 :- (=> (= (Option α) o (AT-Option.none α)) (= Bool (P (F (AT-Option.none α))) true)),
                         h2 :- (forall [x :- α] (=> (= (Option α) o (AT-Option.some α x)) (= Bool (P (F (AT-Option.some α x))) true)))]
         (P-of 'P '(F o))
         '[(cases o) (exact (h1 rfl)) (rename_i x) (exact (h2 x rfl))])
    ;; every? over a list each of whose elements answers: the truthiness of each answer
    (thm 'CljM.ans_bind_allL '[α :- Type, β :- Type, P :- (=> (Option β) Bool), f :- (=> α (Option CljM.V)),
                               xs :- (List α), g :- (=> Bool (Option β)),
                               h :- (= Bool (List.all xs (fn [x :- α] (Option.isSome (f x)))) true),
                               k :- (= Bool (P (g (List.all xs (fn [x :- α] (CljM.truthy (Option.getD (f x) CljM.V.vnil)))))) true)]
         (P-of 'P '(Option.bind (CljM.allL f xs) g))
         '[(rw [(CljM.allL_total α f xs h)]) (exact k)])
    ;; binds: reassociated, and pushed into an `if`
    (thm 'CljM.ans_bind_assoc '[α :- Type, β :- Type, γ :- Type, P :- (=> (Option γ) Bool), m :- (Option α),
                                g :- (=> α (Option β)), f :- (=> β (Option γ)),
                                h :- (= Bool (P (Option.bind m (fn [x :- α] (Option.bind (g x) f)))) true)]
         (P-of 'P '(Option.bind (Option.bind m g) f))
         '[(rw [Option.bind_assoc]) (exact h)])
    (thm 'CljM.ans_bind_cond '[α :- Type, β :- Type, P :- (=> (Option β) Bool), a :- (Option α), b :- (Option α),
                               c :- Bool, f :- (=> α (Option β)),
                               h :- (= Bool (P (AT-Bool.rec (fn [_ :- Bool] (Option β)) (Option.bind a f) (Option.bind b f) c)) true)]
         (P-of 'P '(Option.bind (AT-Bool.rec (fn [_ :- Bool] (Option α)) a b c) f))
         '[(cases c) (exact h) (exact h)])
    (thm 'CljM.bind_ite '[α :- Type, β :- Type, p :- Prop, inst :- (Decidable p), a :- (Option α), b :- (Option α),
                          f :- (=> α (Option β))]
         '(= (Option β) (Option.bind (AT-ite (Option α) p inst a b) f) (AT-ite (Option β) p inst (Option.bind a f) (Option.bind b f)))
         '[(split_ifs) (all_goals (try (rfl)))])
    (thm 'CljM.ans_bind_ite '[α :- Type, β :- Type, P :- (=> (Option β) Bool), p :- Prop, inst :- (Decidable p),
                              a :- (Option α), b :- (Option α), f :- (=> α (Option β)),
                              h :- (= Bool (P (AT-ite (Option β) p inst (Option.bind a f) (Option.bind b f))) true)]
         (P-of 'P '(Option.bind (AT-ite (Option α) p inst a b) f))
         '[(rw [CljM.bind_ite]) (exact h)])
    ;; an `and` or `or` of Clojure read as the Bools of its parts (a condition's hypothesis
    ;; taken apart for omega)
    (thm 'CljM.truthy_and '[c :- Bool, r :- CljM.V]
         '(= Bool (CljM.truthy (AT-Bool.rec (fn [_ :- Bool] CljM.V) (CljM.V.vbool c) r c)) (Bool.and c (CljM.truthy r)))
         '[(cases c) (all_goals (rfl))])
    (thm 'CljM.truthy_or '[c :- Bool, r :- CljM.V]
         '(= Bool (CljM.truthy (AT-Bool.rec (fn [_ :- Bool] CljM.V) r (CljM.V.vbool c) c)) (Bool.or c (CljM.truthy r)))
         '[(cases c) (all_goals (rfl))])
    ;; Bools
    (thm 'CljM.bool_absurd '[Q :- Prop, x :- Bool, h1 :- (= Bool x false), h2 :- (= Bool x true)] 'Q
         '[(rw [h1] at h2) (cases h2)])
    (thm 'CljM.and_true_of '[x :- Bool, y :- Bool, hx :- (= Bool x true), hy :- (= Bool y true)]
         '(= Bool (Bool.and x y) true)
         '[(rw [hx hy]) (rfl)])
    (thm 'CljM.and_false_left '[x :- Bool, y :- Bool, hx :- (= Bool x false)]
         '(= Bool (Bool.and x y) false)
         '[(rw [hx]) (rfl)])
    (thm 'CljM.and_false_right '[x :- Bool, y :- Bool, hy :- (= Bool y false)]
         '(= Bool (Bool.and x y) false)
         '[(rw [hy]) (cases x) (all_goals (rfl))])
    (thm 'CljM.or_true_left '[x :- Bool, y :- Bool, hx :- (= Bool x true)] '(= Bool (Bool.or x y) true)
         '[(rw [hx]) (rfl)])
    (thm 'CljM.or_true_right '[x :- Bool, y :- Bool, hy :- (= Bool y true)] '(= Bool (Bool.or x y) true)
         '[(rw [hy]) (cases x) (all_goals (rfl))])
    (thm 'CljM.not_true_of '[x :- Bool, hx :- (= Bool x false)] '(= Bool (Bool.not x) true)
         '[(rw [hx]) (rfl)])
    (thm 'CljM.decide_true_of '[p :- Prop, inst :- (Decidable p), hp :- p] '(= Bool (AT-Decidable.decide p inst) true)
         '[(simp [hp])])
    (thm 'CljM.decide_false_of '[p :- Prop, inst :- (Decidable p), hp :- (Not p)] '(= Bool (AT-Decidable.decide p inst) false)
         '[(simp [hp])])
    ;; every?: List.all through the list's shape
    (thm 'CljM.all_range0_of '[p :- (=> Int Bool), n :- Nat,
                               h :- (forall [k Nat] (=> (< k n) (= Bool (p (Int.ofNat k)) true)))]
         '(= Bool (List.all (CljM.rangeL 0 1 n) p) true)
         '[(rw [CljM.all_idx]) (intro k) (rw [CljM.oall_range0P]) (exact (h k))])
    (thm 'CljM.all_set_of '[α :- Type, p :- (=> α Bool), l :- (List α), k :- Nat, v :- α,
                            h :- (= Bool (List.all l p) true), hv :- (= Bool (p v) true)]
         '(= Bool (List.all (List.set l k v) p) true)
         '[(induction l generalizing k) (simp [List.set List.all]) (rename_i a t ih) (cases k)
           (all_goals (simp_all [List.set List.all]))])
    (thm 'CljM.all_map_of '[α :- Type, β :- Type, p :- (=> β Bool), g :- (=> α β), l :- (List α),
                            h :- (= Bool (List.all l (fn [x :- α] (p (g x)))) true)]
         '(= Bool (List.all (List.map g l) p) true)
         '[(induction l) (simp [List.map List.all]) (rename_i a t ih) (simp_all [List.map List.all])])
    (thm 'CljM.all_append_of '[α :- Type, p :- (=> α Bool), l :- (List α), r :- (List α),
                               h :- (= Bool (List.all l p) true), hr :- (= Bool (List.all r p) true)]
         '(= Bool (List.all (HAppend.hAppend l r) p) true)
         '[(induction l) (simp_all [List.all]) (simp_all [List.all])])
    (thm 'CljM.all_cons_of '[α :- Type, p :- (=> α Bool), a :- α, l :- (List α),
                             ha :- (= Bool (p a) true), h :- (= Bool (List.all l p) true)]
         '(= Bool (List.all (List.cons a l) p) true)
         '[(simp_all [List.all])])
    (thm 'CljM.all_nil_of '[α :- Type, p :- (=> α Bool)] '(= Bool (List.all (AT-List.nil α) p) true)
         '[(rfl)])
    ;; every? false of a list and every? true of it, of another test: an element where the
    ;; second holds and the first does not (rank's all-white of the next state against its
    ;; white-above of this one, writ-c7d.156)
    (thm 'CljM.all_false_true '[α :- Type, p :- (=> α Bool), q :- (=> α Bool), l :- (List α),
                                h1 :- (= Bool (List.all l p) false), h2 :- (= Bool (List.all l q) true)]
         '(= Bool (List.any l (fn [x :- α] (Bool.and (q x) (Bool.not (p x))))) true)
         '[(induction l) (simp_all [List.all List.any]) (rename_i h t ih) (cases hp (p h))
           (all_goals (cases hq (q h))) (all_goals (simp_all [List.all List.any]))])
    ;; over (range n), that element an index below n
    (thm 'CljM.all_false_true_range0 '[p :- (=> Int Bool), q :- (=> Int Bool), n :- Nat,
                                       h1 :- (= Bool (List.all (CljM.rangeL 0 1 n) p) false),
                                       h2 :- (= Bool (List.all (CljM.rangeL 0 1 n) q) true)]
         '(Exists (fn [k :- Nat] (And (< k n) (And (= Bool (q (Int.ofNat k)) true) (= Bool (p (Int.ofNat k)) false)))))
         '[(have h := (CljM.all_false_true Int p q (CljM.rangeL 0 1 n) h1 h2)) (rw [CljM.any_idx] at h)
           (obtain [k hk] := h) (rw [CljM.oany_range0] at hk) (refine' (Exists.intro k _))
           (cases hb (Nat.blt k n)) (all_goals (cases hq (q (Int.ofNat k))))
           (all_goals (cases hp (p (Int.ofNat k)))) (all_goals (simp_all))])
    ;; every? over (range n) at an index below n
    (thm 'CljM.all_range0_at '[q :- (=> Int Bool), n :- Nat, k :- Nat, hk :- (< k n),
                               h :- (= Bool (List.all (CljM.rangeL 0 1 n) q) true)]
         '(= Bool (q (Int.ofNat k)) true)
         '[(rw [CljM.all_idx] at h) (have h2 := (h k)) (rw [CljM.oall_range0] at h2) (cases hb (Nat.ble n k))
           (all_goals (simp_all)) (omega)])
    ;; every? over (range n) implied by another (true -> true, or false -> false by contrapositive):
    ;; relates List.all over (range n) of (List.set v i x) to v away from i without splitting v's elements
    (thm 'CljM.all_range0_imp
         '[p :- (=> Int Bool), q :- (=> Int Bool), n :- Nat,
           hq :- (= Bool (List.all (CljM.rangeL 0 1 n) q) true),
           h :- (forall [k Nat] (=> (< k n) (=> (= Bool (q (Int.ofNat k)) true) (= Bool (p (Int.ofNat k)) true))))]
         '(= Bool (List.all (CljM.rangeL 0 1 n) p) true)
         '[(apply CljM.all_range0_of) (intro k hk)
           (exact (h k hk (CljM.all_range0_at q n k hk hq)))])
    (thm 'CljM.all_range0_false_of
         '[p :- (=> Int Bool), q :- (=> Int Bool), n :- Nat,
           hq :- (= Bool (List.all (CljM.rangeL 0 1 n) q) false),
           h :- (forall [k Nat] (=> (< k n) (=> (= Bool (p (Int.ofNat k)) true) (= Bool (q (Int.ofNat k)) true))))]
         '(= Bool (List.all (CljM.rangeL 0 1 n) p) false)
         '[(cases hp (List.all (CljM.rangeL 0 1 n) p))
           (rfl)
           (have hw := (CljM.all_false_true_range0 q p n hq hp))
           (obtain [k hk hpk hqk] := hw)
           (have hqt := (h k hk hpk))
           (rw [hqt] at hqk)
           (cases hqk)])
    ;; collapsing a `Bool.rec` or rewriting a subterm inside a Bool hypothesis `P t = true`,
    ;; and splitting a goal on a Bool condition
    (thm 'CljM.hyp_cond_true '[α :- Type, P :- (=> α Bool), a :- α, b :- α, c :- Bool,
                               hc :- (= Bool c true), h :- (= Bool (P (AT-Bool.rec (fn [_ :- Bool] α) a b c)) true)]
         (P-of 'P 'b)
         '[(rw [hc] at h) (exact h)])
    (thm 'CljM.hyp_cond_false '[α :- Type, P :- (=> α Bool), a :- α, b :- α, c :- Bool,
                                hc :- (= Bool c false), h :- (= Bool (P (AT-Bool.rec (fn [_ :- Bool] α) a b c)) true)]
         (P-of 'P 'a)
         '[(rw [hc] at h) (exact h)])
    (thm 'CljM.hyp_congr '[α :- Type, P :- (=> α Bool), t :- α, u :- α,
                           e :- (= α t u), h :- (= Bool (P t) true)]
         (P-of 'P 'u)
         '[(rw [e] at h) (exact h)])
    (thm 'CljM.by_cases_bool '[Q :- Prop, c :- Bool,
                               hf :- (=> (= Bool c false) Q), ht :- (=> (= Bool c true) Q)]
         'Q
         '[(cases c) (exact (hf rfl)) (exact (ht rfl))])
    (thm 'CljM.head_idx '[α :- Type, l :- (List α)] '(= (Option α) (List.head? l) (CljM.idx l 0))
         '[(cases l) (all_goals (rfl))])
    ;; `=` whose fuel is a state's size (writ-c7d.155): the fuel stepped by a numeral it is
    ;; known to be above, and a chain of values `=` always answers for at any fuel above its
    ;; length. A double is not one of them: `=` on a NaN is no claim (`CljM.eqDouble`)
    '(writ.lean.core/defn CljM.eqTotV [v :- CljM.V] Bool
      (match-as v CljM.V Bool (vnil true) (vbool [_b] true) (vlong [_i] true) (vdouble [_f] false)
                (vchar [_c] true) (vstr [_s] true) (vkw [_s] true) (vsym [_s] true) (vcons [_h _t] false)
                (ventry [_k _w _r] false) (vlist [_i] false) (vlseq [_o _i] false) (vvec [_i] false)
                (vmap [_i] false) (vset [_i] false) (vment [_k _w] false) (vrec [_t _i] false)
                (vumap [_i] false) (vrep [_x] false)))
    (thm 'CljM.eqF_scalar_some '[y :- CljM.V, z :- CljM.V, k :- Nat, h :- (= Bool (CljM.eqTotV y) true)]
         '(= Bool (Option.isSome (CljM.eqF (+ k 1) 0 y z)) true)
         '[(cases y) (all_goals (try (simp [CljM.eqTotV] at h))) (all_goals (cases z)) (all_goals (rfl))])
    (thm 'CljM.eqF_chain_some '[ys :- (List CljM.V), b :- CljM.V, n :- Nat,
                                h :- (= Bool (List.all ys CljM.eqTotV) true), hn :- (< (List.length ys) n)]
         '(= Bool (Option.isSome (CljM.eqF n 0 (CljM.lchain ys) b)) true)
         '[(induction ys generalizing b n)
           (cases n) (omega) (rfl)
           (rename_i y t ih) (simp [List.all List.length] at h hn)
           (cases n) (omega) (rename_i n)
           (cases b) (all_goals (try (rfl)))
           (rename_i bh bt) (cases n) (omega) (rename_i n)
           (have hy := (CljM.eqF_scalar_some y bh n (And.left h)))
           (show (= Bool (Option.isSome (Option.bind (CljM.eqF (+ n 1) 0 y bh)
                                                     (fn [q :- Bool] (AT-Bool.rec (fn [_ :- Bool] (Option Bool)) (Option.some false)
                                                                                  (CljM.eqF (+ n 1) 0 (CljM.lchain t) bt) q))))
                    true))
           (cases hq (CljM.eqF (+ n 1) 0 y bh)) (simp [hq] at hy) (rename_i q) (cases q) (simp [hq])
           (simp [hq]) (apply ih) (exact (And.right h)) (omega)])
    (thm 'CljM.eqF_scalar_refl '[y :- CljM.V, k :- Nat, h :- (= Bool (CljM.eqTotV y) true)]
         '(= (Option Bool) (CljM.eqF (+ k 1) 0 y y) (Option.some true))
         '[(cases y) (all_goals (try (simp [CljM.eqTotV] at h))) (all_goals (try (rfl)))
           (all_goals (simp [CljM.eqF CljM.eqLong CljM.eqChar CljM.eqStr CljM.eqKw CljM.eqSym CljM.eqBool]))])
    (thm 'CljM.eqF_scalar_fuel '[y :- CljM.V, z :- CljM.V, k :- Nat, h :- (= Bool (CljM.eqTotV y) true)]
         '(= (Option Bool) (CljM.eqF (+ k 1) 0 y z) (CljM.eqF 1 0 y z))
         '[(cases y) (all_goals (try (simp [CljM.eqTotV] at h))) (all_goals (rfl))])
    (thm 'CljM.eqF_chain_refl '[ys :- (List CljM.V), n :- Nat,
                                h :- (= Bool (List.all ys CljM.eqTotV) true), hn :- (< (List.length ys) n)]
         '(= (Option Bool) (CljM.eqF n 0 (CljM.lchain ys) (CljM.lchain ys)) (Option.some true))
         '[(induction ys generalizing n)
           (cases n) (omega) (rfl)
           (rename_i y t ih) (simp [List.all List.length] at h hn)
           (cases n) (omega) (rename_i n) (cases n) (omega) (rename_i n)
           (show (= (Option Bool) (Option.bind (CljM.eqF (+ n 1) 0 y y)
                                               (fn [q :- Bool] (AT-Bool.rec (fn [_ :- Bool] (Option Bool)) (Option.some false)
                                                                            (CljM.eqF (+ n 1) 0 (CljM.lchain t) (CljM.lchain t)) q)))
                    (Option.some true)))
           (rw [(CljM.eqF_scalar_refl y n (And.left h))])
           (apply ih) (exact (And.right h)) (omega)])
    ;; a chain with the element at k set to v, against the chain: v against the element at k
    (thm 'CljM.eqF_chain_set '[ys :- (List CljM.V), k :- Nat, v :- CljM.V, n :- Nat,
                               h :- (= Bool (List.all ys CljM.eqTotV) true), hv :- (= Bool (CljM.eqTotV v) true),
                               hn :- (< (List.length ys) n)]
         '(= (Option Bool) (CljM.eqF n 0 (CljM.lchain (List.set ys k v)) (CljM.lchain ys))
             (AT-ite (Option Bool) (< k (List.length ys)) (Nat.decLt k (List.length ys))
                     (CljM.eqF 1 0 v (List.getD ys k CljM.V.vnil)) (Option.some true)))
         '[(induction ys generalizing k n)
           (simp [List.set List.length]) (cases n) (omega) (rfl)
           (rename_i y t ih) (simp [List.all List.length] at h hn)
           (cases n) (omega) (rename_i n) (cases n) (omega) (rename_i n)
           (cases k)
           (simp [List.set List.getD List.length])
           (show (= (Option Bool) (Option.bind (CljM.eqF (+ n 1) 0 v y)
                                               (fn [q :- Bool] (AT-Bool.rec (fn [_ :- Bool] (Option Bool)) (Option.some false)
                                                                            (CljM.eqF (+ n 1) 0 (CljM.lchain t) (CljM.lchain t)) q)))
                    (CljM.eqF 1 0 v y)))
           (rw [(CljM.eqF_scalar_fuel v y n hv)])
           (rw [(CljM.eqF_chain_refl t (+ n 1) (And.right h) (Nat.lt_of_succ_lt_succ hn))])
           (cases hq (CljM.eqF 1 0 v y)) (rfl) (rename_i q) (cases q) (simp) (simp)
           (rename_i k)
           (have e1 := (CljM.eqF_scalar_refl y n (And.left h)))
           (have e2 := (ih k (+ n 1) (And.right h) (Nat.lt_of_succ_lt_succ hn)))
           (show (= (Option Bool) (Option.bind (CljM.eqF (+ n 1) 0 y y)
                                               (fn [q :- Bool] (AT-Bool.rec (fn [_ :- Bool] (Option Bool)) (Option.some false)
                                                                            (CljM.eqF (+ n 1) 0 (CljM.lchain (List.set t k v)) (CljM.lchain t)) q)))
                    (AT-ite (Option Bool) (< (+ k 1) (List.length (List.cons y t))) (Nat.decLt (+ k 1) (List.length (List.cons y t)))
                            (CljM.eqF 1 0 v (List.getD (List.cons y t) (+ k 1) CljM.V.vnil)) (Option.some true))))
           (rw [e1])
           (show (= (Option Bool) (CljM.eqF (+ n 1) 0 (CljM.lchain (List.set t k v)) (CljM.lchain t))
                    (AT-ite (Option Bool) (< (+ k 1) (List.length (List.cons y t))) (Nat.decLt (+ k 1) (List.length (List.cons y t)))
                            (CljM.eqF 1 0 v (List.getD (List.cons y t) (+ k 1) CljM.V.vnil)) (Option.some true))))
           (rw [e2]) (split_ifs) (all_goals (try (rfl))) (all_goals (simp [List.length] at *)) (all_goals (omega))])
    ;; a keyword against any value, as the Bool kwEqB (what the path's conditions say of one)
    (thm 'CljM.eqF_kw '[s :- String, b :- CljM.V, k :- Nat]
         '(= (Option Bool) (CljM.eqF (+ k 1) 0 (CljM.V.vkw s) b) (Option.some (CljM.kwEqB s b)))
         '[(cases b) (all_goals (rfl))])
    ;; one step of eqF at fuel n + 1 on the shapes a state's `=` takes (writ.lean.clj-model's
    ;; eqF-form: a map, its entries' chain in mode 1, a key looked up in mode 2 and compared in
    ;; mode 3, a vector, a long)
    (thm 'CljM.eqF_umap0 '[n :- Nat, e :- CljM.V, b :- CljM.V]
         '(= (Option Bool) (CljM.eqF (+ n 1) 0 (CljM.V.vumap e) b)
             (if (CljM.isMap b) (if (== (CljM.clen e) (CljM.clen (CljM.items b))) (CljM.eqF n 1 e (CljM.items b)) (Option.some false))
               (Option.some false)))
         '[(rfl)])
    (thm 'CljM.eqF_sub_entry '[n :- Nat, k :- CljM.V, w :- CljM.V, r :- CljM.V, b :- CljM.V]
         '(= (Option Bool) (CljM.eqF (+ n 1) 1 (CljM.V.ventry k w r) b)
             (Option.bind (CljM.eqF n 2 (CljM.V.ventry k w CljM.V.vnil) b) (fn [q :- Bool] (if q (CljM.eqF n 1 r b) (Option.some false)))))
         '[(rfl)])
    (thm 'CljM.eqF_sub_nil '[n :- Nat, b :- CljM.V]
         '(= (Option Bool) (CljM.eqF (+ n 1) 1 CljM.V.vnil b) (Option.some true))
         '[(rfl)])
    (thm 'CljM.eqF_mem_entry '[n :- Nat, a :- CljM.V, k :- CljM.V, w :- CljM.V, r :- CljM.V]
         '(= (Option Bool) (CljM.eqF (+ n 1) 2 a (CljM.V.ventry k w r))
             (Option.bind (CljM.eqF n 3 (CljM.hd a) k) (fn [q :- Bool] (if q (CljM.eqF n 0 (CljM.ev a) w) (CljM.eqF n 2 a r)))))
         '[(rfl)])
    (thm 'CljM.eqF_mem_nil '[n :- Nat, a :- CljM.V]
         '(= (Option Bool) (CljM.eqF (+ n 1) 2 a CljM.V.vnil) (Option.some false))
         '[(rfl)])
    (thm 'CljM.eqF_vec0 '[n :- Nat, it :- CljM.V, b :- CljM.V]
         '(= (Option Bool) (CljM.eqF (+ n 1) 0 (CljM.V.vvec it) b)
             (if (== (CljM.seqKind b) 1) (CljM.eqF n 0 it (CljM.items b))
               (if (== (CljM.seqKind b) 0) (Option.some false) (AT-Option.none Bool))))
         '[(rfl)])
    (thm 'CljM.eqF_kw3 '[n :- Nat, s :- String, b :- CljM.V]
         '(= (Option Bool) (CljM.eqF (+ n 1) 3 (CljM.V.vkw s) b) (Option.some (CljM.kwEqB s b)))
         '[(cases b) (all_goals (rfl))])
    (thm 'CljM.eqF_long0 '[n :- Nat, i :- Int, b :- CljM.V]
         '(= (Option Bool) (CljM.eqF (+ n 1) 0 (CljM.V.vlong i) b) (CljM.eqLong i b))
         '[(rfl)])
    (thm 'CljM.size_pos '[v :- CljM.V] '(< 0 (CljM.size v))
         '[(cases v) (all_goals (simp [CljM.size])) (all_goals (omega))])
    (thm 'CljM.len_lt_size_lchain '[ys :- (List CljM.V)] '(< (List.length ys) (CljM.size (CljM.lchain ys)))
         '[(induction ys) (simp [CljM.lchain CljM.size]) (rename_i y t ih) (have hy := (CljM.size_pos y))
           (simp [CljM.lchain CljM.size List.length]) (omega)])
    ;; a goal about fuel F, argued at n + k for any n with n + k = F (k a numeral below F)
    (thm 'CljM.ans_fuel '[Q :- (=> Nat Bool), F :- Nat, k :- Nat, h :- (<= k F),
                          g :- (forall [n :- Nat] (=> (= Nat (+ n k) F) (= Bool (Q (+ n k)) true)))]
         '(= Bool (Q F) true)
         '[(have e := (Nat.sub_add_cancel h)) (have r := (g (- F k) e)) (rw [e] at r) (exact r)])
    ;; some over (range n): an index below n where the test holds
    (thm 'CljM.any_range0_of '[p :- (=> Int Bool), n :- Nat, k :- Nat, hk :- (< k n), h :- (= Bool (p (Int.ofNat k)) true)]
         '(= Bool (List.any (CljM.rangeL 0 1 n) p) true)
         '[(rw [CljM.any_idx]) (refine' (Exists.intro k _)) (rw [CljM.oany_range0]) (rw [h]) (simp) (omega)])
    ;; a bind whose first part answers, whatever its answer
    (thm 'CljM.ans_bind_some '[α :- Type, β :- Type, P :- (=> (Option β) Bool), m :- (Option α),
                               f :- (=> α (Option β)), h :- (= Bool (Option.isSome m) true),
                               k :- (forall [v :- α] (= Bool (P (f v)) true))]
         '(= Bool (P (Option.bind m f)) true)
         '[(cases m) (simp at h) (rename_i v) (exact (k v))])
    ;; a bind whose first part answers, the answer read off it: a term over Bool parameters
    ;; whose answer is shown by evaluation (writ.lean.clj-model.finite)
    (thm 'CljM.ans_bind_getD '[α :- Type, β :- Type, P :- (=> (Option β) Bool), m :- (Option α),
                               f :- (=> α (Option β)), d :- α, h :- (= Bool (Option.isSome m) true),
                               k :- (= Bool (P (f (Option.getD m d))) true)]
         '(= Bool (P (Option.bind m f)) true)
         '[(cases m) (simp at h) (exact k)])
    ;; a fact a case of the Bool parameters falsifies (writ.lean.clj-model.finite)
    (thm 'CljM.fin_ft '[p :- Prop, h :- (= Bool false true)] 'p '[(cases h)])
    (thm 'CljM.fin_tf '[p :- Prop, h :- (= Bool true false)] 'p '[(cases h)])
    ;; every? over a collection of unknown order (CljM.every's `ord` false) maps the test over
    ;; every element first; in order it stops at the first falsy answer. Where the map answers
    ;; the two agree, so a goal its unordered branch proves holds of both (writ-c7d.172)
    (thm 'CljM.everyC_of_mapC '[f :- (=> CljM.V (Option CljM.V)), it :- CljM.V, rs :- CljM.V,
                                h :- (= (Option CljM.V) (CljM.mapC f it) (Option.some rs))]
         '(= (Option CljM.V) (CljM.everyC f it) (Option.some (CljM.V.vbool (CljM.allTruthy rs))))
         '[(revert h) (induction it generalizing rs) (all_goals (simp [CljM.mapC CljM.everyC CljM.allTruthy]))
           (all_goals (try (intro hr))) (all_goals (try (subst hr))) (all_goals (try (rfl)))
           (rename_i h t ih1 ih2) (revert hr) (cases hf (f h)) (intro hr) (simp [Option.bind] at hr)
           (rename_i y) (cases hm (CljM.mapC f t)) (intro hr) (simp [Option.bind] at hr)
           (rename_i r) (intro hr) (simp [Option.bind] at hr) (subst hr) (simp [CljM.allTruthy])
           (cases ht (CljM.truthy y)) (all_goals (simp [(ih2 r hm)]))])
    (thm 'CljM.ans_cond_everyC '[β :- Type, P :- (=> (Option β) Bool), f :- (=> CljM.V (Option CljM.V)), it :- CljM.V,
                                 g :- (=> CljM.V (Option β)), c :- Bool, hP :- (= Bool (P (AT-Option.none β)) false),
                                 k :- (= Bool (P (Option.bind (Option.bind (CljM.mapC f it) (fn [rs :- CljM.V] (Option.some (CljM.V.vbool (CljM.allTruthy rs))))) g)) true)]
         (P-of 'P '(AT-Bool.rec (fn [_ :- Bool] (Option β))
                                (Option.bind (Option.bind (CljM.mapC f it) (fn [rs :- CljM.V] (Option.some (CljM.V.vbool (CljM.allTruthy rs))))) g)
                                (Option.bind (CljM.everyC f it) g) c))
         '[(cases c) (exact k) (revert k) (cases hm (CljM.mapC f it)) (intro k) (simp [Option.bind] at k) (rw [hP] at k) (simp at k)
           (rename_i rs) (intro k) (rw [(CljM.everyC_of_mapC f it rs hm)]) (exact k)])
    ;; `(if test true (throw ...))` in a law's body, under the result decoder `k`: holds when
    ;; `test` answers with a truthy value (`CljM.truthy (Option.getD test vnil) = true`)
    (thm 'CljM.ans_check_truthy
         '[β :- Type, P :- (=> (Option β) Bool), test :- (Option CljM.V),
           v :- CljM.V, k :- (=> CljM.V (Option β)),
           hk :- (= Bool (P (k v)) true),
           ht :- (= Bool (CljM.truthy (Option.getD test CljM.V.vnil)) true)]
         (P-of 'P '(Option.bind (Option.bind test (fn [r :- CljM.V]
                                                    (AT-Bool.rec (fn [_ :- Bool] (Option CljM.V))
                                                                 (AT-Option.none CljM.V) (Option.some v) (CljM.truthy r))))
                                k))
         '[(cases test) (simp [Option.getD CljM.truthy] at ht)
           (rename_i r) (simp [Option.getD] at ht) (simp [Option.bind ht]) (exact hk)])
    (thm 'CljM.ans_guard_truthy
         '[P :- (=> (Option CljM.V) Bool), test :- (Option CljM.V), v :- CljM.V,
           hv :- (= Bool (P (Option.some v)) true),
           ht :- (= Bool (CljM.truthy (Option.getD test CljM.V.vnil)) true)]
         (P-of 'P '(Option.bind test (fn [r :- CljM.V]
                                       (AT-Bool.rec (fn [_ :- Bool] (Option CljM.V))
                                                    (AT-Option.none CljM.V) (Option.some v) (CljM.truthy r)))))
         '[(cases test) (simp [Option.getD CljM.truthy] at ht)
           (rename_i r) (simp [Option.getD] at ht) (simp [Option.bind ht]) (exact hv)])
    ;; `(and c1 c2)` in truthy-answer position: split into `c1` and `c2` independently so a
    ;; chain of N conjuncts (e.g. a wide closed-record shape test) is walked in O(N) depth
    (thm 'CljM.ans_and_truthy
         '[c1 :- (Option CljM.V), c2 :- (Option CljM.V),
           h1 :- (= Bool (CljM.truthy (Option.getD c1 CljM.V.vnil)) true),
           h2 :- (= Bool (CljM.truthy (Option.getD c2 CljM.V.vnil)) true)]
         '(= Bool (CljM.truthy (Option.getD
                                 (Option.bind c1 (fn [t :- CljM.V]
                                                   (AT-Bool.rec (fn [_ :- Bool] (Option CljM.V))
                                                                (Option.some t) c2 (CljM.truthy t))))
                                 CljM.V.vnil))
             true)
         '[(cases c1) (simp [Option.getD CljM.truthy] at h1)
           (rename_i v) (simp [Option.getD] at h1) (simp [Option.bind h1]) (exact h2)])
    (thm 'CljM.ans_and_truthy_ctx
         '[c1 :- (Option CljM.V), c2 :- (Option CljM.V),
           h1 :- (= Bool (CljM.truthy (Option.getD c1 CljM.V.vnil)) true),
           h2 :- (=> (= Bool (CljM.truthy (Option.getD c1 CljM.V.vnil)) true)
                     (= Bool (CljM.truthy (Option.getD c2 CljM.V.vnil)) true))]
         '(= Bool (CljM.truthy (Option.getD
                                 (Option.bind c1 (fn [t :- CljM.V]
                                                   (AT-Bool.rec (fn [_ :- Bool] (Option CljM.V))
                                                                (Option.some t) c2 (CljM.truthy t))))
                                 CljM.V.vnil))
             true)
         '[(exact (CljM.ans_and_truthy c1 c2 h1 (h2 h1)))])
    ;; `(and c1 c2)` inside a bind (e.g. a law's precondition shape-test): when `c1` is
    ;; unconditionally truthy, drop `c1` without splitting or polluting the local context
    (thm 'CljM.ans_bind_and_true
         '[β :- Type, P :- (=> (Option β) Bool), c1 :- (Option CljM.V), c2 :- (Option CljM.V),
           k :- (=> CljM.V (Option β)),
           h1 :- (= Bool (CljM.truthy (Option.getD c1 CljM.V.vnil)) true),
           h2 :- (= Bool (P (Option.bind c2 k)) true)]
         (P-of 'P '(Option.bind (Option.bind c1 (fn [t :- CljM.V]
                                                   (AT-Bool.rec (fn [_ :- Bool] (Option CljM.V))
                                                                (Option.some t) c2 (CljM.truthy t))))
                                k))
         '[(cases c1) (simp [Option.getD CljM.truthy] at h1)
           (rename_i v) (simp [Option.getD] at h1) (simp [Option.bind h1]) (exact h2)])
    ;; every? over a chain `it` via mapC: element-by-element without splitting on CljM.ord
    (thm 'CljM.truthy_vbool '[b :- Bool] '(= Bool (CljM.truthy (CljM.V.vbool b)) b) '[(rfl)])
    (thm 'CljM.truthy_vnil '[] '(= Bool (CljM.truthy CljM.V.vnil) false) '[(rfl)])
    '(writ.lean.core/defn CljM.mapTruthy [f :- (=> CljM.V (Option CljM.V)), it :- CljM.V] Bool
       (CljM.truthy (Option.getD (Option.bind (CljM.mapC f it)
                                              (fn [rs :- CljM.V] (Option.some (CljM.V.vbool (CljM.allTruthy rs)))))
                                 CljM.V.vnil)))
    (thm 'CljM.every_eq_true
         '[f :- (=> CljM.V (Option CljM.V)), v :- CljM.V, it :- CljM.V,
           he :- (= (Option CljM.V) (CljM.elems v) (Option.some it)),
           h :- (= Bool (CljM.mapTruthy f it) true)]
         '(= (Option CljM.V) (CljM.every f v) (Option.some (CljM.V.vbool true)))
         '[(simp [CljM.every he])
           (revert h) (cases hm (CljM.mapC f it))
           (intro h) (simp [CljM.mapTruthy hm Option.bind Option.getD CljM.truthy_vnil] at h)
           (rename_i rs) (intro h)
           (simp [CljM.mapTruthy hm Option.bind Option.getD CljM.truthy_vbool] at h)
           (cases ho (CljM.ord v))
           (simp [hm h])
           (rw [(CljM.everyC_of_mapC f it rs hm)]) (simp [h])])
    (thm 'CljM.ans_every_truthy
         '[f :- (=> CljM.V (Option CljM.V)), v :- CljM.V, it :- CljM.V,
           he :- (= (Option CljM.V) (CljM.elems v) (Option.some it)),
           h :- (= Bool (CljM.mapTruthy f it) true)]
         '(= Bool (CljM.truthy (Option.getD (CljM.every f v) CljM.V.vnil)) true)
         '[(rw [(CljM.every_eq_true f v it he h)]) (rfl)])
    (thm 'CljM.mapTruthy_vnil
         '[f :- (=> CljM.V (Option CljM.V))]
         '(= Bool (CljM.mapTruthy f CljM.V.vnil) true)
         '[(rfl)])
    (thm 'CljM.mapTruthy_vcons
         '[f :- (=> CljM.V (Option CljM.V)), h :- CljM.V, t :- CljM.V,
           hh :- (= Bool (CljM.truthy (Option.getD (f h) CljM.V.vnil)) true),
           ht :- (= Bool (CljM.mapTruthy f t) true)]
         '(= Bool (CljM.mapTruthy f (CljM.V.vcons h t)) true)
         '[(revert hh) (cases hf (f h))
           (intro hh) (simp [Option.getD CljM.truthy_vnil] at hh)
           (rename_i y) (intro hh) (revert ht) (cases hm (CljM.mapC f t))
           (intro ht) (simp [CljM.mapTruthy hm Option.bind Option.getD CljM.truthy_vnil] at ht)
           (rename_i rs) (intro ht)
           (simp [Option.getD] at hh)
           (simp [CljM.mapTruthy hm Option.bind Option.getD CljM.truthy_vbool] at ht)
           (simp [CljM.mapTruthy CljM.mapC hf hm Option.bind Option.getD CljM.allTruthy CljM.truthy_vbool hh ht])])
    (thm 'CljM.mapTruthy_appendC
         '[f :- (=> CljM.V (Option CljM.V)), a :- CljM.V, b :- CljM.V,
           ha :- (= Bool (CljM.mapTruthy f a) true),
           hb :- (= Bool (CljM.mapTruthy f b) true)]
         '(= Bool (CljM.mapTruthy f (CljM.appendC a b)) true)
         '[(revert ha) (induction a)
           (all_goals (simp [CljM.appendC]))
           (all_goals (try (intro _)))
           (all_goals (try (exact hb)))
           (rename_i h t ih1 ih2 ha)
           (revert ha) (cases hf (f h))
           (intro ha) (simp [CljM.mapTruthy CljM.mapC hf Option.bind Option.getD CljM.truthy_vnil] at ha)
           (rename_i y) (cases hm (CljM.mapC f t))
           (intro ha) (simp [CljM.mapTruthy CljM.mapC hf hm Option.bind Option.getD CljM.truthy_vnil] at ha)
           (rename_i rs) (intro ha)
           (simp [CljM.mapTruthy CljM.mapC hf hm Option.bind Option.getD CljM.truthy_vbool CljM.allTruthy] at ha)
           (refine' (CljM.mapTruthy_vcons f h (CljM.appendC t b) _ _))
           (simp [hf Option.getD (And.left ha)])
           (apply ih2)
           (simp [CljM.mapTruthy hm Option.bind Option.getD CljM.truthy_vbool (And.right ha)])])
    (thm 'CljM.mapTruthy_bool_rec
         '[f :- (=> CljM.V (Option CljM.V)), a :- CljM.V, b :- CljM.V, c :- Bool,
           ha :- (= Bool (CljM.mapTruthy f a) true),
           hb :- (= Bool (CljM.mapTruthy f b) true)]
         '(= Bool (CljM.mapTruthy f (AT-Bool.rec (fn [_ :- Bool] CljM.V) a b c)) true)
         '[(cases c) (exact ha) (exact hb)])
    (thm 'CljM.mapTruthy_encListC
         '[α :- Type, e :- (=> α CljM.V), f :- (=> CljM.V (Option CljM.V)), xs :- (List α),
           h :- (forall [x :- α] (= Bool (CljM.truthy (Option.getD (f (e x)) CljM.V.vnil)) true))]
         '(= Bool (CljM.mapTruthy f (CljM.encListC e xs)) true)
         '[(induction xs) (rfl) (rename_i x t ih)
           (exact (CljM.mapTruthy_vcons f (e x) (CljM.encListC e t) (h x) ih))])
    (thm 'CljM.mapTruthy_lchain_map
         '[α :- Type, e :- (=> α CljM.V), f :- (=> CljM.V (Option CljM.V)), xs :- (List α),
           h :- (forall [x :- α] (= Bool (CljM.truthy (Option.getD (f (e x)) CljM.V.vnil)) true))]
         '(= Bool (CljM.mapTruthy f (CljM.lchain (List.map e xs))) true)
         '[(induction xs) (rfl) (rename_i x t ih)
           (exact (CljM.mapTruthy_vcons f (e x) (CljM.lchain (List.map e t)) (h x) ih))])
    ;; `conj` onto a set whose element membership always answers: stays a `vset` without
    ;; splitting the surrounding state
    (thm 'CljM.isSome_memC_vnil
         '[x :- CljM.V]
         '(= Bool (Option.isSome (CljM.memC x CljM.V.vnil)) true)
         '[(rfl)])
    (thm 'CljM.isSome_memC_vcons
         '[x :- CljM.V, h :- CljM.V, t :- CljM.V,
           hh :- (= Bool (Option.isSome (CljM.keq x h)) true),
           ht :- (= Bool (Option.isSome (CljM.memC x t)) true)]
         '(= Bool (Option.isSome (CljM.memC x (CljM.V.vcons h t))) true)
         '[(simp [CljM.memC]) (cases hk (CljM.keq x h))
           (simp [hk] at hh) (rename_i q) (cases q) (simp [Option.bind ht]) (rfl)])
    (thm 'CljM.isSome_memC_encListC
         '[α :- Type, e :- (=> α CljM.V), x :- CljM.V, xs :- (List α),
           h :- (forall [y :- α] (= Bool (Option.isSome (CljM.keq x (e y))) true))]
         '(= Bool (Option.isSome (CljM.memC x (CljM.encListC e xs))) true)
         '[(induction xs) (rfl) (rename_i y t ih)
           (have hy := (h y))
           (simp [CljM.encListC CljM.memC])
           (cases hk (CljM.keq x (e y)))
           (simp [hk] at hy)
           (rename_i q) (cases q) (simp [Option.bind ih]) (rfl)])
    (thm 'CljM.isSome_memC_appendC
         '[x :- CljM.V, a :- CljM.V, b :- CljM.V,
           ha :- (= Bool (Option.isSome (CljM.memC x a)) true),
           hb :- (= Bool (Option.isSome (CljM.memC x b)) true)]
         '(= Bool (Option.isSome (CljM.memC x (CljM.appendC a b))) true)
         '[(revert ha) (induction a)
           (all_goals (simp [CljM.appendC]))
           (all_goals (try (intro _)))
           (all_goals (try (exact hb)))
           (rename_i h t ih1 ih2 ha)
           (revert ha) (cases hk (CljM.keq x h))
           (intro ha) (simp [CljM.memC hk Option.bind] at ha)
           (rename_i q) (cases q)
           (intro ha) (simp [CljM.memC hk Option.bind] at ha)
           (simp [CljM.memC hk Option.bind (ih2 ha)])
           (intro _) (simp [CljM.memC hk Option.bind])])
    (thm 'CljM.isSome_memC_bool_rec
         '[x :- CljM.V, a :- CljM.V, b :- CljM.V, c :- Bool,
           ha :- (= Bool (Option.isSome (CljM.memC x a)) true),
           hb :- (= Bool (Option.isSome (CljM.memC x b)) true)]
         '(= Bool (Option.isSome (CljM.memC x (AT-Bool.rec (fn [_ :- Bool] CljM.V) a b c))) true)
         '[(cases c) (exact ha) (exact hb)])
    (thm 'CljM.conj1_vset_some
         '[it :- CljM.V, x :- CljM.V,
           h :- (= Bool (Option.isSome (CljM.memC x it)) true)]
         '(= (Option CljM.V) (CljM.conj1 (CljM.V.vset it) x)
             (Option.some (CljM.V.vset (AT-Bool.rec (fn [_ :- Bool] CljM.V)
                                                    (CljM.appendC it (CljM.V.vcons x CljM.V.vnil))
                                                    it
                                                    (Option.getD (CljM.memC x it) false)))))
         '[(simp [CljM.conj1]) (cases hm (CljM.memC x it))
           (simp [hm] at h)
           (rename_i q) (cases q) (all_goals (simp [Option.bind Option.getD]))])]))
