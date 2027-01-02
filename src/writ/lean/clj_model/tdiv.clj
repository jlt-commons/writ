(ns writ.lean.clj-model.tdiv
  "Kernel-checked `Int.tdiv` / `Int.tmod` lemmas for `quot` and `rem` (issue #249).

   `CljM.quot` models Clojure `quot` as Lean's `Int.tdiv` (truncating toward zero), and
   `CljM.rem` models `rem` via `Int.emod` with the dividend's sign (equal to `Int.tmod`).
   The bundled `Init` defines `Int.tdiv` and `Int.tmod` without lemmas, so `omega` and
   `simp` previously treated `Int.tdiv` as an opaque atom on symbolic `Int` inputs.

   Every theorem here is proved and checked by the Lean kernel on top of `Init` (no new
   axioms, no `sorry`):
   - definitional equations on `Int.ofNat` / `Int.negSucc` (`CljM.tdiv_*`, `CljM.tmod_*`);
   - divisor identities (`CljM.tdiv_zero`, `CljM.zero_tdiv`, `CljM.tdiv_one`,
     `CljM.tdiv_neg_one`);
   - truncating division bounds for positive and negative divisors (`CljM.tdiv_bounds_pos`,
     `CljM.tdiv_bounds_nonneg`, `CljM.tdiv_bounds_neg`), used by `omega` to decide linear
     arithmetic over `Int.tdiv` with literal non-zero divisors;
   - division-remainder identities (`CljM.mul_tdiv_add_tmod`, `CljM.tdiv_mul_add_tmod`,
     `CljM.mul_tdiv_add_emod_cases`, `CljM.tdiv_mul_add_emod_cases`) linking `b * Int.tdiv a b`
     with `Int.tmod a b` and with `CljM.rem`'s signed `Int.emod` branches for symbolic `b`."
  (:require [writ.lean.attrs :as attrs]
            [writ.lean.clj-model :as m]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.state :as state]))

(defn- thm [nm params stmt tactics]
  (list* 'writ.lean.core/theorem nm params stmt tactics))

(def lemma-forms
  "[name form simp?] in dependency order."
  [['CljM.negSucc_eq
    (thm 'CljM.negSucc_eq '[n :- Nat]
         '(= Int (Int.negSucc n) (- (Int.ofNat (+ n 1))))
         '[(rfl)])
    false]
   ['CljM.ofNat_mul
    (thm 'CljM.ofNat_mul '[a :- Nat, b :- Nat]
         '(= Int (* (Int.ofNat a) (Int.ofNat b)) (Int.ofNat (* a b)))
         '[(exact (Int.ofNat_mul_ofNat a b))])
    false]
   ['CljM.nat_div_one
    (thm 'CljM.nat_div_one '[m :- Nat]
         '(= Nat (Nat.div m 1) m)
         '[(exact (Nat.div_one m))])
    false]
   ['CljM.nat_zero_div
    (thm 'CljM.nat_zero_div '[n :- Nat]
         '(= Nat (Nat.div 0 n) 0)
         '[(exact (Nat.zero_div n))])
    false]
   ['CljM.tdiv_ofNat_ofNat
    (thm 'CljM.tdiv_ofNat_ofNat '[m :- Nat, n :- Nat]
         '(= Int (Int.tdiv (Int.ofNat m) (Int.ofNat n)) (Int.ofNat (Nat.div m n)))
         '[(rfl)])
    false]
   ['CljM.tdiv_ofNat_negSucc
    (thm 'CljM.tdiv_ofNat_negSucc '[m :- Nat, n :- Nat]
         '(= Int (Int.tdiv (Int.ofNat m) (Int.negSucc n)) (- (Int.ofNat (Nat.div m (+ n 1)))))
         '[(rfl)])
    false]
   ['CljM.tdiv_negSucc_ofNat
    (thm 'CljM.tdiv_negSucc_ofNat '[m :- Nat, n :- Nat]
         '(= Int (Int.tdiv (Int.negSucc m) (Int.ofNat n)) (- (Int.ofNat (Nat.div (+ m 1) n))))
         '[(rfl)])
    false]
   ['CljM.tdiv_negSucc_negSucc
    (thm 'CljM.tdiv_negSucc_negSucc '[m :- Nat, n :- Nat]
         '(= Int (Int.tdiv (Int.negSucc m) (Int.negSucc n)) (Int.ofNat (Nat.div (+ m 1) (+ n 1))))
         '[(rfl)])
    false]
   ['CljM.tmod_ofNat_ofNat
    (thm 'CljM.tmod_ofNat_ofNat '[m :- Nat, n :- Nat]
         '(= Int (Int.tmod (Int.ofNat m) (Int.ofNat n)) (Int.ofNat (Nat.mod m n)))
         '[(rfl)])
    false]
   ['CljM.tmod_ofNat_negSucc
    (thm 'CljM.tmod_ofNat_negSucc '[m :- Nat, n :- Nat]
         '(= Int (Int.tmod (Int.ofNat m) (Int.negSucc n)) (Int.ofNat (Nat.mod m (+ n 1))))
         '[(rfl)])
    false]
   ['CljM.tmod_negSucc_ofNat
    (thm 'CljM.tmod_negSucc_ofNat '[m :- Nat, n :- Nat]
         '(= Int (Int.tmod (Int.negSucc m) (Int.ofNat n)) (- (Int.ofNat (Nat.mod (+ m 1) n))))
         '[(rfl)])
    false]
   ['CljM.tmod_negSucc_negSucc
    (thm 'CljM.tmod_negSucc_negSucc '[m :- Nat, n :- Nat]
         '(= Int (Int.tmod (Int.negSucc m) (Int.negSucc n)) (- (Int.ofNat (Nat.mod (+ m 1) (+ n 1)))))
         '[(rfl)])
    false]
   ['CljM.tdiv_zero
    (thm 'CljM.tdiv_zero '[a :- Int]
         '(= Int (Int.tdiv a 0) 0)
         '[(cases a) (rename_i m)
           (have h := (CljM.tdiv_ofNat_ofNat m 0)) (simp [Nat.div_zero] at h) (exact h)
           (rename_i m)
           (have h := (CljM.tdiv_negSucc_ofNat m 0)) (simp [Nat.div_zero] at h) (exact h)])
    true]
   ['CljM.zero_tdiv
    (thm 'CljM.zero_tdiv '[b :- Int]
         '(= Int (Int.tdiv 0 b) 0)
         '[(cases b) (rename_i n)
           (have h := (CljM.tdiv_ofNat_ofNat 0 n)) (rw [CljM.nat_zero_div] at h) (exact h)
           (rename_i n)
           (have h := (CljM.tdiv_ofNat_negSucc 0 n)) (rw [CljM.nat_zero_div] at h) (exact h)])
    true]
   ['CljM.tdiv_one
    (thm 'CljM.tdiv_one '[a :- Int]
         '(= Int (Int.tdiv a 1) a)
         '[(cases a) (rename_i m)
           (have h := (CljM.tdiv_ofNat_ofNat m 1)) (rw [CljM.nat_div_one] at h) (exact h)
           (rename_i m)
           (have h := (CljM.tdiv_negSucc_ofNat m 1)) (rw [CljM.nat_div_one] at h) (exact h)])
    true]
   ['CljM.tdiv_neg_one
    (thm 'CljM.tdiv_neg_one '[a :- Int]
         '(= Int (Int.tdiv a -1) (- a))
         '[(cases a) (rename_i m)
           (have h := (CljM.tdiv_ofNat_negSucc m 0))
           (have h1 := (CljM.nat_div_one m))
           (rw [h1] at h) (exact h)
           (rename_i m)
           (have h := (CljM.tdiv_negSucc_negSucc m 0))
           (have h1 := (CljM.nat_div_one (+ m 1)))
           (rw [h1] at h) (exact h)])
    true]
   ['CljM.tdiv_bounds_ofNat
    (thm 'CljM.tdiv_bounds_ofNat '[m :- Nat, n :- Nat, hn :- (< 0 n)]
         '(And (<= (* (Int.ofNat n) (Int.tdiv (Int.ofNat m) (Int.ofNat n))) (Int.ofNat m))
               (< (Int.ofNat m) (+ (* (Int.ofNat n) (Int.tdiv (Int.ofNat m) (Int.ofNat n))) (Int.ofNat n))))
         '[(rw [CljM.tdiv_ofNat_ofNat]) (rw [CljM.ofNat_mul])
           (have h1 := (Nat.div_add_mod m n))
           (have h2 := (Nat.mod_lt m hn))
           (constructor) (all_goals (omega))])
    false]
   ['CljM.tdiv_bounds_pos
    (thm 'CljM.tdiv_bounds_pos '[a :- Int, k :- Int, hk :- (< 0 k)]
         '(Or (And (<= 0 a) (And (<= (* k (Int.tdiv a k)) a) (< a (+ (* k (Int.tdiv a k)) k))))
              (And (< a 0) (And (<= a (* k (Int.tdiv a k))) (< (* k (Int.tdiv a k)) (+ a k)))))
         '[(cases a) (all_goals (cases k))
           (rename_i m n) (apply Or.inl)
           (have hn (< 0 n)) (omega)
           (have hb := (CljM.tdiv_bounds_ofNat m n hn))
           (exact (And.intro (Int.natCast_nonneg m) hb))
           (rename_i m n) (rw [CljM.negSucc_eq] at hk) (omega)
           (rename_i m n) (apply Or.inr)
           (have hn (< 0 n)) (omega)
           (have h1 := (Nat.div_add_mod (+ m 1) n))
           (have h2 := (Nat.mod_lt (+ m 1) hn))
           (rw [CljM.tdiv_negSucc_ofNat]) (rw [Int.mul_neg]) (rw [CljM.ofNat_mul])
           (rw [CljM.negSucc_eq])
           (constructor) (omega) (constructor) (omega) (omega)
           (rename_i m n) (rw [CljM.negSucc_eq] at hk) (omega)])
    false]
   ['CljM.tdiv_bounds_nonneg
    (thm 'CljM.tdiv_bounds_nonneg '[a :- Int, k :- Int, ha :- (<= 0 a), hk :- (< 0 k)]
         '(And (<= (* k (Int.tdiv a k)) a) (< a (+ (* k (Int.tdiv a k)) k)))
         '[(have h := (CljM.tdiv_bounds_pos a k hk))
           (cases h) (rename_i h1) (exact (And.right h1))
           (rename_i h2) (have h3 := (And.left h2)) (omega)])
    false]
   ['CljM.tdiv_bounds_neg
    (thm 'CljM.tdiv_bounds_neg '[a :- Int, k :- Int, hk :- (< k 0)]
         '(Or (And (<= 0 a) (And (<= (* k (Int.tdiv a k)) a) (< a (- (* k (Int.tdiv a k)) k))))
              (And (< a 0) (And (<= a (* k (Int.tdiv a k))) (< (* k (Int.tdiv a k)) (- a k)))))
         '[(cases a) (all_goals (cases k))
           (rename_i m n) (omega)
           (rename_i m n) (apply Or.inl)
           (have hn (< 0 (+ n 1))) (omega)
           (have h1 := (Nat.div_add_mod m (+ n 1)))
           (have h2 := (Nat.mod_lt m hn))
           (rw [CljM.tdiv_ofNat_negSucc])
           (rw [(CljM.negSucc_eq n)]) (rw [Int.neg_mul_neg]) (rw [CljM.ofNat_mul])
           (constructor) (omega) (constructor) (omega) (omega)
           (rename_i m n) (omega)
           (rename_i m n) (apply Or.inr)
           (have hn (< 0 (+ n 1))) (omega)
           (have h1 := (Nat.div_add_mod (+ m 1) (+ n 1)))
           (have h2 := (Nat.mod_lt (+ m 1) hn))
           (rw [CljM.tdiv_negSucc_negSucc])
           (rw [(CljM.negSucc_eq n)]) (rw [Int.neg_mul]) (rw [CljM.ofNat_mul])
           (rw [(CljM.negSucc_eq m)])
           (constructor) (omega) (constructor) (omega) (omega)])
    false]
   ['CljM.mul_tdiv_add_tmod
    (thm 'CljM.mul_tdiv_add_tmod '[a :- Int, b :- Int]
         '(= Int (+ (* b (Int.tdiv a b)) (Int.tmod a b)) a)
         '[(cases a) (all_goals (cases b))
           (rename_i m n) (rw [CljM.tdiv_ofNat_ofNat CljM.tmod_ofNat_ofNat CljM.ofNat_mul])
           (have h1 := (Nat.div_add_mod m n)) (omega)
           (rename_i m n) (rw [CljM.tdiv_ofNat_negSucc CljM.tmod_ofNat_negSucc (CljM.negSucc_eq n) Int.neg_mul_neg CljM.ofNat_mul])
           (have h1 := (Nat.div_add_mod m (+ n 1))) (omega)
           (rename_i m n) (rw [CljM.tdiv_negSucc_ofNat CljM.tmod_negSucc_ofNat Int.mul_neg CljM.ofNat_mul (CljM.negSucc_eq m)])
           (have h1 := (Nat.div_add_mod (+ m 1) n)) (omega)
           (rename_i m n) (rw [CljM.tdiv_negSucc_negSucc CljM.tmod_negSucc_negSucc (CljM.negSucc_eq n) Int.neg_mul CljM.ofNat_mul (CljM.negSucc_eq m)])
           (have h1 := (Nat.div_add_mod (+ m 1) (+ n 1))) (omega)])
    false]
   ['CljM.tdiv_mul_add_tmod
    (thm 'CljM.tdiv_mul_add_tmod '[a :- Int, b :- Int]
         '(= Int (+ (* (Int.tdiv a b) b) (Int.tmod a b)) a)
         '[(rw [Int.mul_comm]) (exact (CljM.mul_tdiv_add_tmod a b))])
    false]
   ['CljM.emod_eq_tmod_of_nonneg
    (thm 'CljM.emod_eq_tmod_of_nonneg '[a :- Int, b :- Int, ha :- (<= 0 a)]
         '(= Int (Int.emod a b) (Int.tmod a b))
         '[(cases a) (rename_i m) (cases b) (rfl) (rfl)
           (rename_i m) (rw [CljM.negSucc_eq] at ha) (omega)])
    false]
   ['CljM.neg_emod_neg_eq_tmod_of_neg
    (thm 'CljM.neg_emod_neg_eq_tmod_of_neg '[a :- Int, b :- Int, ha :- (Not (<= 0 a))]
         '(= Int (- (Int.emod (- a) b)) (Int.tmod a b))
         '[(cases a) (rename_i m) (omega) (rename_i m) (cases b) (rfl) (rfl)])
    false]
   ['CljM.mul_tdiv_add_emod_cases
    (thm 'CljM.mul_tdiv_add_emod_cases '[a :- Int, b :- Int]
         '(Or (And (<= 0 a) (= Int (+ (* b (Int.tdiv a b)) (Int.emod a b)) a))
              (And (< a 0) (= Int (+ (* b (Int.tdiv a b)) (- (Int.emod (- a) b))) a)))
         '[(cases a)
           (rename_i m) (apply Or.inl) (constructor) (exact (Int.natCast_nonneg m))
           (rw [(CljM.emod_eq_tmod_of_nonneg (Int.ofNat m) b (Int.natCast_nonneg m))])
           (exact (CljM.mul_tdiv_add_tmod (Int.ofNat m) b))
           (rename_i m) (apply Or.inr)
           (have hn (Not (<= 0 (Int.negSucc m)))) (rw [CljM.negSucc_eq]) (omega)
           (constructor) (rw [CljM.negSucc_eq]) (omega)
           (rw [(CljM.neg_emod_neg_eq_tmod_of_neg (Int.negSucc m) b hn)])
           (exact (CljM.mul_tdiv_add_tmod (Int.negSucc m) b))])
    false]
   ['CljM.tdiv_mul_add_emod_cases
    (thm 'CljM.tdiv_mul_add_emod_cases '[a :- Int, b :- Int]
         '(Or (And (<= 0 a) (= Int (+ (* (Int.tdiv a b) b) (Int.emod a b)) a))
              (And (< a 0) (= Int (+ (* (Int.tdiv a b) b) (- (Int.emod (- a) b))) a)))
         '[(rw [Int.mul_comm]) (exact (CljM.mul_tdiv_add_emod_cases a b))])
    false]])

(def ^:private omega-tdiv-lemmas
  {:tdiv-zero (name/from-string "CljM.tdiv_zero")
   :tdiv-one (name/from-string "CljM.tdiv_one")
   :tdiv-neg-one (name/from-string "CljM.tdiv_neg_one")
   :tdiv-bounds-pos (name/from-string "CljM.tdiv_bounds_pos")
   :tdiv-bounds-nonneg (name/from-string "CljM.tdiv_bounds_nonneg")
   :tdiv-bounds-neg (name/from-string "CljM.tdiv_bounds_neg")
   :mul-tdiv-add-tmod (name/from-string "CljM.mul_tdiv_add_tmod")
   :tdiv-mul-add-tmod (name/from-string "CljM.tdiv_mul_add_tmod")
   :mul-tdiv-add-emod-cases (name/from-string "CljM.mul_tdiv_add_emod_cases")
   :tdiv-mul-add-emod-cases (name/from-string "CljM.tdiv_mul_add_emod_cases")})

(defn- present? [n] (some? (env/lookup @state/lean-env (name/from-string (str n)))))

(defn install!
  "Prove the `Int.tdiv` / `Int.tmod` lemmas not yet in the env, add the simp ones to
   `simp-set`, and register the lemma names under the `:omega-tdiv-lemmas` env extension
   for `omega`. Idempotent."
  [simp-set]
  (locking #'install!
    (doseq [[n form simp?] lemma-forms]
      (when-not (present? n)
        (m/eval-forms! [form]))
      (when simp?
        (swap! state/lean-env attrs/add-to-simp-set simp-set [(str n)])))
    (swap! state/lean-env env/with-extension :omega-tdiv-lemmas omega-tdiv-lemmas))
  :installed)
