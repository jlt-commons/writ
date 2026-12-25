(ns writ.lean.clj-model.keyed
  "Lemmas that make `=` and hashed key equality (`CljM.keq`, `CljM.eqF` modes 0 and 3) on the
   encodings of a set's elements answer, so `conj`, `disj` and `contains?` on a set of closed
   records reduce to a disjunction of field equalities (writ-c7d.171).

   A choice of literals (boundary's [:lits ls], an inductive `W` with a constructor `lᵢ` per
   literal, encoded by `e`) inside a set's element gets, each a kernel theorem by `cases`:
     e_size   : CljM.size (e x) = 1                 (the fuel of `=` on it is a numeral)
     e_hsafe  : CljM.hsafe (e x) = true             (a map holding it hashes as equiv)
     e_eqFm_i : CljM.eqF (n+1) m lᵢ (e x) = some (e_eq W.lᵢ x), m 0 and 3, and the mirror
     e_eqFm   : CljM.eqF (n+1) m (e a) (e b) = some (e_eq a b)
     e_eqL_i  : CljM.eq lᵢ (e x) = some (vbool (e_eq W.lᵢ x)), and e_eqR_i its mirror
     e_exh    : e_eq W.l₀ x || … || e_eq W.lₖ x = true   (x is one of the literals)
   so a record whose fields are literals compares with an encoded one entry by entry to
   `some` of the conjunction of its fields' `e_eq`.  A closed record of such fields gets
     r_keq    : CljM.keq (r a) (r b) = some (r_eq a b)
   r_eq its `:eq`, the conjunction of its fields'.

   With them, a few lemmas over any type (`generic-forms`): `conj` onto a set whose element
   is not known to be in it leaves `if (any …) then s else s ++ [x]`, and every op after it
   is taken into both branches (`CljM.bool_rec_vset`, `…_lchain`, `CljM.trav_bool_rec`, …)
   until the branches agree (`CljM.bool_rec_same`), so no split is needed.

   None is an axiom; each is proved when the set's codec is first defined, and the simp
   ones join `clj_model` in that session only, so a spec with no set of records proves as
   before."
  (:require [writ.hash]
            [writ.lean.attrs :as attrs]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.lists :as lists]
            [writ.lean.clj-model.proof :as proof]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.state :as state]))

(defn- present? [n] (some? (env/lookup @state/lean-env (name/from-string (str n)))))

(defn- thm [nm params stmt & tactics]
  (list* 'writ.lean.core/theorem nm params stmt tactics))

(def generic-forms
  "Lemmas over any type, for the list a `conj` onto a set leaves and the `if` around it."
  (lists/at-syms
   [(thm 'CljM.foldr_vcons_one '[a :- (List CljM.V), h :- CljM.V]
         '(= CljM.V (List.foldr CljM.V.vcons (CljM.V.vcons h CljM.V.vnil) a)
             (CljM.lchain (HAppend.hAppend a (List.cons h (AT-List.nil CljM.V)))))
         '(induction a) '(all_goals (simp_all [CljM.lchain List.foldr])))
    (thm 'CljM.trav_append '[α :- Type, β :- Type, f :- (=> α (Option β)), a :- (List α), b :- (List α)]
         '(= (Option (List β)) (CljM.trav f (HAppend.hAppend a b))
             (Option.bind (CljM.trav f a)
                          (fn [ra :- (List β)] (Option.bind (CljM.trav f b)
                                                            (fn [rb :- (List β)] (Option.some (HAppend.hAppend ra rb)))))))
         '(induction a) '(all_goals (simp_all [CljM.trav])) '(rename_i h t ih)
         '(cases hf (f h)) '(simp) '(cases ht (CljM.trav f t)) '(simp) '(simp) '(cases hb (CljM.trav f b)) '(simp) '(simp))
    (thm 'CljM.all_append '[α :- Type, p :- (=> α Bool), a :- (List α), b :- (List α)]
         '(= Bool (List.all (HAppend.hAppend a b) p) (Bool.and (List.all a p) (List.all b p)))
         '(induction a) '(all_goals (simp_all [List.all])) '(rename_i h t ih) '(cases hp (p h)) '(all_goals (simp_all)))
    (thm 'CljM.any_append '[α :- Type, p :- (=> α Bool), a :- (List α), b :- (List α)]
         '(= Bool (List.any (HAppend.hAppend a b) p) (Bool.or (List.any a p) (List.any b p)))
         '(induction a) '(all_goals (simp_all [List.any])) '(rename_i h t ih) '(cases hp (p h)) '(all_goals (simp_all)))
    (thm 'CljM.all_one '[α :- Type, p :- (=> α Bool), h :- α]
         '(= Bool (List.all (List.cons h (AT-List.nil α)) p) (p h)) '(simp [List.all]))
    (thm 'CljM.any_one '[α :- Type, p :- (=> α Bool), h :- α]
         '(= Bool (List.any (List.cons h (AT-List.nil α)) p) (p h)) '(simp [List.any]))
    ;; `(or a b)` of two Bools as a value: the Bool or
    (thm 'CljM.bool_rec_vbool_or '[c :- Bool, d :- Bool]
         '(= CljM.V (AT-Bool.rec (fn [_ :- Bool] CljM.V) (CljM.V.vbool d) (CljM.V.vbool c) c) (CljM.V.vbool (Bool.or c d)))
         '(cases c) '(all_goals (rfl)))
    (thm 'CljM.bool_rec_same '[α :- Type, x :- α, c :- Bool]
         '(= α (AT-Bool.rec (fn [_ :- Bool] α) x x c) x) '(cases c) '(all_goals (rfl)))
    (thm 'CljM.bool_rec_vset '[a :- CljM.V, b :- CljM.V, c :- Bool]
         '(= CljM.V (AT-Bool.rec (fn [_ :- Bool] CljM.V) (CljM.V.vset a) (CljM.V.vset b) c)
             (CljM.V.vset (AT-Bool.rec (fn [_ :- Bool] CljM.V) a b c)))
         '(cases c) '(all_goals (rfl)))
    (thm 'CljM.bool_rec_lchain '[a :- (List CljM.V), b :- (List CljM.V), c :- Bool]
         '(= CljM.V (AT-Bool.rec (fn [_ :- Bool] CljM.V) (CljM.lchain a) (CljM.lchain b) c)
             (CljM.lchain (AT-Bool.rec (fn [_ :- Bool] (List CljM.V)) a b c)))
         '(cases c) '(all_goals (rfl)))
    (thm 'CljM.all_bool_rec '[α :- Type, p :- (=> α Bool), a :- (List α), b :- (List α), c :- Bool]
         '(= Bool (List.all (AT-Bool.rec (fn [_ :- Bool] (List α)) a b c) p)
             (AT-Bool.rec (fn [_ :- Bool] Bool) (List.all a p) (List.all b p) c))
         '(cases c) '(all_goals (rfl)))
    (thm 'CljM.any_bool_rec '[α :- Type, p :- (=> α Bool), a :- (List α), b :- (List α), c :- Bool]
         '(= Bool (List.any (AT-Bool.rec (fn [_ :- Bool] (List α)) a b c) p)
             (AT-Bool.rec (fn [_ :- Bool] Bool) (List.any a p) (List.any b p) c))
         '(cases c) '(all_goals (rfl)))
    (thm 'CljM.map_bool_rec '[α :- Type, β :- Type, f :- (=> α β), a :- (List α), b :- (List α), c :- Bool]
         '(= (List β) (List.map f (AT-Bool.rec (fn [_ :- Bool] (List α)) a b c))
             (AT-Bool.rec (fn [_ :- Bool] (List β)) (List.map f a) (List.map f b) c))
         '(cases c) '(all_goals (rfl)))
    (thm 'CljM.trav_bool_rec '[α :- Type, β :- Type, f :- (=> α (Option β)), a :- (List α), b :- (List α), c :- Bool]
         '(= (Option (List β)) (CljM.trav f (AT-Bool.rec (fn [_ :- Bool] (List α)) a b c))
             (AT-Bool.rec (fn [_ :- Bool] (Option (List β))) (CljM.trav f a) (CljM.trav f b) c))
         '(cases c) '(all_goals (rfl)))
    (thm 'CljM.length_bool_rec '[α :- Type, a :- (List α), b :- (List α), c :- Bool]
         '(= Nat (List.length (AT-Bool.rec (fn [_ :- Bool] (List α)) a b c))
             (AT-Bool.rec (fn [_ :- Bool] Nat) (List.length a) (List.length b) c))
         '(cases c) '(all_goals (rfl)))]))

(def max-literals
  "The most literals a choice gets these lemmas for: e_eqFm is proved over every pair."
  16)

(defn lits-forms
  "The lemmas of the choice of literals `ls`, its type `ty` (constructors ty.l0 …) and encoder
   `enc` (its equality `enc_eq`)."
  [ls ty enc]
  (let [e (symbol enc)
        eq (symbol (str enc "_eq"))
        ctor #(symbol (str ty ".l" %))
        nm #(symbol (str enc "_" %))
        by-cases (fn [& xs] (concat (map (fn [x] (list 'all_goals (list 'cases x))) xs) ['(all_goals (rfl))]))
        ex (list e 'x)
        ix (map-indexed vector ls)]
    (concat
     [(apply thm (nm "size") ['x :- ty] (list '= 'Nat (list 'CljM.size ex) 1) (by-cases 'x))
      (apply thm (nm "hsafe") ['x :- ty] (list '= 'Bool (list 'CljM.hsafe ex) true) (by-cases 'x))
      (apply thm (nm "exh") ['x :- ty]
             (list '= 'Bool (reduce (fn [acc t] (list 'Bool.or t acc))
                                    (reverse (map (fn [[i _]] (list eq (ctor i) 'x)) ix)))
                   true)
             (by-cases 'x))]
     (for [mode [0 3]]
       (apply thm (nm (str "eqF" mode)) ['n :- 'Nat 'a :- ty 'b :- ty]
              (list '= '(Option Bool) (list 'CljM.eqF '(+ n 1) mode (list e 'a) (list e 'b)) (list 'Option.some (list eq 'a 'b)))
              (by-cases 'a 'b)))
     (for [mode [0 3] [i l] ix
           [side lhs] [["l" (list 'CljM.eqF '(+ n 1) mode (m/encode l) ex)]
                       ["r" (list 'CljM.eqF '(+ n 1) mode ex (m/encode l))]]]
       (apply thm (nm (str "eqF" mode side "_" i)) ['n :- 'Nat 'x :- ty]
              (list '= '(Option Bool) lhs (list 'Option.some (list eq (ctor i) 'x)))
              (by-cases 'x)))
     (for [[i l] ix
           [side lhs] [["eqL" (list 'CljM.eq (m/encode l) ex)] ["eqR" (list 'CljM.eq ex (m/encode l))]]]
       (apply thm (nm (str side "_" i)) ['x :- ty]
              (list '= '(Option CljM.V) lhs (list 'Option.some (list 'CljM.V.vbool (list eq (ctor i) 'x))))
              (by-cases 'x))))))

(defn- lits-of
  "The choices of literals inside value descriptor d (boundary/value-codec's)."
  [d]
  (distinct (filter #(and (vector? %) (= :lits (first %)) (vector? (second %)))
                    (tree-seq coll? seq d))))

(defn- install-forms! [simp-set forms]
  (doseq [f forms :let [n (second f)] :when (not (present? n))]
    (m/eval-forms! [f])
    (swap! state/lean-env attrs/add-to-simp-set simp-set [(str n)])))

(defn- record-keq-form
  "r_keq for the closed record codec c ({:ty :enc :eq}): `=` in hashed mode on two of its
   encodings is `some` of its `:eq`, by simp with the fields' lemmas."
  [{:keys [ty enc eq]}]
  (let [e (symbol enc)]
    (thm (symbol (str enc "_keq")) ['a :- ty 'b :- ty]
         (list '= '(Option Bool) (list 'CljM.keq (list e 'a) (list e 'b)) (list 'Option.some (list (list eq 'a) 'b)))
         (list 'simp [e 'CljM.keq 'CljM.fuel (symbol proof/simp-set)]))))

(defn install!
  "Prove and add to `simp-set` the lemmas for the elements of a set (or the keys of a map)
   of descriptor `d`: each choice of literals' in d, whose codec `codec-of` gives
   ({:ty :enc}), and the generic ones when there is one; r_keq when d is a closed record
   with an `:eq`. A
   record whose r_keq simp does not prove (a field the lemmas do not cover) is left
   without it. Idempotent."
  [simp-set d codec-of]
  (locking #'install!
    (let [ls (filter #(<= (count (second %)) max-literals) (lits-of d))]
      ;; a key of no choice of literals (an Int, a String) answers = as it did: nothing to add
      ;; the generic ones speak of CljM.lchain and trav, which the list library defines
      (when (seq ls) (lists/install! simp-set) (install-forms! simp-set generic-forms))
      (doseq [l ls :let [{:keys [ty enc]} (codec-of l)]]
        (install-forms! simp-set (lits-forms (second l) ty enc))))
    (when (and (= :record (first d)) (= :closed (nth d 2 nil)))
      (let [c (codec-of d)
            f (when (:eq c) (record-keq-form c))]
        (when (and f (not (present? (second f))))
          (proof/ensure-lemmas! "CljM.keq" [(:enc c)])
          (try (install-forms! simp-set [f])
               (catch Exception _ nil)))))))
