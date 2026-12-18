(ns writ.lean.clj-model.lists
  "The model's collection ops on an encoded list, lifted to Lean's lists, so `simp` computes a
   map, filter, fold or count over a list parameter without induction.

   A list parameter crosses the boundary as `CljM.encListC e xs` (writ.lean.clj-model.boundary),
   which `simp` turns into `CljM.lchain (List.map e xs)`: the chain of a Lean `List CljM.V`. The
   chain ops on `lchain ys` are restated on `ys`, through Lean-level traversals that are
   structural recursion on the list:
     CljM.trav f ys      : Option (List β)   every element through `f` (none if one is none)
     CljM.filt p keep ys : Option (List α)   the elements whose test `p` answers `keep`
     CljM.foldL f a ys   : Option CljM.V     a left fold of a model function
   and each traversal fuses with `List.map` (`trav f (map g xs) = trav (fun x => f (g x)) xs`),
   so the element function meets the encoded element (`CljM.posQ (vlong x)`), and simp computes
   it under the binder. A traversal whose element function always answers is a plain list op
   (`trav (fun x => some (h x)) xs = some (map h xs)`). The result decoder is a traversal too
   (`decListC d (lchain ys) = trav d ys`), so map, filter and decode chain: the shape is
   \"decode commutes with the op\", proved once here, for every element function.

   When an element function answers only under a condition simp cannot settle under a binder
   (`(if (< x 1000) (inc x) x)`: its overflow check needs omega), the traversals compose instead
   (`CljM.trav_trav`: a traversal fed into the decoder's is one traversal of the composed
   element function) and `CljM.isSome_trav` says it answers when `List.all` its elements do;
   the default script applies `CljM.all_of_forall`, introduces an element and splits and closes
   it like any scalar goal (proof/lift-tactics).

   A fold whose accumulator stays a boolean or a long answers when one step from any such
   accumulator answers with one (`CljM.foldL_bool`, `CljM.foldL_long`); the default script
   applies them (lift-tactics) and proves the step on an arbitrary accumulator and element.

   Every lemma is a kernel-checked theorem (writ.lean.core/theorem, no sorry, no axiom),
   installed once per environment by `install!` and added to the `clj_model` simp set, except
   `CljM.all_of_forall` and the two fold lemmas, which are applied."
  (:require [clojure.walk :as walk]
            [writ.lean.attrs :as attrs]
            [writ.lean.core :as a]
            [writ.lean.clj-model :as m]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.tactic.proof :as tp]))

(defn at-syms
  "Forms with `AT-x` symbols spelled `@x` (explicit application, which a quoted form cannot
   write: the reader takes `@` for deref)."
  [forms]
  (walk/postwalk (fn [x] (if (and (symbol? x) (.startsWith (name x) "AT-")) (symbol (str "@" (subs (name x) 3))) x))
                 forms))

(def ^:private def-forms
  (at-syms
   '[(writ.lean.core/defn CljM.lchain [ys :- (List CljM.V)] CljM.V
       (match-as ys (List CljM.V) CljM.V (nil CljM.V.vnil) (cons [h t] (CljM.V.vcons h (CljM.lchain t)))))
     (writ.lean.core/defn CljM.trav [α :- Type :implicit, β :- Type :implicit, f :- (=> α (Option β)), xs :- (List α)]
       (Option (List β))
       (match-as xs (List α) (Option (List β))
                 (nil (Option.some (AT-List.nil β)))
                 (cons [h t] (Option.bind (f h) (fn [y :- β] (Option.bind (CljM.trav f t)
                                                                         (fn [r :- (List β)] (Option.some (List.cons y r)))))))))
     ;; filterC's shape: keep `h` when the test's truth is `keep`
     (writ.lean.core/defn CljM.filt [α :- Type :implicit, p :- (=> α (Option Bool)), keep :- Bool, xs :- (List α)]
       (Option (List α))
       (match-as xs (List α) (Option (List α))
                 (nil (Option.some (AT-List.nil α)))
                 (cons [h t] (Option.bind (p h) (fn [q :- Bool] (Option.bind (CljM.filt p keep t)
                                                                            (fn [r :- (List α)]
                                                                              (if q (if keep (Option.some (List.cons h r)) (Option.some r))
                                                                                  (if keep (Option.some r) (Option.some (List.cons h r)))))))))))
     (writ.lean.core/defn CljM.foldL [α :- Type :implicit, f :- (=> CljM.V (=> α (Option CljM.V))), acc :- CljM.V, xs :- (List α)]
       (Option CljM.V)
       (match-as xs (List α) (Option CljM.V)
                 (nil (Option.some acc))
                 (cons [h t] (Option.bind (f acc h) (fn [a2 :- CljM.V] (CljM.foldL f a2 t))))))
     ;; everyC's shape: in order, false at the first falsy answer, the rest not asked
     (writ.lean.core/defn CljM.allL [α :- Type :implicit, f :- (=> α (Option CljM.V)), xs :- (List α)] (Option Bool)
       (match-as xs (List α) (Option Bool)
                 (nil (Option.some true))
                 (cons [h t] (Option.bind (f h) (fn [y :- CljM.V] (if (CljM.truthy y) (CljM.allL f t) (Option.some false)))))))
     ;; someC's shape: in order, the first truthy answer, the rest not asked
     (writ.lean.core/defn CljM.anyL [α :- Type :implicit, f :- (=> α (Option CljM.V)), xs :- (List α)] (Option CljM.V)
       (match-as xs (List α) (Option CljM.V)
                 (nil (Option.some CljM.V.vnil))
                 (cons [h t] (Option.bind (f h) (fn [y :- CljM.V] (if (CljM.truthy y) (Option.some y) (CljM.anyL f t)))))))
     ;; rangeC's numbers: n of them from i by step
     (writ.lean.core/defn CljM.rangeL [i :- Int, step :- Int, n :- Nat] (List Int)
       (match-as n Nat (List Int) (zero (AT-List.nil Int)) (succ [j] (List.cons i (CljM.rangeL (+ i step) step j)))))
     ;; the element at an index, none past the end: List.getD without a default
     (writ.lean.core/defn CljM.idx [α :- Type :implicit, xs :- (List α), k :- Nat] (Option α)
       (match-as xs (List α) (Option α)
                 (nil (AT-Option.none α))
                 (cons [h t] (match-as k Nat (Option α) (zero (Option.some h)) (succ [j] (CljM.idx t j))))))]))

(def ^:private ind
  "The proof of a statement about a list `xs` by induction, each case by simp with `defs`."
  (fn [xs defs] [(list 'induction xs) (list 'all_goals (list 'simp_all (vec defs)))]))

(defn- thm [nm params stmt tactics]
  (list* 'writ.lean.core/theorem nm params stmt tactics))

(def ^:private V 'CljM.V)
(def ^:private LV '(List CljM.V))
(def ^:private OV '(Option CljM.V))

(def lemma-forms
  "[name form simp?] in dependency order."
  (let [tr '[CljM.trav]]
    [;; ── lchain and the chain helpers ──
     ['CljM.lchain_nil (thm 'CljM.lchain_nil [] (list '= V (at-syms '(CljM.lchain (AT-List.nil CljM.V))) 'CljM.V.vnil) '[(rfl)]) true]
     ['CljM.lchain_cons (thm 'CljM.lchain_cons ['h :- V 't :- LV] (list '= V '(CljM.lchain (List.cons h t)) '(CljM.V.vcons h (CljM.lchain t))) '[(rfl)]) true]
     ['CljM.encListC_lchain
      (thm 'CljM.encListC_lchain '[α :- Type, e :- (=> α CljM.V), xs :- (List α)]
           (list '= V '(CljM.encListC e xs) '(CljM.lchain (List.map e xs)))
           (ind 'xs '[CljM.encListC CljM.lchain])) true]
     ['CljM.clen_lchain (thm 'CljM.clen_lchain ['ys :- LV] (list '= 'Nat '(CljM.clen (CljM.lchain ys)) '(List.length ys))
                              '[(induction ys) (all_goals (simp_all [CljM.clen CljM.lchain])) (all_goals (omega))]) true]
     ['CljM.isNil_lchain (thm 'CljM.isNil_lchain ['ys :- LV] (list '= 'Bool '(CljM.isNil (CljM.lchain ys)) '(List.isEmpty ys))
                               '[(cases ys) (all_goals (simp [CljM.isNil CljM.lchain]))]) true]
     ['CljM.hd_lchain (thm 'CljM.hd_lchain ['ys :- LV] (list '= V '(CljM.hd (CljM.lchain ys)) '(Option.getD (List.head? ys) CljM.V.vnil))
                            '[(cases ys) (all_goals (simp [CljM.hd CljM.lchain]))]) true]
     ['CljM.tl_lchain (thm 'CljM.tl_lchain ['ys :- LV] (list '= V '(CljM.tl (CljM.lchain ys)) '(CljM.lchain (List.tail ys)))
                            '[(cases ys) (all_goals (simp [CljM.tl CljM.lchain]))]) true]
     ['CljM.cnth_vnil (thm 'CljM.cnth_vnil ['n :- 'Nat] (list '= V '(CljM.cnth CljM.V.vnil n) 'CljM.V.vnil)
                            '[(induction n) (all_goals (simp_all [CljM.cnth CljM.tl CljM.hd]))]) true]
     ['CljM.cnth_lchain (thm 'CljM.cnth_lchain ['ys :- LV 'n :- 'Nat] (list '= V '(CljM.cnth (CljM.lchain ys) n) '(List.getD ys n CljM.V.vnil))
                              '[(induction ys generalizing n) (all_goals (cases n)) (all_goals (simp_all [CljM.cnth CljM.lchain CljM.hd CljM.tl CljM.cnth_vnil]))]) true]
     ['CljM.appendC_lchain (thm 'CljM.appendC_lchain ['a :- LV 'b :- V] (list '= V '(CljM.appendC (CljM.lchain a) b) '(List.foldr CljM.V.vcons b a))
                                 (ind 'a '[CljM.appendC CljM.lchain])) true]
     ['CljM.foldr_vcons_lchain (thm 'CljM.foldr_vcons_lchain ['a :- LV 'b :- LV]
                                     (list '= V '(List.foldr CljM.V.vcons (CljM.lchain b) a) '(CljM.lchain (HAppend.hAppend a b)))
                                     (ind 'a '[CljM.lchain List.foldr])) true]
     ;; an `if` a right side leaves as `Bool.rec` on a decision: once simp decides it (two
     ;; keyword literals compared), the branch (simp has no iota for Bool.rec)
     ['CljM.bool_rec_false (thm 'CljM.bool_rec_false '[α :- Type, a :- α, b :- α]
                                (list '= 'α (at-syms '(AT-Bool.rec (fn [_ :- Bool] α) a b false)) 'a) '[(rfl)]) true]
     ['CljM.bool_rec_true (thm 'CljM.bool_rec_true '[α :- Type, a :- α, b :- α]
                               (list '= 'α (at-syms '(AT-Bool.rec (fn [_ :- Bool] α) a b true)) 'b) '[(rfl)]) true]
     ;; `Option.getD` of a constructor (a map lookup's answer, a destructured key)
     ['CljM.getD_some (thm 'CljM.getD_some '[α :- Type, a :- α, d :- α] (list '= 'α '(Option.getD (Option.some a) d) 'a) '[(rfl)]) true]
     ['CljM.getD_none (thm 'CljM.getD_none '[α :- Type, d :- α] (list '= 'α (at-syms '(Option.getD (AT-Option.none α) d)) 'd) '[(rfl)]) true]
     ;; Init has no `List.length_map`: a count of a mapped list is the list's count
     ['CljM.length_map (thm 'CljM.length_map '[α :- Type, β :- Type, f :- (=> α β), xs :- (List α)]
                            (list '= 'Nat '(List.length (List.map f xs)) '(List.length xs))
                            '[(induction xs) (all_goals (simp_all [List.map List.length]))]) true]
     ;; ── traversals: their equations, fusion with map, the total case ──
     ['CljM.trav_nil (thm 'CljM.trav_nil '[α :- Type, β :- Type, f :- (=> α (Option β))]
                          (list '= '(Option (List β)) (at-syms '(CljM.trav f (AT-List.nil α))) (at-syms '(Option.some (AT-List.nil β)))) '[(rfl)]) true]
     ['CljM.trav_cons (thm 'CljM.trav_cons '[α :- Type, β :- Type, f :- (=> α (Option β)), h :- α, t :- (List α)]
                           (list '= '(Option (List β)) '(CljM.trav f (List.cons h t))
                                 '(Option.bind (f h) (fn [y :- β] (Option.bind (CljM.trav f t) (fn [r :- (List β)] (Option.some (List.cons y r)))))))
                           '[(rfl)]) true]
     ['CljM.trav_map (thm 'CljM.trav_map '[α :- Type, β :- Type, γ :- Type, f :- (=> β (Option γ)), g :- (=> α β), xs :- (List α)]
                          (list '= '(Option (List γ)) '(CljM.trav f (List.map g xs)) '(CljM.trav (fn [x :- α] (f (g x))) xs))
                          (ind 'xs tr)) true]
     ['CljM.trav_some (thm 'CljM.trav_some '[α :- Type, β :- Type, h :- (=> α β), xs :- (List α)]
                           (list '= '(Option (List β)) '(CljM.trav (fn [x :- α] (Option.some (h x))) xs) '(Option.some (List.map h xs)))
                           (ind 'xs tr)) true]
     ;; a traversal fed into another: one traversal of the composed element function
     ['CljM.trav_trav (thm 'CljM.trav_trav '[α :- Type, β :- Type, γ :- Type, f :- (=> α (Option β)), g :- (=> β (Option γ)), xs :- (List α)]
                           (list '= '(Option (List γ)) '(Option.bind (CljM.trav f xs) (fn [r :- (List β)] (CljM.trav g r)))
                                 '(CljM.trav (fn [x :- α] (Option.bind (f x) g)) xs))
                           '[(induction xs) (simp [CljM.trav]) (rename_i h t ih)
                             (simp [CljM.trav Option.bind_assoc])
                             (cases hf (f h)) (simp) (rename_i y) (simp)
                             (cases hg (g y)) (simp) (cases ht (CljM.trav f t)) (simp) (simp)
                             (rw [<- ih]) (simp [Option.bind_assoc])]) true]
     ['CljM.trav_trav_bind (thm 'CljM.trav_trav_bind '[α :- Type, β :- Type, γ :- Type, δ :- Type, f :- (=> α (Option β)), g :- (=> β (Option γ)),
                                                       k :- (=> (List γ) (Option δ)), xs :- (List α)]
                                (list '= '(Option δ) '(Option.bind (CljM.trav f xs) (fn [r :- (List β)] (Option.bind (CljM.trav g r) k)))
                                      '(Option.bind (CljM.trav (fn [x :- α] (Option.bind (f x) g)) xs) k))
                                '[(rw [<- CljM.trav_trav]) (simp [Option.bind_assoc])]) true]
     ;; does a traversal answer? when every element does
     ['CljM.isSome_trav (thm 'CljM.isSome_trav '[α :- Type, β :- Type, f :- (=> α (Option β)), xs :- (List α)]
                             (list '= 'Bool '(Option.isSome (CljM.trav f xs)) '(List.all xs (fn [x :- α] (Option.isSome (f x)))))
                             '[(induction xs) (simp [CljM.trav]) (rename_i h t ih)
                               (cases hf (f h)) (all_goals (cases ht (CljM.trav f t)))
                               (all_goals (simp_all [CljM.trav Option.bind List.all Option.isSome]))]) true]
     ;; applied by the default script: every element, so any element of xs
     ['CljM.all_of_forall (thm 'CljM.all_of_forall '[α :- Type, p :- (=> α Bool), xs :- (List α), h :- (forall [x α] (= Bool (p x) true))]
                               (list '= 'Bool '(List.all xs p) 'true)
                               '[(induction xs) (all_goals (simp_all [List.all]))]) false]
     ['CljM.isSome_bind_some (thm 'CljM.isSome_bind_some '[α :- Type, β :- Type, o :- (Option α), k :- (=> α β)]
                                  (list '= 'Bool '(Option.isSome (Option.bind o (fn [r :- α] (Option.some (k r))))) '(Option.isSome o))
                                  '[(cases o) (all_goals (simp))]) true]
     ['CljM.mapC_lchain (thm 'CljM.mapC_lchain ['f :- '(=> CljM.V (Option CljM.V)) 'ys :- LV]
                             (list '= OV '(CljM.mapC f (CljM.lchain ys))
                                   '(Option.bind (CljM.trav f ys) (fn [r :- (List CljM.V)] (Option.some (CljM.lchain r)))))
                             (ind 'ys '[CljM.mapC CljM.lchain CljM.trav Option.bind_assoc])) true]
     ['CljM.decListC_lchain (thm 'CljM.decListC_lchain '[α :- Type, d :- (=> CljM.V (Option α)), ys :- (List CljM.V)]
                                 (list '= '(Option (List α)) '(CljM.decListC d (CljM.lchain ys)) '(CljM.trav d ys))
                                 (ind 'ys '[CljM.decListC CljM.lchain CljM.trav])) true]
     ['CljM.filt_nil (thm 'CljM.filt_nil '[α :- Type, p :- (=> α (Option Bool)), keep :- Bool]
                          (list '= '(Option (List α)) (at-syms '(CljM.filt p keep (AT-List.nil α))) (at-syms '(Option.some (AT-List.nil α)))) '[(rfl)]) true]
     ['CljM.filt_cons (thm 'CljM.filt_cons '[α :- Type, p :- (=> α (Option Bool)), keep :- Bool, h :- α, t :- (List α)]
                           (list '= '(Option (List α)) '(CljM.filt p keep (List.cons h t))
                                 '(Option.bind (p h) (fn [q :- Bool] (Option.bind (CljM.filt p keep t)
                                                                                 (fn [r :- (List α)]
                                                                                   (if q (if keep (Option.some (List.cons h r)) (Option.some r))
                                                                                       (if keep (Option.some r) (Option.some (List.cons h r)))))))))
                           '[(rfl)]) true]
     ['CljM.filt_map (thm 'CljM.filt_map '[α :- Type, β :- Type, p :- (=> β (Option Bool)), keep :- Bool, g :- (=> α β), xs :- (List α)]
                          (list '= '(Option (List β)) '(CljM.filt p keep (List.map g xs))
                                '(Option.bind (CljM.filt (fn [x :- α] (p (g x))) keep xs) (fn [r :- (List α)] (Option.some (List.map g r)))))
                          '[(induction xs) (simp [CljM.filt]) (rename_i h t ih)
                            (simp [CljM.filt ih Option.bind_assoc])
                            (cases hp (p (g h))) (simp) (rename_i q)
                            (cases ho (CljM.filt (fn [x :- α] (p (g x))) keep t)) (simp)
                            (cases q) (all_goals (cases keep)) (all_goals (simp_all))]) true]
     ['CljM.filt_some_true (thm 'CljM.filt_some_true '[α :- Type, b :- (=> α Bool), xs :- (List α)]
                                (list '= '(Option (List α)) '(CljM.filt (fn [x :- α] (Option.some (b x))) true xs) '(Option.some (List.filter b xs)))
                                '[(induction xs) (all_goals (simp_all [CljM.filt List.filter])) (all_goals (split_ifs)) (all_goals (simp_all))]) true]
     ['CljM.filt_some_false (thm 'CljM.filt_some_false '[α :- Type, b :- (=> α Bool), xs :- (List α)]
                                 (list '= '(Option (List α)) '(CljM.filt (fn [x :- α] (Option.some (b x))) false xs)
                                       '(Option.some (List.filter (fn [x :- α] (Bool.not (b x))) xs)))
                                 '[(induction xs) (all_goals (simp_all [CljM.filt List.filter])) (all_goals (split_ifs)) (all_goals (simp_all))]) true]
     ['CljM.filterC_lchain (thm 'CljM.filterC_lchain ['f :- '(=> CljM.V (Option CljM.V)) 'keep :- 'Bool 'ys :- LV]
                                (list '= OV '(CljM.filterC f keep (CljM.lchain ys))
                                      '(Option.bind (CljM.filt (fn [y :- CljM.V] (Option.map CljM.truthy (f y))) keep ys)
                                                    (fn [r :- (List CljM.V)] (Option.some (CljM.lchain r)))))
                                '[(induction ys) (simp [CljM.filterC CljM.lchain CljM.filt]) (rename_i h t ih)
                                  (simp [CljM.filterC CljM.lchain CljM.filt ih Option.bind_assoc])
                                  (cases hp (f h)) (simp) (rename_i q)
                                  (cases ho (CljM.filt (fn [y :- CljM.V] (Option.map CljM.truthy (f y))) keep t)) (simp)
                                  (cases hq (CljM.truthy q)) (all_goals (cases keep)) (all_goals (simp_all))]) true]
     ;; ── folds ──
     ['CljM.foldL_nil (thm 'CljM.foldL_nil '[α :- Type, f :- (=> CljM.V (=> α (Option CljM.V))), a :- CljM.V]
                           (list '= OV (at-syms '(CljM.foldL f a (AT-List.nil α))) '(Option.some a)) '[(rfl)]) true]
     ['CljM.foldL_cons (thm 'CljM.foldL_cons '[α :- Type, f :- (=> CljM.V (=> α (Option CljM.V))), a :- CljM.V, h :- α, t :- (List α)]
                            (list '= OV '(CljM.foldL f a (List.cons h t)) '(Option.bind (f a h) (fn [a2 :- CljM.V] (CljM.foldL f a2 t))))
                            '[(rfl)]) true]
     ['CljM.foldC_lchain (thm 'CljM.foldC_lchain ['f :- '(=> CljM.V (=> CljM.V (Option CljM.V))) 'a :- V 'ys :- LV]
                              (list '= OV '(CljM.foldC f a (CljM.lchain ys)) '(CljM.foldL f a ys))
                              '[(induction ys generalizing a) (all_goals (simp_all [CljM.foldC CljM.lchain CljM.foldL]))]) true]
     ['CljM.foldL_map (thm 'CljM.foldL_map '[α :- Type, β :- Type, f :- (=> CljM.V (=> β (Option CljM.V))), g :- (=> α β), a :- CljM.V, xs :- (List α)]
                           (list '= OV '(CljM.foldL f a (List.map g xs)) '(CljM.foldL (fn [b :- CljM.V, x :- α] (f b (g x))) a xs))
                           '[(induction xs generalizing a) (all_goals (simp_all [CljM.foldL]))]) true]
     ;; a fold whose accumulator stays a boolean (a long): it answers when each step from any
     ;; boolean (long) accumulator answers with one. Applied, not simp lemmas.
     ['CljM.foldL_bool (thm 'CljM.foldL_bool '[α :- Type, f :- (=> CljM.V (=> α (Option CljM.V))), xs :- (List α), b :- Bool,
                                                hs :- (forall [c Bool, x α] (= Bool (Option.isSome (Option.bind (f (CljM.V.vbool c) x) CljM.decBool)) true))]
                            (list '= 'Bool '(Option.isSome (Option.bind (CljM.foldL f (CljM.V.vbool b) xs) CljM.decBool)) 'true)
                            '[(induction xs generalizing b) (simp [CljM.foldL CljM.decBool]) (rename_i x t ih)
                              (have hx := (hs b x)) (clear hs) (revert hx) (rw [CljM.foldL_cons])
                              (cases hf (f (CljM.V.vbool b) x)) (simp [Option.bind Option.isSome]) (rename_i v) (cases v)
                              (all_goals (intro hx))
                              (all_goals (first (exact (ih _)) (simp [Option.bind CljM.decBool Option.isSome] at hx)))]) false]
     ['CljM.foldL_long (thm 'CljM.foldL_long '[α :- Type, f :- (=> CljM.V (=> α (Option CljM.V))), xs :- (List α), i :- Int,
                                                hs :- (forall [j Int, x α] (= Bool (Option.isSome (Option.bind (f (CljM.V.vlong j) x) CljM.decInt)) true))]
                            (list '= 'Bool '(Option.isSome (Option.bind (CljM.foldL f (CljM.V.vlong i) xs) CljM.decInt)) 'true)
                            '[(induction xs generalizing i) (simp [CljM.foldL CljM.decInt]) (rename_i x t ih)
                              (have hx := (hs i x)) (clear hs) (revert hx) (rw [CljM.foldL_cons])
                              (cases hf (f (CljM.V.vlong i) x)) (simp [Option.bind Option.isSome]) (rename_i v) (cases v)
                              (all_goals (intro hx))
                              (all_goals (first (exact (ih _)) (simp [Option.bind CljM.decInt Option.isSome] at hx)))]) false]
     ;; ── every? and some over a list, a range, an index ──
     ;; an `if` whose two branches answer: the answer of an `if`
     ['CljM.bool_rec_some (thm 'CljM.bool_rec_some '[α :- Type, a :- α, b :- α, c :- Bool]
                               (list '= '(Option α) (at-syms '(AT-Bool.rec (fn [_ :- Bool] (Option α)) (Option.some a) (Option.some b) c))
                                     (at-syms '(Option.some (AT-Bool.rec (fn [_ :- Bool] α) a b c))))
                               '[(cases c) (all_goals (rfl))]) true]
     ['CljM.everyC_lchain (thm 'CljM.everyC_lchain '[f :- (=> CljM.V (Option CljM.V)), ys :- (List CljM.V)]
                               (list '= OV '(CljM.everyC f (CljM.lchain ys)) '(Option.bind (CljM.allL f ys) (fn [b :- Bool] (Option.some (CljM.V.vbool b)))))
                               '[(induction ys) (simp [CljM.everyC CljM.lchain CljM.allL]) (rename_i h t ih)
                                 (simp [CljM.everyC CljM.lchain CljM.allL]) (cases hf (f h)) (simp) (rename_i y) (simp)
                                 (cases ht (CljM.truthy y)) (all_goals (simp_all))]) true]
     ['CljM.allL_map (thm 'CljM.allL_map '[α :- Type, β :- Type, f :- (=> β (Option CljM.V)), g :- (=> α β), xs :- (List α)]
                          (list '= '(Option Bool) '(CljM.allL f (List.map g xs)) '(CljM.allL (fn [x :- α] (f (g x))) xs))
                          '[(induction xs) (all_goals (simp_all [CljM.allL List.map]))]) true]
     ['CljM.allL_some (thm 'CljM.allL_some '[α :- Type, h :- (=> α CljM.V), xs :- (List α)]
                           (list '= '(Option Bool) '(CljM.allL (fn [x :- α] (Option.some (h x))) xs)
                                 '(Option.some (List.all xs (fn [x :- α] (CljM.truthy (h x))))))
                           '[(induction xs) (simp [CljM.allL List.all]) (rename_i a t ih) (simp [CljM.allL List.all])
                             (cases hy (CljM.truthy (h a))) (all_goals (simp_all))]) true]
     ['CljM.someC_lchain (thm 'CljM.someC_lchain '[f :- (=> CljM.V (Option CljM.V)), ys :- (List CljM.V)]
                              (list '= OV '(CljM.someC f (CljM.lchain ys)) '(CljM.anyL f ys))
                              '[(induction ys) (all_goals (simp_all [CljM.someC CljM.lchain CljM.anyL]))]) true]
     ['CljM.anyL_map (thm 'CljM.anyL_map '[α :- Type, β :- Type, f :- (=> β (Option CljM.V)), g :- (=> α β), xs :- (List α)]
                          (list '= OV '(CljM.anyL f (List.map g xs)) '(CljM.anyL (fn [x :- α] (f (g x))) xs))
                          '[(induction xs) (all_goals (simp_all [CljM.anyL List.map]))]) true]
     ['CljM.anyL_some (thm 'CljM.anyL_some '[α :- Type, h :- (=> α CljM.V), xs :- (List α)]
                           (list '= OV '(CljM.anyL (fn [x :- α] (Option.some (h x))) xs)
                                 '(Option.some (CljM.firstTruthy (CljM.lchain (List.map h xs)))))
                           '[(induction xs) (simp [CljM.anyL List.map CljM.lchain CljM.firstTruthy]) (rename_i a t ih)
                             (simp [CljM.anyL List.map CljM.lchain CljM.firstTruthy]) (cases hy (CljM.truthy (h a))) (all_goals (simp_all))]) true]
     ['CljM.truthy_firstTruthy_lchain (thm 'CljM.truthy_firstTruthy_lchain '[ys :- (List CljM.V)]
                                           (list '= 'Bool '(CljM.truthy (CljM.firstTruthy (CljM.lchain ys))) '(List.any ys (fn [y :- CljM.V] (CljM.truthy y))))
                                           '[(induction ys) (simp [CljM.firstTruthy CljM.lchain List.any CljM.truthy]) (rename_i a t ih)
                                             (simp [CljM.firstTruthy CljM.lchain List.any]) (cases hy (CljM.truthy a)) (all_goals (simp_all))]) true]
     ['CljM.any_map (thm 'CljM.any_map '[α :- Type, β :- Type, p :- (=> β Bool), g :- (=> α β), xs :- (List α)]
                         (list '= 'Bool '(List.any (List.map g xs) p) '(List.any xs (fn [x :- α] (p (g x)))))
                         '[(induction xs) (all_goals (simp_all [List.any List.map]))]) true]
     ['CljM.all_map (thm 'CljM.all_map '[α :- Type, β :- Type, p :- (=> β Bool), g :- (=> α β), xs :- (List α)]
                         (list '= 'Bool '(List.all (List.map g xs) p) '(List.all xs (fn [x :- α] (p (g x)))))
                         '[(induction xs) (all_goals (simp_all [List.all List.map]))]) true]
     ['CljM.rangeC_lchain (thm 'CljM.rangeC_lchain '[i :- Int, step :- Int, n :- Nat]
                               (list '= 'CljM.V '(CljM.rangeC i step n) '(CljM.lchain (List.map CljM.V.vlong (CljM.rangeL i step n))))
                               '[(induction n generalizing i) (all_goals (simp_all [CljM.rangeC CljM.rangeL CljM.lchain List.map]))]) true]
     ;; an element by its index
     ['CljM.getD_idx (thm 'CljM.getD_idx '[α :- Type, l :- (List α), k :- Nat, d :- α]
                          (list '= 'α '(List.getD l k d) '(Option.getD (CljM.idx l k) d))
                          '[(induction l generalizing k) (all_goals (cases k)) (rfl) (rfl) (rfl) (rename_i h t ih j) (exact (ih j))]) true]
     ['CljM.idx_map (thm 'CljM.idx_map '[α :- Type, β :- Type, f :- (=> α β), xs :- (List α), k :- Nat]
                         (list '= '(Option β) '(CljM.idx (List.map f xs) k) '(Option.map f (CljM.idx xs k)))
                         '[(induction xs generalizing k) (all_goals (cases k)) (all_goals (simp_all [List.map CljM.idx]))]) true]
     ['CljM.idx_set (thm 'CljM.idx_set '[α :- Type, l :- (List α), n :- Nat, v :- α, k :- Nat]
                         (list '= '(Option α) '(CljM.idx (List.set l n v) k)
                               '(if (Bool.and (== n k) (< k (List.length l))) (Option.some v) (CljM.idx l k)))
                         '[(induction l generalizing n k) (all_goals (cases n)) (all_goals (cases k))
                           (all_goals (simp_all [List.set CljM.idx List.length])) (all_goals (try (split_ifs)))
                           (all_goals (try (simp_all))) (all_goals (try (omega)))]) true]
     ['CljM.idx_eq_none (thm 'CljM.idx_eq_none '[α :- Type, l :- (List α), k :- Nat]
                             (list '= 'Prop (at-syms '(= (Option α) (CljM.idx l k) (AT-Option.none α))) '(<= (List.length l) k))
                             '[(induction l generalizing k) (all_goals (cases k)) (all_goals (simp_all [CljM.idx List.length])) (all_goals (omega))]) true]
     ['CljM.length_set (thm 'CljM.length_set '[α :- Type, l :- (List α), n :- Nat, v :- α]
                            (list '= 'Nat '(List.length (List.set l n v)) '(List.length l))
                            '[(induction l generalizing n) (all_goals (cases n)) (all_goals (simp_all [List.set List.length]))]) true]
     ;; assoc on a vector: the element replaced, or one more at the end
     ['CljM.assocN_lchain (thm 'CljM.assocN_lchain '[ys :- (List CljM.V), n :- Nat, v :- CljM.V]
                               (list '= OV '(CljM.assocN (CljM.lchain ys) n v)
                                     (at-syms '(if (< n (List.length ys)) (Option.some (CljM.lchain (List.set ys n v)))
                                                   (if (== n (List.length ys))
                                                     (Option.some (CljM.lchain (HAppend.hAppend ys (List.cons v (AT-List.nil CljM.V)))))
                                                     (AT-Option.none CljM.V)))))
                               '[(induction ys generalizing n) (all_goals (cases n))
                                 (all_goals (simp_all [CljM.assocN CljM.lchain List.set List.length]))
                                 (all_goals (split_ifs)) (all_goals (simp_all)) (all_goals (omega))]) true]]))

(defn- present? [n] (some? (env/lookup @state/lean-env (name/from-string (str n)))))

(defn- ready?
  "Are the constants a lemma speaks of defined? (`decListC` comes with the first List codec.)"
  [form]
  (every? present? (filter #(and (symbol? %) (re-find #"^CljM\.[a-z][A-Za-z]*C$" (str %))) (flatten (seq form)))))

(defn install!
  "Define the traversals and prove the lemmas not yet in the env whose constants are defined,
   adding the simp ones to `simp-set`. Idempotent; a lemma waiting for a codec is proved on a
   later call."
  [simp-set]
  (locking #'install!
    (when-not (present? "CljM.foldL")
      (m/eval-forms! def-forms)
      ;; a chain of binds reassociated, so an op's continuation meets the next op
      ;; (`bind (trav f xs) (fun r => trav g r)`, CljM.trav_trav)
      (swap! state/lean-env attrs/add-to-simp-set simp-set ["Option.bind_assoc"]))
    (doseq [[n form simp?] lemma-forms
            :when (and (not (present? n)) (ready? form))]
      (m/eval-forms! [form])
      (when simp? (swap! state/lean-env attrs/add-to-simp-set simp-set [(str n)]))))
  :installed)

;; ── The tactic clj_model_lift ───────────────────────────────────────────────────────────

(defn- mentions?
  "Does `x` mention a constant whose name `n?` accepts (a string: that name)?"
  [x n?]
  (let [seen (java.util.IdentityHashMap.)]
    (letfn [(walk [x]
              (when-not (.containsKey seen x)
                (.put seen x true)
                (case (e/tag x)
                  :const (let [s (name/->string (e/const-name x))] (if (string? n?) (= n? s) (boolean (n? s))))
                  :app (or (walk (e/app-fn x)) (walk (e/app-arg x)))
                  :lam (or (walk (e/lam-type x)) (walk (e/lam-body x)))
                  :forall (or (walk (e/forall-type x)) (walk (e/forall-body x)))
                  false)))]
      (boolean (walk x)))))

(defn- lift-tactic
  "`clj_model_lift`: a goal `List.all xs p = true` by `CljM.all_of_forall`, a goal over a
   `CljM.foldL` by `CljM.foldL_bool` or `CljM.foldL_long`. Any other goal is refused without
   trying: applying a lemma to a goal of another shape makes the unifier unfold whatever the
   goal holds (a `CljM.fix<k>` through its fuel)."
  [ps _]
  (let [g (tp/current-goal ps)
        _ (when-not g (throw (ex-info "Tactic error: clj_model_lift: no goals" {:kind :tactic-error})))
        ty (:type g)
        [h args] (e/get-app-fn-args ty)
        lhs (when (and (e/const? h) (= "Eq" (name/->string (e/const-name h))) (= 3 (count args))) (nth args 1))
        lhs-head (some-> lhs e/get-app-fn)]
    (cond
      (and lhs-head (e/const? lhs-head) (= "List.all" (name/->string (e/const-name lhs-head))))
      (a/run-tactic ps '(apply CljM.all_of_forall))
      (and lhs (mentions? lhs "CljM.foldL") (not (mentions? lhs #(re-matches #"CljM\.fix\d" %))))
      (a/run-tactic ps '(first (apply CljM.foldL_bool) (apply CljM.foldL_long)))
      :else (throw (ex-info "Tactic error: clj_model_lift: not a list goal" {:kind :tactic-error})))))

(a/register-tactic! 'clj_model_lift lift-tactic)
