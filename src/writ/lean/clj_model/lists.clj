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
            [writ.lean.tactic.basic :as basic]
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
                 (cons [h t] (match-as k Nat (Option α) (zero (Option.some h)) (succ [j] (CljM.idx t j))))))
     ;; allL and anyL by another name, which no lemma rewrites: what `CljM.allL_split` leaves
     ;; when some element does not answer
     (writ.lean.core/defn CljM.allLx [α :- Type :implicit, f :- (=> α (Option CljM.V)), xs :- (List α)] (Option Bool) (CljM.allL f xs))
     (writ.lean.core/defn CljM.anyLx [α :- Type :implicit, f :- (=> α (Option CljM.V)), xs :- (List α)] (Option CljM.V) (CljM.anyL f xs))
     ;; (= :k v): v the keyword :k
     (writ.lean.core/defn CljM.kwEqB [s :- String, v :- CljM.V] Bool
       (match-as v CljM.V Bool (vkw [t] (== s t)) (_ false)))]))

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
     ;; an `if` a right side leaves as `Bool.rec` on a decision, once simp decides it (two
     ;; keyword literals compared), is its branch: simp's reduceBoolRec takes it
     ;; (writ.lean.tactic.simp/reduce-bool-rec). Not simp lemmas: the discrimination tree keys
     ;; a left side by its reduced form, and these reduce to the branch, a variable, so as simp
     ;; lemmas they were candidates at every subterm simp visited, and failed there (half of
     ;; ewd840-n's rank obligations' first simp, writ-c7d.90)
     ['CljM.bool_rec_false (thm 'CljM.bool_rec_false '[α :- Type, a :- α, b :- α]
                                (list '= 'α (at-syms '(AT-Bool.rec (fn [_ :- Bool] α) a b false)) 'a) '[(rfl)]) false]
     ['CljM.bool_rec_true (thm 'CljM.bool_rec_true '[α :- Type, a :- α, b :- α]
                               (list '= 'α (at-syms '(AT-Bool.rec (fn [_ :- Bool] α) a b true)) 'b) '[(rfl)]) false]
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
     ;; every? over a collection of unknown order maps the test over all of it first
     ;; (colls: CljM.every), then reads each answer's truthiness
     ['CljM.allTruthy_lchain (thm 'CljM.allTruthy_lchain '[ys :- (List CljM.V)]
                                  '(= Bool (CljM.allTruthy (CljM.lchain ys)) (List.all ys (fn [y :- CljM.V] (CljM.truthy y))))
                                  '[(induction ys) (all_goals (simp_all [CljM.allTruthy CljM.lchain List.all]))]) true]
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
                                 (all_goals (split_ifs)) (all_goals (simp_all)) (all_goals (omega))]) true]
     ;; ── every? and some whose test may not answer, pointwise ──
     ['CljM.all_true (thm 'CljM.all_true '[α :- Type, xs :- (List α)] '(= Bool (List.all xs (fn [x :- α] true)) true)
                          '[(induction xs) (all_goals (simp_all [List.all]))]) true]
     ['CljM.allL_total (thm 'CljM.allL_total '[α :- Type, f :- (=> α (Option CljM.V)), xs :- (List α), h :- (= Bool (List.all xs (fn [x :- α] (Option.isSome (f x)))) true)]
                            '(= (Option Bool) (CljM.allL f xs) (Option.some (List.all xs (fn [x :- α] (CljM.truthy (Option.getD (f x) CljM.V.vnil))))))
                            '[(induction xs) (simp [CljM.allL List.all]) (rename_i a t ih) (cases hf (f a)) (simp_all [List.all]) (rename_i y)
                              (simp_all [CljM.allL List.all]) (cases ht (CljM.truthy y)) (all_goals (simp_all))]) false]
     ;; every? answers the truthiness of each element when each answers; else allLx, which a
     ;; branch that knows some element does not answer has to refute
     ['CljM.allL_split (thm 'CljM.allL_split '[α :- Type, f :- (=> α (Option CljM.V)), xs :- (List α)]
                            '(= (Option Bool) (CljM.allL f xs)
                                (if (List.all xs (fn [x :- α] (Option.isSome (f x))))
                                  (Option.some (List.all xs (fn [x :- α] (CljM.truthy (Option.getD (f x) CljM.V.vnil)))))
                                  (CljM.allLx f xs)))
                            '[(cases hc (List.all xs (fn [x :- α] (Option.isSome (f x))))) (rfl) (exact (CljM.allL_total _ f xs hc))]) true]
     ['CljM.anyL_total (thm 'CljM.anyL_total '[α :- Type, f :- (=> α (Option CljM.V)), xs :- (List α), h :- (= Bool (List.all xs (fn [x :- α] (Option.isSome (f x)))) true)]
                            '(= (Option CljM.V) (CljM.anyL f xs) (Option.some (CljM.firstTruthy (CljM.lchain (List.map (fn [x :- α] (Option.getD (f x) CljM.V.vnil)) xs)))))
                            '[(induction xs) (simp [CljM.anyL List.map CljM.lchain CljM.firstTruthy]) (rename_i a t ih) (cases hf (f a)) (simp_all [List.all]) (rename_i y)
                              (simp_all [CljM.anyL List.all List.map CljM.lchain CljM.firstTruthy]) (cases ht (CljM.truthy y)) (all_goals (simp_all))]) false]
     ['CljM.anyL_split (thm 'CljM.anyL_split '[α :- Type, f :- (=> α (Option CljM.V)), xs :- (List α)]
                            '(= (Option CljM.V) (CljM.anyL f xs)
                                (if (List.all xs (fn [x :- α] (Option.isSome (f x))))
                                  (Option.some (CljM.firstTruthy (CljM.lchain (List.map (fn [x :- α] (Option.getD (f x) CljM.V.vnil)) xs))))
                                  (CljM.anyLx f xs)))
                            '[(cases hc (List.all xs (fn [x :- α] (Option.isSome (f x))))) (rfl) (exact (CljM.anyL_total _ f xs hc))]) true]
     ;; every? and some over a list as statements of each index (clj_model_pointwise)
     ['CljM.all_idx (thm 'CljM.all_idx '[α :- Type, p :- (=> α Bool), l :- (List α)]
                         (list '= 'Prop '(= Bool (List.all l p) true) '(forall [k Nat] (= Bool (Option.all p (CljM.idx l k)) true)))
                         '[(induction l) (simp [List.all CljM.idx Option.all]) (rename_i h t ih)
                           (apply propext) (constructor)
                           (intro H k) (cases k) (simp_all [List.all CljM.idx Option.all]) (rename_i j) (simp_all [List.all CljM.idx Option.all])
                           (intro H) (have h0 := (H 0)) (simp [CljM.idx Option.all] at h0) (simp [List.all h0]) (rw [ih]) (intro j) (exact (H (+ j 1)))]) false]
     ['CljM.any_idx (thm 'CljM.any_idx '[α :- Type, p :- (=> α Bool), l :- (List α)]
                         (list '= 'Prop '(= Bool (List.any l p) true) '(Exists (fn [k :- Nat] (= Bool (Option.any p (CljM.idx l k)) true))))
                         '[(induction l) (simp [List.any CljM.idx Option.any]) (rename_i h t ih)
                           (apply propext) (constructor)
                           (intro H) (cases hp (p h)) (simp [List.any hp] at H) (rw [ih] at H) (obtain [j hj] := H) (refine' (Exists.intro (+ j 1) _)) (exact hj)
                           (refine' (Exists.intro 0 _)) (simp [CljM.idx Option.any hp])
                           (intro H) (obtain [k hk] := H) (cases k) (simp_all [List.any CljM.idx Option.any]) (rename_i j) (simp [List.any]) (cases hp (p h)) (simp) (rw [ih]) (refine' (Exists.intro j _)) (exact hk) (simp)]) false]
     ['CljM.all_false (thm 'CljM.all_false '[α :- Type, p :- (=> α Bool), l :- (List α)]
                           (list '= 'Prop '(= Bool (List.all l p) false) '(= Bool (List.any l (fn [x :- α] (Bool.not (p x)))) true))
                           '[(induction l) (simp [List.all List.any]) (rename_i h t ih) (cases hp (p h)) (all_goals (simp_all [List.all List.any]))]) false]
     ['CljM.any_false (thm 'CljM.any_false '[α :- Type, p :- (=> α Bool), l :- (List α)]
                           (list '= 'Prop '(= Bool (List.any l p) false) '(= Bool (List.all l (fn [x :- α] (Bool.not (p x)))) true))
                           '[(induction l) (simp [List.all List.any]) (rename_i h t ih) (cases hp (p h)) (all_goals (simp_all [List.all List.any]))]) false]
     ['CljM.idx_rangeL (thm 'CljM.idx_rangeL '[i :- Int, s :- Int, n :- Nat, k :- Nat]
                            (list '= '(Option Int) '(CljM.idx (CljM.rangeL i s n) k) (at-syms '(if (< k n) (Option.some (+ i (* s (Int.ofNat k)))) (AT-Option.none Int))))
                            '[(induction n generalizing i k) (cases k) (rfl) (rfl) (rename_i m ih) (cases k) (simp [CljM.rangeL CljM.idx]) (rename_i j)
                              (simp only [CljM.rangeL CljM.idx]) (rw [ih]) (split_ifs) (all_goals (try (omega))) (all_goals (try (rfl)))
                              (simp only [Nat.succ_eq_add_one Int.ofNat_eq_natCast Int.natCast_add Int.natCast_one Int.mul_add Int.mul_one]) (simp) (omega)]) false]
     ['CljM.zero_one_mul (thm 'CljM.zero_one_mul '[x :- Int] '(= Int (+ 0 (* 1 x)) x) '[(omega)]) true]
     ['CljM.natAbs_one (thm 'CljM.natAbs_one [] '(= Nat (Int.natAbs 1) 1) '[(rfl)]) true]
     ['CljM.div_one (thm 'CljM.div_one '[n :- Nat] '(= Nat (Nat.div n 1) n) '[(exact (Nat.div_one n))]) true]
     ['CljM.oany_rangeL (thm 'CljM.oany_rangeL '[p :- (=> Int Bool), i :- Int, s :- Int, n :- Nat, k :- Nat]
                             '(= Bool (Option.any p (CljM.idx (CljM.rangeL i s n) k)) (Bool.and (Nat.blt k n) (p (+ i (* s (Int.ofNat k))))))
                             '[(rw [CljM.idx_rangeL]) (split_ifs) (all_goals (simp_all [Option.any])) (all_goals (try (omega)))]) false]
     ['CljM.oall_rangeL (thm 'CljM.oall_rangeL '[p :- (=> Int Bool), i :- Int, s :- Int, n :- Nat, k :- Nat]
                             '(= Bool (Option.all p (CljM.idx (CljM.rangeL i s n) k)) (Bool.or (Nat.ble n k) (p (+ i (* s (Int.ofNat k))))))
                             '[(rw [CljM.idx_rangeL]) (split_ifs) (all_goals (simp_all [Option.all])) (all_goals (try (omega)))]) false]
     ;; (range n), from 0 by 1: its k-th element k
     ['CljM.oany_range0 (thm 'CljM.oany_range0 '[p :- (=> Int Bool), n :- Nat, k :- Nat]
                             '(= Bool (Option.any p (CljM.idx (CljM.rangeL 0 1 n) k)) (Bool.and (Nat.blt k n) (p (Int.ofNat k))))
                             '[(rw [CljM.oany_rangeL]) (simp only [CljM.zero_one_mul])]) false]
     ['CljM.oall_range0 (thm 'CljM.oall_range0 '[p :- (=> Int Bool), n :- Nat, k :- Nat]
                             '(= Bool (Option.all p (CljM.idx (CljM.rangeL 0 1 n) k)) (Bool.or (Nat.ble n k) (p (Int.ofNat k))))
                             '[(rw [CljM.oall_rangeL]) (simp only [CljM.zero_one_mul])]) false]
     ['CljM.idx_some_lt (thm 'CljM.idx_some_lt '[α :- Type, l :- (List α), k :- Nat, y :- α, h :- (= (Option α) (CljM.idx l k) (Option.some y))]
                             '(< k (List.length l))
                             '[(induction l generalizing k) (simp [CljM.idx] at h) (rename_i a t ih) (cases k) (simp [List.length])
                               (rename_i j) (simp [CljM.idx] at h) (have hj := (ih j h)) (simp [List.length]) (omega)]) false]
     ['CljM.oall_map (thm 'CljM.oall_map '[α :- Type, β :- Type, p :- (=> β Bool), f :- (=> α β), o :- (Option α)]
                          '(= Bool (Option.all p (Option.map f o)) (Option.all (fn [x :- α] (p (f x))) o))
                          '[(cases o) (all_goals (rfl))]) true]
     ['CljM.oany_map (thm 'CljM.oany_map '[α :- Type, β :- Type, p :- (=> β Bool), f :- (=> α β), o :- (Option α)]
                          '(= Bool (Option.any p (Option.map f o)) (Option.any (fn [x :- α] (p (f x))) o))
                          '[(cases o) (all_goals (rfl))]) true]
     ['CljM.eq_kw (thm 'CljM.eq_kw '[s :- String, k :- CljM.V]
                       '(= (Option CljM.V) (CljM.eq (CljM.V.vkw s) k) (Option.some (CljM.V.vbool (CljM.kwEqB s k))))
                       '[(unfold CljM.eq) (generalize f hf (CljM.fuel (CljM.V.vkw s) k)) (intro f hf) (cases f)
                         (all_goals (try (simp [CljM.fuel] at hf))) (all_goals (try (omega)))
                         (simp [CljM.eqF]) (cases k) (all_goals (simp [CljM.eqKw CljM.kwEqB]))]) true]
     ['CljM.kwEqB_vkw (thm 'CljM.kwEqB_vkw '[s :- String, t :- String] '(= Bool (CljM.kwEqB s (CljM.V.vkw t)) (== s t)) '[(rfl)]) true]
     ['CljM.oall_none (thm 'CljM.oall_none '[α :- Type, p :- (=> α Bool)] (list '= 'Bool (at-syms '(Option.all p (AT-Option.none α))) 'true) '[(rfl)]) true]
     ['CljM.oall_some (thm 'CljM.oall_some '[α :- Type, p :- (=> α Bool), a :- α] '(= Bool (Option.all p (Option.some a)) (p a)) '[(rfl)]) true]
     ['CljM.oany_none (thm 'CljM.oany_none '[α :- Type, p :- (=> α Bool)] (list '= 'Bool (at-syms '(Option.any p (AT-Option.none α))) 'false) '[(rfl)]) true]
     ['CljM.oany_some (thm 'CljM.oany_some '[α :- Type, p :- (=> α Bool), a :- α] '(= Bool (Option.any p (Option.some a)) (p a)) '[(rfl)]) true]
     ;; the range statements as the bound and the element's (clj_model_pointwise)
     ['CljM.oall_range0P (thm 'CljM.oall_range0P '[p :- (=> Int Bool), n :- Nat, k :- Nat]
                              (list '= 'Prop '(= Bool (Option.all p (CljM.idx (CljM.rangeL 0 1 n) k)) true) '(=> (< k n) (= Bool (p (Int.ofNat k)) true)))
                              '[(rw [CljM.oall_range0]) (cases hp (p (Int.ofNat k))) (all_goals (simp)) (all_goals (omega))]) false]
     ['CljM.oany_range0P (thm 'CljM.oany_range0P '[p :- (=> Int Bool), n :- Nat, k :- Nat]
                              (list '= 'Prop '(= Bool (Option.any p (CljM.idx (CljM.rangeL 0 1 n) k)) true) '(And (< k n) (= Bool (p (Int.ofNat k)) true)))
                              '[(rw [CljM.oany_range0]) (cases hp (p (Int.ofNat k))) (all_goals (simp))]) false]
     ['CljM.oall_rangeLP (thm 'CljM.oall_rangeLP '[p :- (=> Int Bool), i :- Int, s :- Int, n :- Nat, k :- Nat]
                              (list '= 'Prop '(= Bool (Option.all p (CljM.idx (CljM.rangeL i s n) k)) true) '(=> (< k n) (= Bool (p (+ i (* s (Int.ofNat k)))) true)))
                              '[(rw [CljM.oall_rangeL]) (cases hp (p (+ i (* s (Int.ofNat k))))) (all_goals (simp)) (all_goals (omega))]) false]
     ['CljM.oany_rangeLP (thm 'CljM.oany_rangeLP '[p :- (=> Int Bool), i :- Int, s :- Int, n :- Nat, k :- Nat]
                              (list '= 'Prop '(= Bool (Option.any p (CljM.idx (CljM.rangeL i s n) k)) true) '(And (< k n) (= Bool (p (+ i (* s (Int.ofNat k)))) true)))
                              '[(rw [CljM.oany_rangeL]) (cases hp (p (+ i (* s (Int.ofNat k))))) (all_goals (simp))]) false]]))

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

;; ── The tactics clj_model_pointwise and clj_model_split_idx ────────────────────────────

(defn- app-of? [x nm]
  (let [h (e/get-app-fn x)] (and (e/const? h) (= nm (name/->string (e/const-name h))))))

(defn- nat? [t] (and (e/const? t) (= "Nat" (name/->string (e/const-name t)))))

(defn- locals [ps]
  (for [[id d] (:lctx (tp/current-goal ps)) :when (= :local (:tag d))] [id d]))

(defn- index-exists?
  "Is t `∃ k : Nat, …` (an `any_idx` statement)?"
  [t]
  (and (app-of? t "Exists") (nat? (first (second (e/get-app-fn-args t))))))

(defn- index-forall?
  "Is t `∀ k : Nat, …CljM.idx…` (an `all_idx` statement)?"
  [t]
  (and (= :forall (e/tag t)) (nat? (e/forall-type t)) (mentions? (e/forall-body t) "CljM.idx")))

(defn- attempt [ps form]
  (try (a/run-tactic ps form) (catch clojure.lang.ExceptionInfo _ ps)))

(defn- fvar-named [ps nm]
  (some (fn [[id d]] (when (= nm (name/->string (:name d))) id)) (reverse (locals ps))))

(defn- open-indices
  "Intro a goal `∀ k : Nat`, take apart each hypothesis `∃ k : Nat`, and state each
   hypothesis `∀ k : Nat` at every index so named, which it then drops. [ps index-names]."
  [ps]
  (let [fresh (let [n (atom 0)] #(str % (swap! n inc)))
        [ps ks] (loop [ps ps ks []]
                  (let [ty (:type (tp/current-goal ps))]
                    (if (and (= :forall (e/tag ty)) (nat? (e/forall-type ty)))
                      (let [k (fresh "pk")] (recur (a/run-tactic ps (list 'intro (symbol k))) (conj ks k)))
                      (if-let [[id _] (first (filter (fn [[_ d]] (index-exists? (:type d))) (locals ps)))]
                        (let [k (fresh "pk")]
                          (recur (basic/rcases-term ps (e/fvar id) [(symbol k) (symbol (str "hp" k))]) (conj ks k)))
                        [ps ks]))))
        alls (filter (fn [[_ d]] (index-forall? (:type d))) (locals ps))
        ps (reduce (fn [ps [hid d]]
                     (let [ps (reduce (fn [ps k]
                                        (let [kid (fvar-named ps k)]
                                          (basic/exact (basic/have-tac ps (fresh "hpa") (e/instantiate1 (e/forall-body (:type d)) (e/fvar kid)))
                                                       (e/app (e/fvar hid) (e/fvar kid)))))
                                      ps ks)]
                       (if (seq ks) (basic/clear ps hid) ps)))
                   ps alls)]
    [ps ks]))

(def ^:private finish
  "Split what the indices leave and close each branch: the default script's last steps."
  ['(repeat (any_goals (first (split_ifs) (clj_model_split_idx))) (all_goals (try (simp_all [clj_model]))))
   ;; a goal with no `if` to split: the repeat above stops before its simp_all
   '(all_goals (try (simp_all [clj_model])))
   '(all_goals (try (omega)))])

(defn- pointwise
  "ps with its goal's index statements opened and its `if`s split: the goals left."
  [ps]
  (let [ps (attempt ps '(simp only [CljM.oall_range0P CljM.oany_range0P] at *))
        ps (attempt ps '(simp only [CljM.oall_rangeLP CljM.oany_rangeLP CljM.natAbs_one CljM.div_one] at *))
        ps (attempt ps '(intros))
        ;; an index's bound stays a hypothesis, for the splits and omega
        ps (reduce (fn [ps [id d]]
                     (let [nm (name/->string (:name d))]
                       (if (and (re-find #"^hp" nm) (app-of? (:type d) "And"))
                         (basic/rcases-term ps (e/fvar id) [(symbol (str "b" nm)) (symbol nm)])
                         ps)))
                   ps (reverse (locals ps)))
        ;; what each index says goes back into the goal, where split_ifs sees its `if`s
        ps (reduce (fn [ps [id d]] (if (re-find #"^hp" (name/->string (:name d))) (basic/revert ps id) ps))
                   ps (reverse (locals ps)))]
    (reduce attempt ps finish)))

(declare pointwise-goal)

(defn- pointwise-all
  "Each goal of ps closed by `pointwise-goal` at `depth`, or nil."
  [ps depth]
  (loop [ps ps todo (:goals ps)]
    (if-let [gid (first todo)]
      (when-let [ps (pointwise-goal (assoc ps :goals [gid]) depth)]
        (recur ps (rest todo)))
      (assoc ps :goals []))))

(defn- try-tactic
  "ps after tactic t, or nil when t fails."
  [ps t]
  (try (a/run-tactic ps t) (catch clojure.lang.ExceptionInfo _ nil)))

(defn- witnessed
  "ps, its goal an `∃ k`, closed by `close` with some Nat local as k, or nil."
  [ps close]
  (some (fn [[_ d]]
          (when (nat? (:type d))
            (when-let [ps (try-tactic ps (list 'refine' (list 'Exists.intro (symbol (name/->string (:name d))) '_)))]
              (try (close ps) (catch clojure.lang.ExceptionInfo _ nil)))))
        (reverse (locals ps))))

(defn- every-or-some?
  "Does ps's goal, or a hypothesis, state a `List.all` or `List.any`? Else there is nothing to
   argue index by index, and the splits would only spend the budget again."
  [ps]
  (let [all-any? #(or (mentions? % "List.all") (mentions? % "List.any"))]
    (or (all-any? (:type (tp/current-goal ps)))
        (some (fn [[_ d]] (all-any? (:type d))) (locals ps)))))

(defn- pointwise-goal
  "ps (one goal) closed index by index, or nil. A branch the splits leave with an every? or
   some of its own (one over the next state's vector) is argued so again, to `depth`."
  [ps depth]
  (when-let [ps (and (pos? depth)
                     (every-or-some? ps)
                     (try-tactic ps '(simp only [CljM.all_idx CljM.any_idx CljM.all_false CljM.any_false] at *)))]
    (let [[ps _] (open-indices ps)
          close (fn [ps] (let [ps (pointwise ps)]
                           (if (empty? (:goals ps)) ps (pointwise-all ps (dec depth)))))]
      (if (index-exists? (:type (tp/current-goal ps)))
        (witnessed ps close)
        (close ps)))))

(defn- pointwise-tactic
  "`clj_model_pointwise`: a goal whose `every?` or `some` over a list did not compute (an
   element whose test the simp set could not answer under its binder) restated index by
   index (`CljM.all_idx`, `CljM.any_idx`): the goal's `∀ k` introduced, each hypothesis's `∃ k`
   taken, each hypothesis's `∀ k` stated at those indices, a range's k-th element k under
   k < n; then split and closed as the default script does. A goal `∃ k` is tried at each
   Nat in the context. Refused unless every goal it makes closes."
  [ps _]
  (when-not (tp/current-goal ps)
    (throw (ex-info "Tactic error: clj_model_pointwise: no goals" {:kind :tactic-error})))
  (let [rest-goals (vec (rest (:goals ps)))]
    (if-let [done (pointwise-goal (assoc ps :goals [(first (:goals ps))]) 1)]
      (assoc done :goals rest-goals)
      (throw (ex-info "Tactic error: clj_model_pointwise: a goal is left" {:kind :tactic-error})))))

(defn- idx-lookups
  "The closed `CljM.idx l k` in x whose list is a variable."
  [x]
  (let [seen (java.util.IdentityHashMap.)
        out (java.util.ArrayList.)]
    (letfn [(walk [x]
              (when-not (.containsKey seen x)
                (.put seen x true)
                (case (e/tag x)
                  :app (do (when (and (app-of? x "CljM.idx") (= 3 (count (second (e/get-app-fn-args x))))
                                      (e/fvar? (second (second (e/get-app-fn-args x))))
                                      (not (e/has-loose-bvars? x)))
                             (.add out x))
                           (walk (e/app-fn x)) (walk (e/app-arg x)))
                  :lam (do (walk (e/lam-type x)) (walk (e/lam-body x)))
                  :forall (do (walk (e/forall-type x)) (walk (e/forall-body x)))
                  nil)))]
      (walk x)
      (vec out))))

(defn- enum?
  "Is t an inductive all of whose constructors take nothing (a choice of literals)?"
  [env t]
  (when (e/const? t)
    (let [ci (env/lookup env (e/const-name t))]
      (and ci (= :induct (:kind ci)) (seq (:ctors ci))
           (every? #(not= :forall (e/tag (:type (env/lookup env %)))) (:ctors ci))))))

(defn- split-enum
  "In the current goal, split the element `y` of a hypothesis `hidx : CljM.idx l k = some y`
   when y's type is a choice of literals. Every goal it makes, or ps."
  [ps]
  (let [g (tp/current-goal ps)
        y (some (fn [[_ d]]
                  (when (= "hidx" (name/->string (:name d)))
                    (let [[h args] (e/get-app-fn-args (:type d))
                          rhs (when (and (e/const? h) (= 3 (count args))) (nth args 2))]
                      (when (and rhs (app-of? rhs "Option.some"))
                        (let [v (last (second (e/get-app-fn-args rhs)))]
                          (when (e/fvar? v) v))))))
                (reverse (locals ps)))]
    (if (and y (enum? (:env ps) (:type (get (:lctx g) (e/fvar-id y)))))
      (basic/cases ps (e/fvar-id y))
      ps)))

(defn- split-idx-tactic
  "`clj_model_split_idx`: split the goal on a lookup `CljM.idx l k` of a list variable no
   hypothesis answers: `hidx : idx l k = none` with l's length at most k, or `= some y` with k
   below it, y split when its type is a choice of literals."
  [ps _]
  (let [g (tp/current-goal ps)
        _ (when-not g (throw (ex-info "Tactic error: clj_model_split_idx: no goals" {:kind :tactic-error})))
        answered (set (for [t (keep :type (vals (:lctx g)))
                            :let [[h args] (e/get-app-fn-args t)]
                            :when (and (e/const? h) (= "Eq" (name/->string (e/const-name h))) (= 3 (count args)))]
                        (nth args 1)))
        t (or (first (remove answered (idx-lookups (:type g))))
              (throw (ex-info "Tactic error: clj_model_split_idx: no lookup" {:kind :tactic-error})))
        rest-goals (vec (rest (:goals ps)))
        ps (basic/cases-eq (assoc ps :goals [(first (:goals ps))]) t "hidx")
        ;; none: l is no longer than k; some: k is below l's length
        ps (reduce attempt ps ['(all_goals (try (simp only [CljM.idx_eq_none] at hidx)))
                               '(all_goals (try (have hidl := (CljM.idx_some_lt _ _ _ _ hidx))))])]
    ;; the some goals' elements split one goal at a time, the proof state threaded
    (loop [ps ps todo (:goals ps) out []]
      (if-let [gid (first todo)]
        (let [ps (split-enum (assoc ps :goals [gid]))]
          (recur ps (rest todo) (into out (:goals ps))))
        (assoc ps :goals (into out rest-goals))))))

(a/register-tactic! 'clj_model_split_idx split-idx-tactic)
(a/register-tactic! 'clj_model_pointwise pointwise-tactic)
