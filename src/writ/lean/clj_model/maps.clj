(ns writ.lean.clj-model.maps
  "The model's map ops on an encoded map, lifted to Lean's lists, so `simp` computes a get,
   contains?, assoc, dissoc, count, keys or vals of a map parameter without induction.

   A map (or an index) parameter crosses the boundary as
   `CljM.V.vmap (CljM.entC kf vf (CljM.dedupBy eq key xs))` (writ.lean.clj-model.boundary,
   map-codec and index-codec): the entry chain of a Lean list whose repeated keys collapse.
   The chain ops on `entC kf vf ys` are restated on `ys`, through Lean-level searches that
   take the key test as a function of an element, as the list traversals do
   (writ.lean.clj-model.lists):
     CljM.efind t ys : Option (Option α)   the first element whose test answers true
     CljM.erase1 t ys : Option (List α)    ys without it
     CljM.eset t ys                        ys with it marked, or a new entry marked at the end
   `find k (entC kf vf ys)` tests each element by `fun x => keq k (kf x)`; simp computes the
   key comparison under the binder (an encoded key against an encoded key is a Lean
   equality), and a search whose test always answers is a Lean list op (`List.find?`,
   `CljM.eraseB`, `CljM.setB`). An assoc keeps the entry chain's shape: its entries are
   `(Option α) × Bool` (`none` the new key, `true` the entry whose value is the new one), so
   a lookup after it fuses through `List.map` and `++` as before.

   The keys of a decoded map are distinct (`CljM.dedupBy`, and `CljM.uniq_dedupBy`: at most
   one element answers a key test), so an assoc marks the elements by the test
   (`CljM.setB_uniq`) and a dissoc removes the one it finds (`CljM.find?_eraseB_keyed`). These
   lemmas speak of the key test `decide (a = key x)` and the codec's key equality
   `decide (u = v)` for any decidable key type: the scalar keys' codecs.

   What simp leaves is a search's answer, `List.find? b ys`: the default script splits it
   (`clj_model_split_find`), and in the branch where it finds `x` adds that `b x` holds and
   that `ys` is not empty.

   Every lemma is a kernel-checked theorem (writ.lean.core/theorem, no sorry, no axiom),
   installed once per environment by `install!` and added to the `clj_model` simp set, except
   the facts the split tactic applies."
  (:require [writ.lean.attrs :as attrs]
            [writ.lean.core :as a]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.lists :as lists]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.tactic.basic :as basic]
            [writ.lean.tactic.proof :as tp]))

(def ^:private V 'CljM.V)
(def ^:private OV '(Option CljM.V))
(def ^:private P '(Prod (Option α) Bool))
(def ^:private PL (list 'List P))

(def ^:private def-forms
  (lists/at-syms
   [(list 'writ.lean.core/defn 'CljM.efind '[α :- Type :implicit, p :- (=> α (Option Bool)), xs :- (List α)] '(Option (Option α))
          '(match-as xs (List α) (Option (Option α))
                     (nil (Option.some (AT-Option.none α)))
                     (cons [h t] (Option.bind (p h) (fn [q :- Bool] (if q (Option.some (Option.some h)) (CljM.efind p t)))))))
    (list 'writ.lean.core/defn 'CljM.erase1 '[α :- Type :implicit, p :- (=> α (Option Bool)), xs :- (List α)] '(Option (List α))
          '(match-as xs (List α) (Option (List α))
                     (nil (Option.some (AT-List.nil α)))
                     (cons [h t] (Option.bind (p h) (fn [q :- Bool] (if q (Option.some t)
                                                                         (Option.bind (CljM.erase1 p t) (fn [r :- (List α)] (Option.some (List.cons h r))))))))))
    (list 'writ.lean.core/defn 'CljM.eraseB '[α :- Type :implicit, b :- (=> α Bool), xs :- (List α)] '(List α)
          '(match-as xs (List α) (List α)
                     (nil (AT-List.nil α))
                     (cons [h t] (if (b h) t (List.cons h (CljM.eraseB b t))))))
    (list 'writ.lean.core/defn 'CljM.eset '[α :- Type :implicit, p :- (=> α (Option Bool)), xs :- (List α)] (list 'Option PL)
          (list 'match-as 'xs '(List α) (list 'Option PL)
                (list 'nil (list 'Option.some (list 'List.cons '(Prod.mk (AT-Option.none α) true) (list 'AT-List.nil P))))
                (list 'cons '[h t]
                      (list 'Option.bind '(p h)
                            (list 'fn '[q :- Bool]
                                  (list 'if 'q
                                        '(Option.some (List.cons (Prod.mk (Option.some h) true) (List.map (fn [y :- α] (Prod.mk (Option.some y) false)) t)))
                                        (list 'Option.bind '(CljM.eset p t)
                                              (list 'fn ['r :- PL] '(Option.some (List.cons (Prod.mk (Option.some h) false) r))))))))))
    (list 'writ.lean.core/defn 'CljM.setB '[α :- Type :implicit, b :- (=> α Bool), xs :- (List α)] PL
          (list 'match-as 'xs '(List α) PL
                (list 'nil (list 'List.cons '(Prod.mk (AT-Option.none α) true) (list 'AT-List.nil P)))
                '(cons [h t] (if (b h)
                               (List.cons (Prod.mk (Option.some h) true) (List.map (fn [y :- α] (Prod.mk (Option.some y) false)) t))
                               (List.cons (Prod.mk (Option.some h) false) (CljM.setB b t))))))
    ;; the key and the value of an entry of an assoc'd chain
    (list 'writ.lean.core/defn 'CljM.ak ['α :- 'Type :implicit, 'k :- V, 'kf :- '(=> α CljM.V), 'p :- P] V
          '(match-as (Prod.fst p) (Option α) CljM.V (none k) (some [x] (kf x))))
    (list 'writ.lean.core/defn 'CljM.av ['α :- 'Type :implicit, 'w :- V, 'vf :- '(=> α CljM.V), 'p :- P] V
          '(if (Prod.snd p) w (match-as (Prod.fst p) (Option α) CljM.V (none w) (some [x] (vf x)))))
    '(writ.lean.core/defn CljM.uniq [α :- Type :implicit, b :- (=> α Bool), xs :- (List α)] Bool
       (match-as xs (List α) Bool (nil true) (cons [h t] (if (b h) (Bool.not (List.any t b)) (CljM.uniq b t)))))
    ;; a set's chain searched by hashed-key equality, restated on its list: efind's shape
    ;; under a name of its own, so the map lemmas above keep theirs
    '(writ.lean.core/defn CljM.sfindL [α :- Type :implicit, p :- (=> α (Option Bool)), xs :- (List α)] (Option (Option α))
       (match-as xs (List α) (Option (Option α))
                 (nil (Option.some (AT-Option.none α)))
                 (cons [h t] (Option.bind (p h) (fn [q :- Bool] (if q (Option.some (Option.some h)) (CljM.sfindL p t)))))))
    ;; sfindL by another name, which no lemma rewrites: what `CljM.sfindL_split` leaves when
    ;; some element's test does not answer
    '(writ.lean.core/defn CljM.sfindLx [α :- Type :implicit, p :- (=> α (Option Bool)), xs :- (List α)] (Option (Option α))
       (CljM.sfindL p xs))
    ;; memC's shape on a list: does some element answer true, in order, none at the first that
    ;; does not answer before one does
    '(writ.lean.core/defn CljM.memL [α :- Type :implicit, p :- (=> α (Option Bool)), xs :- (List α)] (Option Bool)
       (match-as xs (List α) (Option Bool)
                 (nil (Option.some false))
                 (cons [h t] (Option.bind (p h) (fn [q :- Bool] (if q (Option.some true) (CljM.memL p t)))))))
    '(writ.lean.core/defn CljM.memLx [α :- Type :implicit, p :- (=> α (Option Bool)), xs :- (List α)] (Option Bool)
       (CljM.memL p xs))]))

(defn- thm [nm params stmt tactics]
  (lists/at-syms (list* 'writ.lean.core/theorem nm params stmt tactics)))

;; the codec's key equality and a key test, over a key type with decidable equality
(def ^:private DK '[α :- Type, κ :- Type, d :- (forall [u κ, v κ] (Decidable (= κ u v))), key :- (=> α κ)])
(def ^:private key-eq '(fn [u :- κ, v :- κ] (AT-Decidable.decide (= κ u v) (d u v))))
(defn- key-test [a] (list 'fn '[x :- α] (list 'AT-Decidable.decide (list '= 'κ a '(key x)) (list 'd a '(key x)))))
(defn- mem-by [k zs] (list 'CljM.memBy key-eq 'key k zs))
(defn- dedup [zs] (list 'CljM.dedupBy key-eq 'key zs))

(def ^:private KE '[α :- Type, k :- CljM.V, kf :- (=> α CljM.V), vf :- (=> α CljM.V), xs :- (List α)])
(def ^:private E '[α :- Type, kf :- (=> α CljM.V), vf :- (=> α CljM.V), xs :- (List α)])

(def companion-ops
  "The ops a lemma here rewrites an op into, by the op (a path op to its walk over the chain):
   their lemmas are needed with it."
  {"CljM.assocIn" ["CljM.assocInC"] "CljM.updateIn" ["CljM.updateInC"]
   "CljM.getIn" ["CljM.getInC"] "CljM.getIn3" ["CljM.getInD"]})

(def lemma-forms
  "[name form simp?] in dependency order."
  [;; ── Lean-level helpers Init lacks ──
   ['CljM.isEmpty_nil (thm 'CljM.isEmpty_nil '[α :- Type] '(= Bool (List.isEmpty (AT-List.nil α)) true) '[(rfl)]) true]
   ['CljM.isEmpty_cons (thm 'CljM.isEmpty_cons '[α :- Type, h :- α, t :- (List α)] '(= Bool (List.isEmpty (List.cons h t)) false) '[(rfl)]) true]
   ['CljM.elim_none (thm 'CljM.elim_none '[α :- Type, β :- Type, b :- β, f :- (=> α β)] '(= β (Option.elim (AT-Option.none α) b f) b) '[(rfl)]) true]
   ['CljM.elim_some (thm 'CljM.elim_some '[α :- Type, β :- Type, x :- α, b :- β, f :- (=> α β)] '(= β (Option.elim (Option.some x) b f) (f x)) '[(rfl)]) true]
   ;; a map entry destructured, `(fn [[k v]] …)`, reads its parts at the indices 0 and 1
   ['CljM.toNat_zero (thm 'CljM.toNat_zero [] '(= Nat (Int.toNat 0) 0) '[(rfl)]) true]
   ['CljM.toNat_one (thm 'CljM.toNat_one [] '(= Nat (Int.toNat 1) 1) '[(rfl)]) true]
   ;; a path op on a literal vector path walks its chain (the op's constructor lemmas refine the
   ;; map before the path, and stop at the vector's unknown chain)
   ['CljM.assocIn_vec (thm 'CljM.assocIn_vec '[m :- CljM.V, k :- CljM.V, t :- CljM.V, v :- CljM.V]
                          '(= (Option CljM.V) (CljM.assocIn m (CljM.V.vvec (CljM.V.vcons k t)) v) (CljM.assocInC m k t v)) '[(rfl)]) true]
   ['CljM.updateIn_vec (thm 'CljM.updateIn_vec '[m :- CljM.V, k :- CljM.V, t :- CljM.V, f :- (=> CljM.V (Option CljM.V))]
                           '(= (Option CljM.V) (CljM.updateIn m (CljM.V.vvec (CljM.V.vcons k t)) f) (CljM.updateInC f m k t)) '[(rfl)]) true]
   ['CljM.getIn_vec (thm 'CljM.getIn_vec '[m :- CljM.V, cs :- CljM.V]
                        '(= (Option CljM.V) (CljM.getIn m (CljM.V.vvec cs)) (CljM.getInC m cs)) '[(rfl)]) true]
   ['CljM.getIn3_vec (thm 'CljM.getIn3_vec '[m :- CljM.V, cs :- CljM.V, d :- CljM.V]
                         '(= (Option CljM.V) (CljM.getIn3 m (CljM.V.vvec cs) d) (CljM.getInD m cs d)) '[(rfl)]) true]
   ;; a Nat key is encoded as a long: its key test compares the Ints, the codec's equality the Nats
   ['CljM.decide_cast_eq (thm 'CljM.decide_cast_eq '[a :- Nat, b :- Nat]
                              '(= Bool (AT-Decidable.decide (= Int (Nat.cast a) (Nat.cast b)) (Int.instDecidableEq (Nat.cast a) (Nat.cast b)))
                                  (AT-Decidable.decide (= Nat a b) (instDecidableEqNat a b)))
                              '[(by_cases h :- (= Nat a b)) (all_goals (simp_all)) (all_goals (omega))]) true]
   ['CljM.isSome_none(thm 'CljM.isSome_none '[α :- Type] '(= Bool (Option.isSome (AT-Option.none α)) false) '[(rfl)]) true]
   ['CljM.isSome_map(thm 'CljM.isSome_map '[α :- Type, β :- Type, f :- (=> α β), o :- (Option α)]
                          '(= Bool (Option.isSome (Option.map f o)) (Option.isSome o)) '[(cases o) (all_goals (rfl))]) true]
   ['CljM.find?_any_false (thm 'CljM.find?_any_false '[α :- Type, b :- (=> α Bool), xs :- (List α), h :- (= Bool (List.any xs b) false)]
                               '(= (Option α) (List.find? b xs) (AT-Option.none α))
                               '[(induction xs) (all_goals (simp_all [List.find? List.any]))]) false]
   ;; what a search that found `x` says (the split tactic adds them)
   ['CljM.find?_some_true (thm 'CljM.find?_some_true '[α :- Type, b :- (=> α Bool), xs :- (List α), x :- α, h :- (= (Option α) (List.find? b xs) (Option.some x))]
                               '(= Bool (b x) true)
                               '[(induction xs) (all_goals (simp_all [List.find?])) (rename_i hd t ih) (revert h)
                                 (cases hb (b hd)) (all_goals (simp_all [List.find?]))]) false]
   ['CljM.find?_some_len (thm 'CljM.find?_some_len '[α :- Type, b :- (=> α Bool), xs :- (List α), x :- α, h :- (= (Option α) (List.find? b xs) (Option.some x))]
                              '(< Nat 0 (List.length xs))
                              '[(cases xs) (all_goals (simp_all [List.find?])) (all_goals (omega))]) false]
   ;; ── the entry chain ──
   ['CljM.entC_map (thm 'CljM.entC_map '[α :- Type, β :- Type, kf :- (=> β CljM.V), vf :- (=> β CljM.V), g :- (=> α β), xs :- (List α)]
                        '(= CljM.V (CljM.entC kf vf (List.map g xs)) (CljM.entC (fn [x :- α] (kf (g x))) (fn [x :- α] (vf (g x))) xs))
                        '[(induction xs) (all_goals (simp_all [CljM.entC]))]) true]
   ['CljM.clen_entC (thm 'CljM.clen_entC E '(= Nat (CljM.clen (CljM.entC kf vf xs)) (List.length xs))
                         '[(induction xs) (all_goals (simp_all [CljM.clen CljM.entC])) (all_goals (omega))]) true]
   ['CljM.isNil_entC (thm 'CljM.isNil_entC E '(= Bool (CljM.isNil (CljM.entC kf vf xs)) (List.isEmpty xs))
                          '[(cases xs) (all_goals (simp [CljM.isNil CljM.entC]))]) true]
   ['CljM.keysC_entC (thm 'CljM.keysC_entC E '(= CljM.V (CljM.keysC (CljM.entC kf vf xs)) (CljM.lchain (List.map kf xs)))
                          '[(induction xs) (all_goals (simp_all [CljM.keysC CljM.entC CljM.lchain]))]) true]
   ['CljM.valsC_entC (thm 'CljM.valsC_entC E '(= CljM.V (CljM.valsC (CljM.entC kf vf xs)) (CljM.lchain (List.map vf xs)))
                          '[(induction xs) (all_goals (simp_all [CljM.valsC CljM.entC CljM.lchain]))]) true]
   ['CljM.entriesC_entC (thm 'CljM.entriesC_entC E
                             '(= CljM.V (CljM.entriesC (CljM.entC kf vf xs)) (CljM.lchain (List.map (fn [x :- α] (CljM.V.vment (kf x) (vf x))) xs)))
                             '[(induction xs) (all_goals (simp_all [CljM.entriesC CljM.entC CljM.lchain]))]) true]
   ;; ── searches: the chain ops restated, their equations, fusion, the total case ──
   ['CljM.efind_nil (thm 'CljM.efind_nil '[α :- Type, p :- (=> α (Option Bool))]
                         '(= (Option (Option α)) (CljM.efind p (AT-List.nil α)) (Option.some (AT-Option.none α))) '[(rfl)]) true]
   ['CljM.efind_cons (thm 'CljM.efind_cons '[α :- Type, p :- (=> α (Option Bool)), h :- α, t :- (List α)]
                          '(= (Option (Option α)) (CljM.efind p (List.cons h t))
                              (Option.bind (p h) (fn [q :- Bool] (if q (Option.some (Option.some h)) (CljM.efind p t)))))
                          '[(rfl)]) true]
   ['CljM.efind_map (thm 'CljM.efind_map '[α :- Type, β :- Type, p :- (=> β (Option Bool)), g :- (=> α β), xs :- (List α)]
                         '(= (Option (Option β)) (CljM.efind p (List.map g xs))
                             (Option.bind (CljM.efind (fn [x :- α] (p (g x))) xs) (fn [o :- (Option α)] (Option.some (Option.map g o)))))
                         '[(induction xs) (simp [CljM.efind]) (rename_i h t ih) (simp [CljM.efind])
                           (cases hq (p (g h))) (all_goals (simp_all)) (rename_i q) (cases q) (all_goals (simp_all))]) true]
   ['CljM.efind_append (thm 'CljM.efind_append '[α :- Type, p :- (=> α (Option Bool)), xs :- (List α), ys :- (List α)]
                            '(= (Option (Option α)) (CljM.efind p (HAppend.hAppend xs ys))
                                (Option.bind (CljM.efind p xs) (fn [o :- (Option α)] (Option.elim o (CljM.efind p ys) (fn [x :- α] (Option.some (Option.some x)))))))
                            '[(induction xs) (simp [CljM.efind Option.elim]) (rename_i h t ih) (simp [CljM.efind])
                              (cases hq (p h)) (all_goals (simp_all)) (rename_i q) (cases q) (all_goals (simp_all [Option.elim]))]) true]
   ['CljM.efind_some (thm 'CljM.efind_some '[α :- Type, b :- (=> α Bool), xs :- (List α)]
                          '(= (Option (Option α)) (CljM.efind (fn [x :- α] (Option.some (b x))) xs) (Option.some (List.find? b xs)))
                          '[(induction xs) (all_goals (simp_all [CljM.efind List.find?])) (all_goals (split_ifs)) (all_goals (simp_all))]) true]
   ;; ── a set's chain: contains?, get and conj search it by hashed-key equality ──
   ['CljM.sfind_lchain (thm 'CljM.sfind_lchain '[k :- CljM.V, ys :- (List CljM.V)]
                            '(= (Option (Option CljM.V)) (CljM.sfind k (CljM.lchain ys)) (CljM.sfindL (fn [y :- CljM.V] (CljM.keq k y)) ys))
                            '[(induction ys) (all_goals (simp_all [CljM.sfind CljM.lchain CljM.sfindL]))]) true]
   ['CljM.memC_lchain (thm 'CljM.memC_lchain '[k :- CljM.V, ys :- (List CljM.V)]
                           '(= (Option Bool) (CljM.memC k (CljM.lchain ys)) (CljM.memL (fn [y :- CljM.V] (CljM.keq k y)) ys))
                           '[(induction ys) (all_goals (simp_all [CljM.memC CljM.lchain CljM.memL]))]) true]
   ['CljM.memL_map (thm 'CljM.memL_map '[α :- Type, β :- Type, p :- (=> β (Option Bool)), g :- (=> α β), xs :- (List α)]
                        '(= (Option Bool) (CljM.memL p (List.map g xs)) (CljM.memL (fn [x :- α] (p (g x))) xs))
                        '[(induction xs) (all_goals (simp_all [CljM.memL List.map]))]) true]
   ['CljM.memL_total (thm 'CljM.memL_total '[α :- Type, p :- (=> α (Option Bool)), xs :- (List α),
                                              h :- (= Bool (List.all xs (fn [x :- α] (Option.isSome (p x)))) true)]
                          '(= (Option Bool) (CljM.memL p xs) (Option.some (List.any xs (fn [x :- α] (Option.getD (p x) false)))))
                          '[(induction xs) (simp [CljM.memL List.any]) (rename_i a t ih) (cases hp (p a)) (simp_all [List.all]) (rename_i q)
                            (simp_all [CljM.memL List.any List.all]) (cases q) (all_goals (simp_all))]) false]
   ['CljM.memL_split (thm 'CljM.memL_split '[α :- Type, p :- (=> α (Option Bool)), xs :- (List α)]
                          '(= (Option Bool) (CljM.memL p xs)
                              (if (List.all xs (fn [x :- α] (Option.isSome (p x))))
                                (Option.some (List.any xs (fn [x :- α] (Option.getD (p x) false))))
                                (CljM.memLx p xs)))
                          '[(cases hc (List.all xs (fn [x :- α] (Option.isSome (p x))))) (rfl) (exact (CljM.memL_total _ p xs hc))]) true]
   ['CljM.sfindL_map (thm 'CljM.sfindL_map '[α :- Type, β :- Type, p :- (=> β (Option Bool)), g :- (=> α β), xs :- (List α)]
                          '(= (Option (Option β)) (CljM.sfindL p (List.map g xs))
                              (Option.bind (CljM.sfindL (fn [x :- α] (p (g x))) xs) (fn [o :- (Option α)] (Option.some (Option.map g o)))))
                          '[(induction xs) (simp [CljM.sfindL]) (rename_i h t ih) (simp [CljM.sfindL])
                            (cases hq (p (g h))) (all_goals (simp_all)) (rename_i q) (cases q) (all_goals (simp_all))]) true]
   ;; each element's answer when each answers (so simp need not settle the test under its
   ;; binder: the default script argues the condition element by element), else sfindLx,
   ;; which a branch that knows some element does not answer has to refute
   ['CljM.sfindL_total (thm 'CljM.sfindL_total '[α :- Type, p :- (=> α (Option Bool)), xs :- (List α),
                                                  h :- (= Bool (List.all xs (fn [x :- α] (Option.isSome (p x)))) true)]
                            '(= (Option (Option α)) (CljM.sfindL p xs) (Option.some (List.find? (fn [x :- α] (Option.getD (p x) false)) xs)))
                            '[(induction xs) (simp [CljM.sfindL List.find?]) (rename_i a t ih) (cases hp (p a)) (simp_all [List.all]) (rename_i q)
                              (simp_all [CljM.sfindL List.find? List.all]) (cases q) (all_goals (simp_all))]) false]
   ['CljM.sfindL_split (thm 'CljM.sfindL_split '[α :- Type, p :- (=> α (Option Bool)), xs :- (List α)]
                            '(= (Option (Option α)) (CljM.sfindL p xs)
                                (if (List.all xs (fn [x :- α] (Option.isSome (p x))))
                                  (Option.some (List.find? (fn [x :- α] (Option.getD (p x) false)) xs))
                                  (CljM.sfindLx p xs)))
                            '[(cases hc (List.all xs (fn [x :- α] (Option.isSome (p x))))) (rfl) (exact (CljM.sfindL_total _ p xs hc))]) true]
   ;; contains? of the search's answer, stated of the shape sfindL_split leaves only, so the
   ;; maps' searches (by `decide`) are left as they were
   ['CljM.isSome_find?_getD (thm 'CljM.isSome_find?_getD '[α :- Type, p :- (=> α (Option Bool)), xs :- (List α)]
                                 '(= Bool (Option.isSome (List.find? (fn [x :- α] (Option.getD (p x) false)) xs))
                                     (List.any xs (fn [x :- α] (Option.getD (p x) false))))
                                 '[(induction xs) (all_goals (simp_all [List.find? List.any])) (all_goals (split_ifs)) (all_goals (simp_all))]) true]
   ['CljM.find_entC (thm 'CljM.find_entC KE
                         '(= (Option (Option CljM.V)) (CljM.find k (CljM.entC kf vf xs))
                             (Option.bind (CljM.efind (fn [x :- α] (CljM.keq k (kf x))) xs) (fn [o :- (Option α)] (Option.some (Option.map vf o)))))
                         '[(induction xs) (simp [CljM.find CljM.entC CljM.efind]) (rename_i h t ih) (simp [CljM.find CljM.entC CljM.efind])
                           (cases hq (CljM.keq k (kf h))) (all_goals (simp_all)) (rename_i q) (cases q) (all_goals (simp_all))]) true]
   ['CljM.erase1_some (thm 'CljM.erase1_some '[α :- Type, b :- (=> α Bool), xs :- (List α)]
                           '(= (Option (List α)) (CljM.erase1 (fn [x :- α] (Option.some (b x))) xs) (Option.some (CljM.eraseB b xs)))
                           '[(induction xs) (all_goals (simp_all [CljM.erase1 CljM.eraseB])) (all_goals (split_ifs)) (all_goals (simp_all))]) true]
   ['CljM.dissocC_entC (thm 'CljM.dissocC_entC KE
                            '(= (Option CljM.V) (CljM.dissocC k (CljM.entC kf vf xs))
                                (Option.bind (CljM.erase1 (fn [x :- α] (CljM.keq k (kf x))) xs) (fn [r :- (List α)] (Option.some (CljM.entC kf vf r)))))
                            '[(induction xs) (simp [CljM.dissocC CljM.entC CljM.erase1]) (rename_i h t ih) (simp [CljM.dissocC CljM.entC CljM.erase1])
                              (cases hq (CljM.keq k (kf h))) (all_goals (simp_all)) (rename_i q) (cases q) (all_goals (simp_all [Option.bind_assoc]))]) true]
   ['CljM.eset_some (thm 'CljM.eset_some '[α :- Type, b :- (=> α Bool), xs :- (List α)]
                         (list '= (list 'Option PL) '(CljM.eset (fn [x :- α] (Option.some (b x))) xs) '(Option.some (CljM.setB b xs)))
                         '[(induction xs) (all_goals (simp_all [CljM.eset CljM.setB])) (all_goals (split_ifs)) (all_goals (simp_all))]) true]
   ['CljM.ak_some (thm 'CljM.ak_some '[α :- Type, k :- CljM.V, kf :- (=> α CljM.V), x :- α, c :- Bool]
                       '(= CljM.V (CljM.ak k kf (Prod.mk (Option.some x) c)) (kf x)) '[(rfl)]) true]
   ['CljM.ak_none (thm 'CljM.ak_none '[α :- Type, k :- CljM.V, kf :- (=> α CljM.V), c :- Bool]
                       '(= CljM.V (CljM.ak k kf (Prod.mk (AT-Option.none α) c)) k) '[(rfl)]) true]
   ['CljM.av_true (thm 'CljM.av_true '[α :- Type, w :- CljM.V, vf :- (=> α CljM.V), o :- (Option α)]
                       '(= CljM.V (CljM.av w vf (Prod.mk o true)) w) '[(rfl)]) true]
   ['CljM.av_some (thm 'CljM.av_some '[α :- Type, w :- CljM.V, vf :- (=> α CljM.V), x :- α, c :- Bool]
                       '(= CljM.V (CljM.av w vf (Prod.mk (Option.some x) c)) (if c w (vf x))) '[(cases c) (all_goals (rfl))]) true]
   ['CljM.assocC_entC (thm 'CljM.assocC_entC '[α :- Type, k :- CljM.V, w :- CljM.V, kf :- (=> α CljM.V), vf :- (=> α CljM.V), xs :- (List α)]
                           (list '= OV '(CljM.assocC k w (CljM.entC kf vf xs))
                                 (list 'Option.bind '(CljM.eset (fn [x :- α] (CljM.keq k (kf x))) xs)
                                       (list 'fn ['r :- PL] '(Option.some (CljM.entC (CljM.ak k kf) (CljM.av w vf) r)))))
                           '[(induction xs) (simp [CljM.assocC CljM.entC CljM.eset CljM.ak CljM.av]) (rename_i h t ih)
                             (simp [CljM.assocC CljM.entC CljM.eset])
                             (cases hq (CljM.keq k (kf h))) (all_goals (simp_all)) (rename_i q) (cases q)
                             (all_goals (simp_all [Option.bind_assoc CljM.entC_map CljM.ak CljM.av CljM.entC]))]) true]
   ;; ── distinct keys ──
   ['CljM.memBy_nonempty (thm 'CljM.memBy_nonempty '[α :- Type, κ :- Type, eq :- (=> κ (=> κ Bool)), key :- (=> α κ), k :- κ, xs :- (List α),
                                                     h :- (= Bool (CljM.memBy eq key k xs) true)]
                              '(= Bool (List.isEmpty xs) false)
                              '[(cases xs) (all_goals (simp_all [CljM.memBy]))]) false]
   ['CljM.isEmpty_dedupBy (thm 'CljM.isEmpty_dedupBy '[α :- Type, κ :- Type, eq :- (=> κ (=> κ Bool)), key :- (=> α κ), xs :- (List α)]
                               '(= Bool (List.isEmpty (CljM.dedupBy eq key xs)) (List.isEmpty xs))
                               '[(induction xs) (simp [CljM.dedupBy]) (rename_i h t ih)
                                 (cases hm (CljM.memBy eq key (key h) t)) (all_goals (simp_all [CljM.dedupBy]))
                                 (exact (CljM.memBy_nonempty _ _ eq key _ t hm))]) true]
   ['CljM.any_dedupBy (thm 'CljM.any_dedupBy (into DK '[c :- κ, zs :- (List α)])
                           (list '= 'Bool (list 'List.any (dedup 'zs) (key-test 'c)) (mem-by 'c 'zs))
                           ['(induction zs) '(simp [CljM.dedupBy CljM.memBy List.any]) '(rename_i h t ih)
                            (list 'cases 'hm (mem-by '(key h) 't))
                            '(all_goals (simp_all [CljM.dedupBy CljM.memBy List.any]))]) false]
   ['CljM.uniq_dedupBy (thm 'CljM.uniq_dedupBy (into DK '[a :- κ, zs :- (List α)])
                            (list '= 'Bool (list 'CljM.uniq (key-test 'a) (dedup 'zs)) true)
                            ['(induction zs) '(simp [CljM.dedupBy CljM.uniq]) '(rename_i h t ih)
                             (list 'cases 'hm (mem-by '(key h) 't))
                             '(all_goals (simp_all [CljM.dedupBy CljM.uniq CljM.any_dedupBy]))
                             '(split_ifs) '(all_goals (simp_all))]) true]
   ['CljM.map_flag_none (thm 'CljM.map_flag_none '[α :- Type, b :- (=> α Bool), t :- (List α), h :- (= Bool (List.any t b) false)]
                             (list '= PL '(List.map (fn [y :- α] (Prod.mk (Option.some y) (b y))) t) '(List.map (fn [y :- α] (Prod.mk (Option.some y) false)) t))
                             '[(induction t) (all_goals (simp_all [List.any List.map]))]) false]
   ;; an assoc on distinct keys marks the element its key test finds, or adds the key at the end
   ['CljM.setB_uniq (thm 'CljM.setB_uniq '[α :- Type, b :- (=> α Bool), ys :- (List α), hu :- (= Bool (CljM.uniq b ys) true)]
                         (list '= PL '(CljM.setB b ys)
                               (list 'HAppend.hAppend '(List.map (fn [y :- α] (Prod.mk (Option.some y) (b y))) ys)
                                     '(Option.elim (List.find? b ys) (List.cons (Prod.mk (AT-Option.none α) true) (AT-List.nil (Prod (Option α) Bool)))
                                                   (fn [_ :- α] (AT-List.nil (Prod (Option α) Bool))))))
                         '[(induction ys) (simp [CljM.setB List.find? CljM.elim_none]) (rename_i h t ih)
                           (cases hb (b h)) (all_goals (simp_all [CljM.setB CljM.uniq List.find? CljM.map_flag_none CljM.elim_some]))]) true]
   ;; the element a search for key j finds has key j
   ['CljM.map_find_key (thm 'CljM.map_find_key (into DK '[k :- κ, j :- κ, ys :- (List α)])
                            (list '= '(Option (Prod (Option α) Bool))
                                  (list 'Option.map (list 'fn '[y :- α] (list 'Prod.mk '(Option.some y) (list 'AT-Decidable.decide '(= κ k (key y)) '(d k (key y)))))
                                        (list 'List.find? (key-test 'j) 'ys))
                                  (list 'Option.map (list 'fn '[y :- α] (list 'Prod.mk '(Option.some y) '(AT-Decidable.decide (= κ k j) (d k j))))
                                        (list 'List.find? (key-test 'j) 'ys)))
                            '[(induction ys) (all_goals (simp_all [List.find?])) (repeat (any_goals (split_ifs)) (all_goals (try (simp_all))))
                              (all_goals (subst_vars)) (all_goals (simp_all))]) true]
   ;; a dissoc on distinct keys: no key a left, the others as they were
   ['CljM.find?_eraseB_keyed (thm 'CljM.find?_eraseB_keyed (into DK ['a :- 'κ, 'j :- 'κ, 'ys :- '(List α), 'hu :- (list '= 'Bool (list 'CljM.uniq (key-test 'a) 'ys) true)])
                                  (list '= '(Option α) (list 'List.find? (key-test 'j) (list 'CljM.eraseB (key-test 'a) 'ys))
                                        (list 'if '(AT-Decidable.decide (= κ j a) (d j a)) '(AT-Option.none α) (list 'List.find? (key-test 'j) 'ys)))
                                  '[(induction ys) (all_goals (simp_all [CljM.eraseB List.find? CljM.uniq]))
                                    (repeat (any_goals (split_ifs)) (all_goals (try (simp_all [List.find? CljM.find?_any_false]))))
                                    (all_goals (subst_vars)) (all_goals (simp_all [CljM.find?_any_false]))]) true]
   ['CljM.length_eraseB (thm 'CljM.length_eraseB '[α :- Type, b :- (=> α Bool), ys :- (List α)]
                             '(= Nat (List.length (CljM.eraseB b ys)) (HSub.hSub (List.length ys) (Option.elim (List.find? b ys) 0 (fn [_ :- α] 1))))
                             '[(induction ys) (all_goals (simp_all [CljM.eraseB List.find? CljM.elim_none]))
                               (repeat (any_goals (split_ifs)) (all_goals (try (simp_all [List.find? CljM.elim_some CljM.elim_none]))))
                               (all_goals (rename_i t ih)) (all_goals (cases hf (List.find? b t))) (all_goals (simp_all [CljM.elim_some CljM.elim_none]))
                               (all_goals (try (have hl := (CljM.find?_some_len _ b t _ hf)))) (all_goals (omega))]) true]])

(defn- present? [n] (some? (env/lookup @state/lean-env (name/from-string (str n)))))

(defn install!
  "Define the searches and prove the lemmas not yet in the env, adding the simp ones to
   `simp-set`. Idempotent. Needs the value codecs' `CljM.entC` and `CljM.dedupBy`
   (boundary/install-codecs!); without them it does nothing."
  [simp-set]
  (locking #'install!
    (when (present? "CljM.dedupBy")
      (when-not (present? "CljM.uniq")
        (m/eval-forms! def-forms))
      (doseq [[n form simp?] lemma-forms
              :when (not (present? n))]
        (m/eval-forms! [form])
        (when simp? (swap! state/lean-env attrs/add-to-simp-set simp-set [(str n)])))))
  :installed)

;; ── The tactic clj_model_split_find ─────────────────────────────────────────────────────

(defn- const-head? [x nm]
  (let [h (e/get-app-fn x)] (and (e/const? h) (= nm (name/->string (e/const-name h))))))

(defn- searches
  "The closed applications of `List.find?` in `x`, outermost first."
  [x]
  (let [seen (java.util.IdentityHashMap.)
        out (java.util.ArrayList.)]
    (letfn [(walk [x]
              (when-not (.containsKey seen x)
                (.put seen x true)
                (case (e/tag x)
                  :app (do (when (and (const-head? x "List.find?") (= 3 (count (second (e/get-app-fn-args x))))
                                      (not (e/has-loose-bvars? x)))
                             (.add out x))
                           (walk (e/app-fn x)) (walk (e/app-arg x)))
                  :lam (do (walk (e/lam-type x)) (walk (e/lam-body x)))
                  :forall (do (walk (e/forall-type x)) (walk (e/forall-body x)))
                  nil)))]
      (walk x)
      (vec out))))

(defn- decided
  "The searches a hypothesis `s = none` or `s = some x` already answers."
  [hyps]
  (set (for [t hyps
             :let [[h args] (e/get-app-fn-args t)]
             :when (and (e/const? h) (= "Eq" (name/->string (e/const-name h))) (= 3 (count args))
                        (or (const-head? (nth args 2) "Option.none") (const-head? (nth args 2) "Option.some")))]
         (nth args 1))))

(defn- split-find-tactic
  "`clj_model_split_find`: split the goal on the answer of a search `List.find? b ys` it or
   a hypothesis holds and no hypothesis answers, `hfind : List.find? b ys = none` or `= some
   x`; in the second, add `b x = true` and `0 < ys.length`. A goal with no such search is
   refused."
  [ps _]
  (let [g (tp/current-goal ps)
        _ (when-not g (throw (ex-info "Tactic error: clj_model_split_find: no goals" {:kind :tactic-error})))
        hyps (keep :type (vals (:lctx g)))
        done (decided hyps)
        t (or (first (remove done (mapcat searches (cons (:type g) hyps))))
              (throw (ex-info "Tactic error: clj_model_split_find: no search" {:kind :tactic-error})))
        rest-goals (rest (:goals ps))
        ps (basic/cases-eq ps t "hfind")
        ;; the two new goals (none, some) lead; in the `some` one, what the search says of x
        new (vec (take (- (count (:goals ps)) (count rest-goals)) (:goals ps)))
        ps (reduce a/run-tactic (assoc ps :goals new)
                   ['(all_goals (try (have hfb := (CljM.find?_some_true _ _ _ _ hfind))))
                    '(all_goals (try (have hfl := (CljM.find?_some_len _ _ _ _ hfind))))])]
    (update ps :goals #(into (vec %) rest-goals))))

(a/register-tactic! 'clj_model_split_find split-find-tactic)
