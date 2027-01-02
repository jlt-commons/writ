(ns writ.lean.clj-model.open
  "Lemmas about an open record's other entries, so a law that reads or changes a key the
   record names checks whatever other keys it holds.

   A law's open record is `vumap (appendE e (dropAll ks (restOf r)))` (writ.lean.clj-model,
   `CljM.openRec`): its named entries e, then the entries of a parameter r whose key is none
   of the record's keys ks, each dropped by a `CljM.dropK k` of its own. The chain past e is
   unknown, so an op that walks it is stuck there; but a key k of ks is not in it, and that
   is all a lookup, an assoc or a dissoc of k needs:

     find k c = some none                       (k is absent from c)
     CljM.find_ventry …     an op's step at an entry, by rfl (find, findEC, assocC, dissocC, clen)
     CljM.findEC_absent     k absent from c → findEC k c = some vnil, and past appendE
     CljM.find_dropK_self   find k (dropK k c) = some none
     CljM.find_dropK        k absent from c → k absent from dropK j c
     CljM.find_appendE      k absent from c → find k (appendE c x) = find k x
     CljM.assocC_absent     k absent from c → assocC k v c = some (appendE c [k v])
     CljM.assocC_appendE    k absent from c → assocC k v (appendE c x) = (assocC k v x) after c
     CljM.dissocC_absent    k absent from c → dissocC k c = some c
     CljM.dissocC_appendE   k absent from c → dissocC k (appendE c x) = (dissocC k x) after c
     CljM.clen_keysC_dropK  clen (keysC (dropK k c)) = clen (dropK k c), and of valsC and
                            entriesC: keys, vals and seq of a record count its entries

   A keyword the record does not name may be among the other entries or not, so no lemma
   above speaks of it; but keq of a keyword answers for every key, so on a chain of entries
   (`CljM.chainQ`) an op of it answers, by a total op of the keyword's name:

     CljM.keq_kw            keq (vkw s) k = some (kwIs s k)
     CljM.find_kw …         chainQ c → find (vkw s) c = some (findKw s c), and assocC with
                            assocKw, dissocC with dissocKw; findEC (find's entry) with the
                            keyword's entry, or none, from findKw
     CljM.chainQ_dropK …    a dropK of any key is a chain; appendE, assocKw and dissocKw of
                            chains are
     CljM.findKw_assocKw_self, _other, findKw_dissocKw_other, findKw_dropK_self, _other:
                            a lookup past an assoc, dissoc or drop of a keyword, the same
                            one or another

   Each is a kernel-checked theorem (writ.lean.core/theorem, no sorry, no axiom), by
   induction on the chain c, about the model's own ops: they hold for every c, so they say
   nothing the model does not. writ.lean.clj-model.split applies them where its reduction is
   stuck on the rest (an `Eq.rec` the kernel checks), gives omega the count lemmas where a
   branch compares counts of the rest and of its keys, values or entries, and refuses at once
   a law stuck there any other way (`=` of the whole record, a set of its keys): those depend
   on the other entries, and no lemma here speaks of them."
  (:require [clojure.walk :as walk]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.lists :as lists]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.state :as state]))

(defn- thm [nm params stmt tactics]
  (lists/at-syms (list* 'writ.lean.core/theorem nm params stmt tactics)))

(def ^:private some-none '(Option.some (AT-Option.none CljM.V)))

(def ^:private absent
  "The hypothesis that key k is absent from chain c."
  (list 'h :- (list '= '(Option (Option CljM.V)) '(CljM.find k c) some-none)))

(def ^:private unfolds
  '[CljM.dropK CljM.find CljM.appendE CljM.assocC CljM.dissocC CljM.ob_none CljM.ob_some Option.bind_assoc])

(defn- by-chain
  "Induction on the chain c, the absence hypothesis h carried; at an entry, a case on each
   key comparison `(keq x k2)` for x in `keys`, and on the Bool it answers. `more`: ops to
   unfold besides `unfolds`."
  [keys & [more]]
  (let [unfolds (into unfolds more)]
   (concat ['(revert h) '(induction c) '(all_goals (try (intro _) (rfl)))
           (list 'all_goals (list 'simp_all unfolds)) '(all_goals (intro h))
           '(rename_i k2 w t ih1 ih2 ih3)]
          (map (fn [[n x]] (list 'all_goals (list 'cases n (list 'CljM.keq x 'k2)))) keys)
          [(list 'all_goals (list 'simp_all unfolds))
           '(all_goals (try (rename_i q))) '(all_goals (try (cases q))) (list 'all_goals (list 'try (list 'simp_all unfolds)))
           '(all_goals (try (rename_i q))) '(all_goals (try (cases q))) (list 'all_goals (list 'simp_all unfolds))])))

(defn- by-count
  "Induction on the chain c, a case on each key comparison `(keq k k2)` dropK makes."
  [f]
  ['(induction c) '(all_goals (try (rfl))) (list 'all_goals (list 'simp ['CljM.dropK f 'CljM.clen])) '(rename_i k2 w t ih1 ih2 ih3)
   '(cases hq (CljM.keq k k2)) (list 'all_goals (list 'simp_all ['CljM.dropK f 'CljM.clen]))
   '(rename_i q) '(cases q) (list 'all_goals (list 'simp_all ['CljM.dropK f 'CljM.clen]))])

(def ^:private kw-unfolds
  '[CljM.find CljM.assocC CljM.dissocC CljM.findKw CljM.assocKw CljM.dissocKw CljM.chainQ CljM.kwIs
    CljM.keq_kw CljM.dropK CljM.appendE CljM.ob_none CljM.ob_some Option.bind_assoc])

(defn- kw-induction
  "Induction on the chain c (the hypothesis h on it carried when `hyp?`), then at an entry
   `tail`, `KW` in it the ops' unfolds."
  [tail & [hyp?]]
  (walk/postwalk-replace
   {'KW kw-unfolds}
   (concat (when hyp? ['(revert h)])
           ['(induction c)
            (if hyp? '(all_goals (try (intro _) (rfl))) '(all_goals (try (rfl))))
            '(all_goals (simp_all KW))]
           (when hyp? ['(all_goals (intro h))])
           ['(rename_i k2 w t ih1 ih2 ih3)]
           tail)))

(def ^:private other-key
  "The hypothesis that keyword j is not keyword s."
  '[h :- (= Bool (CljM.kwIs j (CljM.V.vkw s)) false)])

(def ^:private by-other-key
  "Induction on the chain c, j not s (h); at an entry of keyword x, a case on `s = x` and on
   `j = x`, each decision rewritten by its case."
  (let [rws '[(all_goals (try (rw [(decide_eq_true hx)]))) (all_goals (try (rw [(decide_eq_false hx)])))
              (all_goals (try (rw [(decide_eq_true hy)]))) (all_goals (try (rw [(decide_eq_false hy)])))]
        simp '[(all_goals (try (simp_all KW)))]]
    (walk/postwalk-replace
     {'KW kw-unfolds}
     (concat '[(simp [CljM.kwIs] at h) (induction c) (all_goals (try (rfl))) (all_goals (try (simp_all KW)))
               (all_goals (try (rw [(decide_eq_false h)]))) (all_goals (try (simp_all KW)))
               (rename_i k2 w t ih1 ih2 ih3) (cases k2) (all_goals (try (rfl))) (all_goals (try (simp_all KW))) (rename_i x)
               (by_cases hx :- (= String s x)) (all_goals (by_cases hy :- (= String j x)))]
             rws simp rws simp rws '[(all_goals (simp_all KW))]))))

(def lemma-forms
  "[name form] in dependency order."
  [['CljM.ob_none (thm 'CljM.ob_none '[α :- Type, β :- Type, f :- (=> α (Option β))]
                       '(= (Option β) (Option.bind (AT-Option.none α) f) (AT-Option.none β)) '[(rfl)])]
   ['CljM.ob_some (thm 'CljM.ob_some '[α :- Type, β :- Type, a :- α, f :- (=> α (Option β))]
                       '(= (Option β) (Option.bind (Option.some a) f) (f a)) '[(rfl)])]
   ;; an op's step at an entry, its recursive call on the rest of the chain spelled as a call
   ;; (the reduction's is a projection of the op's structural recursion)
   ['CljM.find_ventry
    (thm 'CljM.find_ventry '[k :- CljM.V, k2 :- CljM.V, w :- CljM.V, t :- CljM.V]
         '(= (Option (Option CljM.V)) (CljM.find k (CljM.V.ventry k2 w t))
             (Option.bind (CljM.keq k k2) (fn [q :- Bool] (if q (Option.some (Option.some w)) (CljM.find k t)))))
         '[(rfl)])]
   ['CljM.assocC_ventry
    (thm 'CljM.assocC_ventry '[k :- CljM.V, v :- CljM.V, k2 :- CljM.V, w :- CljM.V, t :- CljM.V]
         '(= (Option CljM.V) (CljM.assocC k v (CljM.V.ventry k2 w t))
             (Option.bind (CljM.keq k k2)
                          (fn [q :- Bool] (if q (Option.some (CljM.V.ventry k2 v t))
                                            (Option.bind (CljM.assocC k v t) (fn [r2 :- CljM.V] (Option.some (CljM.V.ventry k2 w r2))))))))
         '[(rfl)])]
   ['CljM.dissocC_ventry
    (thm 'CljM.dissocC_ventry '[k :- CljM.V, k2 :- CljM.V, w :- CljM.V, t :- CljM.V]
         '(= (Option CljM.V) (CljM.dissocC k (CljM.V.ventry k2 w t))
             (Option.bind (CljM.keq k k2)
                          (fn [q :- Bool] (if q (Option.some t)
                                            (Option.bind (CljM.dissocC k t) (fn [r2 :- CljM.V] (Option.some (CljM.V.ventry k2 w r2))))))))
         '[(rfl)])]
   ['CljM.findEC_ventry
    (thm 'CljM.findEC_ventry '[k :- CljM.V, k2 :- CljM.V, w :- CljM.V, t :- CljM.V]
         '(= (Option CljM.V) (CljM.findEC k (CljM.V.ventry k2 w t))
             (Option.bind (CljM.keq k k2) (fn [q :- Bool] (if q (Option.some (CljM.V.ventry k2 w CljM.V.vnil)) (CljM.findEC k t)))))
         '[(rfl)])]
   ['CljM.clen_ventry
    (thm 'CljM.clen_ventry '[k :- CljM.V, w :- CljM.V, t :- CljM.V]
         '(= Nat (CljM.clen (CljM.V.ventry k w t)) (+ 1 (CljM.clen t))) '[(rfl)])]
   ['CljM.clen_vcons
    (thm 'CljM.clen_vcons '[h :- CljM.V, t :- CljM.V]
         '(= Nat (CljM.clen (CljM.V.vcons h t)) (+ 1 (CljM.clen t))) '[(rfl)])]
   ['CljM.find_dropK_self
    (thm 'CljM.find_dropK_self '[k :- CljM.V, c :- CljM.V]
         (list '= '(Option (Option CljM.V)) '(CljM.find k (CljM.dropK k c)) some-none)
         '[(induction c) (all_goals (try (rfl))) (all_goals (simp [CljM.dropK CljM.find])) (rename_i k2 w t ih1 ih2 ih3)
           (cases hq (CljM.keq k k2)) (all_goals (simp_all [CljM.dropK CljM.find CljM.ob_none CljM.ob_some]))
           (rename_i q) (cases q) (all_goals (simp_all [CljM.dropK CljM.find CljM.ob_none CljM.ob_some]))])]
   ['CljM.clen_keysC_dropK
    (thm 'CljM.clen_keysC_dropK '[k :- CljM.V, c :- CljM.V]
         '(= Nat (CljM.clen (CljM.keysC (CljM.dropK k c))) (CljM.clen (CljM.dropK k c)))
         (by-count 'CljM.keysC))]
   ['CljM.clen_valsC_dropK
    (thm 'CljM.clen_valsC_dropK '[k :- CljM.V, c :- CljM.V]
         '(= Nat (CljM.clen (CljM.valsC (CljM.dropK k c))) (CljM.clen (CljM.dropK k c)))
         (by-count 'CljM.valsC))]
   ['CljM.clen_entriesC_dropK
    (thm 'CljM.clen_entriesC_dropK '[k :- CljM.V, c :- CljM.V]
         '(= Nat (CljM.clen (CljM.entriesC (CljM.dropK k c))) (CljM.clen (CljM.dropK k c)))
         (by-count 'CljM.entriesC))]
   ['CljM.find_dropK
    (thm 'CljM.find_dropK (into '[k :- CljM.V, j :- CljM.V, c :- CljM.V] absent)
         (list '= '(Option (Option CljM.V)) '(CljM.find k (CljM.dropK j c)) some-none)
         (by-chain '[[hq j] [hk k]]))]
   ['CljM.find_appendE
    (thm 'CljM.find_appendE (into '[k :- CljM.V, c :- CljM.V, x :- CljM.V] absent)
         '(= (Option (Option CljM.V)) (CljM.find k (CljM.appendE c x)) (CljM.find k x))
         (by-chain '[[hk k]]))]
   ['CljM.findEC_absent
    (thm 'CljM.findEC_absent (into '[k :- CljM.V, c :- CljM.V] absent)
         '(= (Option CljM.V) (CljM.findEC k c) (Option.some CljM.V.vnil))
         (by-chain '[[hk k]] '[CljM.findEC]))]
   ['CljM.findEC_appendE
    (thm 'CljM.findEC_appendE (into '[k :- CljM.V, c :- CljM.V, x :- CljM.V] absent)
         '(= (Option CljM.V) (CljM.findEC k (CljM.appendE c x)) (CljM.findEC k x))
         (by-chain '[[hk k]] '[CljM.findEC]))]
   ['CljM.assocC_absent
    (thm 'CljM.assocC_absent (into '[k :- CljM.V, v :- CljM.V, c :- CljM.V] absent)
         '(= (Option CljM.V) (CljM.assocC k v c) (Option.some (CljM.appendE c (CljM.V.ventry k v CljM.V.vnil))))
         (by-chain '[[hk k]]))]
   ['CljM.assocC_appendE
    (thm 'CljM.assocC_appendE (into '[k :- CljM.V, v :- CljM.V, c :- CljM.V, x :- CljM.V] absent)
         '(= (Option CljM.V) (CljM.assocC k v (CljM.appendE c x))
             (Option.bind (CljM.assocC k v x) (fn [y :- CljM.V] (Option.some (CljM.appendE c y)))))
         (by-chain '[[hk k]]))]
   ['CljM.dissocC_absent
    (thm 'CljM.dissocC_absent (into '[k :- CljM.V, c :- CljM.V] absent)
         '(= (Option CljM.V) (CljM.dissocC k c) (Option.some c))
         (by-chain '[[hk k]]))]
   ['CljM.dissocC_appendE
    (thm 'CljM.dissocC_appendE (into '[k :- CljM.V, c :- CljM.V, x :- CljM.V] absent)
         '(= (Option CljM.V) (CljM.dissocC k (CljM.appendE c x))
             (Option.bind (CljM.dissocC k x) (fn [y :- CljM.V] (Option.some (CljM.appendE c y)))))
         (by-chain '[[hk k]]))]
   ;; a keyword key the record does not name: its other entries may hold it or not, but a
   ;; keyword compares with every key (`CljM.keq_kw`), so an op of it on a chain answers,
   ;; and the total ops below say what with
   ['CljM.kwIs (m/defm 'CljM.kwIs '[[s String] [k CljM.V]] 'Bool (m/vm 'k 'Bool false '{vkw [[t] (== s t)]}))]
   ['CljM.chainQ (m/defm 'CljM.chainQ '[[c CljM.V]] 'Bool (m/vm 'c 'Bool false '{vnil [[] true] ventry [[k w r] (CljM.chainQ r)]}))]
   ['CljM.findKw (m/defm 'CljM.findKw '[[s String] [c CljM.V]] m/OV
                   (m/vm 'c m/OV m/noneV '{ventry [[k w r] (if (CljM.kwIs s k) (Option.some w) (CljM.findKw s r))]}))]
   ['CljM.assocKw (m/defm 'CljM.assocKw '[[s String] [v CljM.V] [c CljM.V]] 'CljM.V
                    (m/vm 'c 'CljM.V '(CljM.V.ventry (CljM.V.vkw s) v CljM.V.vnil)
                          '{ventry [[k w r] (if (CljM.kwIs s k) (CljM.V.ventry k v r) (CljM.V.ventry k w (CljM.assocKw s v r)))]}))]
   ['CljM.dissocKw (m/defm 'CljM.dissocKw '[[s String] [c CljM.V]] 'CljM.V
                     (m/vm 'c 'CljM.V 'CljM.V.vnil '{ventry [[k w r] (if (CljM.kwIs s k) r (CljM.V.ventry k w (CljM.dissocKw s r)))]}))]
   ['CljM.keq_kw
    (thm 'CljM.keq_kw '[s :- String, k :- CljM.V]
         '(= (Option Bool) (CljM.keq (CljM.V.vkw s) k) (Option.some (CljM.kwIs s k)))
         '[(unfold CljM.keq) (generalize f hf (CljM.fuel (CljM.V.vkw s) k)) (intro f hf) (cases f)
           (all_goals (try (simp [CljM.fuel] at hf))) (all_goals (try (omega)))
           (simp [CljM.eqF]) (cases k) (all_goals (simp [CljM.eqKw CljM.kwIs]))])]
   ['CljM.findKw_ventry
    (thm 'CljM.findKw_ventry '[s :- String, k :- CljM.V, w :- CljM.V, r :- CljM.V]
         '(= (Option CljM.V) (CljM.findKw s (CljM.V.ventry k w r)) (if (CljM.kwIs s k) (Option.some w) (CljM.findKw s r)))
         '[(rfl)])]
   ['CljM.chainQ_ventry
    (thm 'CljM.chainQ_ventry '[k :- CljM.V, w :- CljM.V, r :- CljM.V, h :- (= Bool (CljM.chainQ r) true)]
         '(= Bool (CljM.chainQ (CljM.V.ventry k w r)) true) '[(simp [CljM.chainQ h])])]
   ['CljM.chainQ_dropK
    (thm 'CljM.chainQ_dropK '[k :- CljM.V, c :- CljM.V] '(= Bool (CljM.chainQ (CljM.dropK k c)) true)
         (kw-induction '[(cases hq (CljM.keq k k2))
                         (all_goals (simp_all KW)) (all_goals (try (rename_i q))) (all_goals (try (cases q)))
                         (all_goals (simp_all KW))]))]
   ['CljM.chainQ_appendE
    (thm 'CljM.chainQ_appendE '[a :- CljM.V, b :- CljM.V, ha :- (= Bool (CljM.chainQ a) true), hb :- (= Bool (CljM.chainQ b) true)]
         '(= Bool (CljM.chainQ (CljM.appendE a b)) true)
         '[(revert ha) (induction a) (all_goals (simp_all [CljM.chainQ CljM.appendE]))])]
   ['CljM.chainQ_assocKw
    (thm 'CljM.chainQ_assocKw '[s :- String, v :- CljM.V, c :- CljM.V, h :- (= Bool (CljM.chainQ c) true)]
         '(= Bool (CljM.chainQ (CljM.assocKw s v c)) true)
         (kw-induction '[(cases hq (CljM.kwIs s k2)) (all_goals (simp_all KW))] true))]
   ['CljM.chainQ_dissocKw
    (thm 'CljM.chainQ_dissocKw '[s :- String, c :- CljM.V, h :- (= Bool (CljM.chainQ c) true)]
         '(= Bool (CljM.chainQ (CljM.dissocKw s c)) true)
         (kw-induction '[(cases hq (CljM.kwIs s k2)) (all_goals (simp_all KW))] true))]
   ['CljM.find_kw
    (thm 'CljM.find_kw '[s :- String, c :- CljM.V, h :- (= Bool (CljM.chainQ c) true)]
         '(= (Option (Option CljM.V)) (CljM.find (CljM.V.vkw s) c) (Option.some (CljM.findKw s c)))
         (kw-induction '[(cases hq (CljM.kwIs s k2)) (all_goals (simp_all KW))] true))]
   ;; find's entry chain: the keyword's entry, the record's key being that keyword
   ['CljM.findEC_kw
    (thm 'CljM.findEC_kw '[s :- String, c :- CljM.V, h :- (= Bool (CljM.chainQ c) true)]
         '(= (Option CljM.V) (CljM.findEC (CljM.V.vkw s) c)
             (Option.some (Option.getD (Option.map (fn [w :- CljM.V] (CljM.V.ventry (CljM.V.vkw s) w CljM.V.vnil))
                                                   (CljM.findKw s c))
                                       CljM.V.vnil)))
         (walk/postwalk-replace
          {'KW (conj kw-unfolds 'CljM.findEC)}
          '[(revert h) (induction c) (all_goals (simp_all KW)) (all_goals (intro h)) (rename_i k2 w t ih1 ih2 ih3)
            (cases k2) (all_goals (simp_all KW)) (rename_i x) (by_cases hx :- (= String s x))
            (all_goals (try (rw [(decide_eq_true hx)]))) (all_goals (try (rw [(decide_eq_false hx)])))
            (all_goals (simp_all KW))]))]
   ['CljM.assocC_kw
    (thm 'CljM.assocC_kw '[s :- String, v :- CljM.V, c :- CljM.V, h :- (= Bool (CljM.chainQ c) true)]
         '(= (Option CljM.V) (CljM.assocC (CljM.V.vkw s) v c) (Option.some (CljM.assocKw s v c)))
         (kw-induction '[(cases hq (CljM.kwIs s k2)) (all_goals (simp_all KW))] true))]
   ['CljM.dissocC_kw
    (thm 'CljM.dissocC_kw '[s :- String, c :- CljM.V, h :- (= Bool (CljM.chainQ c) true)]
         '(= (Option CljM.V) (CljM.dissocC (CljM.V.vkw s) c) (Option.some (CljM.dissocKw s c)))
         (kw-induction '[(cases hq (CljM.kwIs s k2)) (all_goals (simp_all KW))] true))]
   ['CljM.findKw_assocKw_self
    (thm 'CljM.findKw_assocKw_self '[s :- String, v :- CljM.V, c :- CljM.V]
         '(= (Option CljM.V) (CljM.findKw s (CljM.assocKw s v c)) (Option.some v))
         (kw-induction '[(cases hq (CljM.kwIs s k2)) (all_goals (simp_all KW))]))]
   ['CljM.findKw_assocKw_other
    (thm 'CljM.findKw_assocKw_other (into '[j :- String, s :- String, v :- CljM.V, c :- CljM.V] other-key)
         '(= (Option CljM.V) (CljM.findKw j (CljM.assocKw s v c)) (CljM.findKw j c)) by-other-key)]
   ['CljM.findKw_dissocKw_other
    (thm 'CljM.findKw_dissocKw_other (into '[j :- String, s :- String, c :- CljM.V] other-key)
         '(= (Option CljM.V) (CljM.findKw j (CljM.dissocKw s c)) (CljM.findKw j c)) by-other-key)]
   ['CljM.findKw_dropK_self
    (thm 'CljM.findKw_dropK_self '[s :- String, c :- CljM.V]
         '(= (Option CljM.V) (CljM.findKw s (CljM.dropK (CljM.V.vkw s) c)) (AT-Option.none CljM.V))
         (kw-induction '[(cases hq (CljM.kwIs s k2)) (all_goals (simp_all KW))]))]
   ['CljM.findKw_dropK_other
    (thm 'CljM.findKw_dropK_other (into '[j :- String, s :- String, c :- CljM.V] other-key)
         '(= (Option CljM.V) (CljM.findKw j (CljM.dropK (CljM.V.vkw s) c)) (CljM.findKw j c)) by-other-key)]
   ['CljM.findKw_dropK_ne
    (thm 'CljM.findKw_dropK_ne
         '[j :- String, k :- CljM.V, c :- CljM.V,
           h :- (= (Option Bool) (CljM.keq k (CljM.V.vkw j)) (Option.some false))]
         '(= (Option CljM.V) (CljM.findKw j (CljM.dropK k c)) (CljM.findKw j c))
         (walk/postwalk-replace
          {'KW kw-unfolds}
          '[(induction c) (all_goals (try (rfl))) (all_goals (try (simp_all KW)))
            (rename_i k2 w t ih1 ih2 ih3)
            (cases hq (CljM.keq k k2))
            (all_goals (try (rename_i q))) (all_goals (try (cases q)))
            (all_goals (try (simp_all KW)))
            (all_goals (cases k2)) (all_goals (try (simp_all KW)))
            (all_goals (rename_i x))
            (all_goals (by_cases hx :- (= String j x)))
            (all_goals (try (rw [(decide_eq_false hx)])))
            (all_goals (simp_all KW))]))]
   ['CljM.findKw_dropK_absent
    (thm 'CljM.findKw_dropK_absent
         '[s :- String, k :- CljM.V, c :- CljM.V,
           h :- (= (Option CljM.V) (CljM.findKw s c) (AT-Option.none CljM.V))]
         '(= (Option CljM.V) (CljM.findKw s (CljM.dropK k c)) (AT-Option.none CljM.V))
         (kw-induction '[(cases hkw (CljM.kwIs s k2))
                         (all_goals (simp_all KW))
                         (cases hq (CljM.keq k k2))
                         (all_goals (try (rename_i q))) (all_goals (try (cases q)))
                         (all_goals (simp_all KW))]
                       true))]
   ['CljM.findKw_appendE_absent
    (thm 'CljM.findKw_appendE_absent
         '[s :- String, a :- CljM.V, b :- CljM.V,
           h :- (= (Option CljM.V) (CljM.findKw s a) (AT-Option.none CljM.V))]
         '(= (Option CljM.V) (CljM.findKw s (CljM.appendE a b)) (CljM.findKw s b))
         (walk/postwalk-replace
          {'KW kw-unfolds}
          '[(revert h) (induction a) (all_goals (try (intro _) (rfl)))
            (all_goals (simp_all KW)) (all_goals (intro h)) (rename_i k2 w t ih1 ih2 ih3)
            (cases hkw (CljM.kwIs s k2)) (all_goals (simp_all KW))]))]
   ['CljM.isSome_false_eq_none
    (thm 'CljM.isSome_false_eq_none '[o :- (Option CljM.V), h :- (= Bool (Option.isSome o) false)]
         '(= (Option CljM.V) o (AT-Option.none CljM.V))
         '[(cases o) (all_goals (simp_all [Option.isSome]))])]
   ['CljM.isSome_findKw_dropK
    (thm 'CljM.isSome_findKw_dropK
         '[s :- String, k :- CljM.V, c :- CljM.V,
           h :- (= Bool (Option.isSome (CljM.findKw s c)) false)]
         '(= Bool (Option.isSome (CljM.findKw s (CljM.dropK k c))) false)
         '[(have hnone := (CljM.isSome_false_eq_none (CljM.findKw s c) h))
           (rw [(CljM.findKw_dropK_absent s k c hnone)])
           (rfl)])]
   ['CljM.isSome_findKw_appendE
    (thm 'CljM.isSome_findKw_appendE
         '[s :- String, a :- CljM.V, b :- CljM.V,
           ha :- (= Bool (Option.isSome (CljM.findKw s a)) false),
           hb :- (= (Option CljM.V) (CljM.findKw s b) (AT-Option.none CljM.V))]
         '(= Bool (Option.isSome (CljM.findKw s (CljM.appendE a b))) false)
         '[(have hnone := (CljM.isSome_false_eq_none (CljM.findKw s a) ha))
           (rw [(CljM.findKw_appendE_absent s a b hnone)])
           (rw [hb])
           (rfl)])]
   ;; distinct keyword keys in an entry chain: true of every Clojure map and of `CljM.restOf`
   ;; (`CljM.dedupKw`), kept by dropK, appendE of disjoint chains, assocKw and dissocKw, so
   ;; `findKw s (dissocKw s c) = none`
   ['CljM.kwIs_none
    (thm 'CljM.kwIs_none '[s :- String, k :- CljM.V, h :- (= (Option String) (CljM.kwName k) (AT-Option.none String))]
         '(= Bool (CljM.kwIs s k) false)
         '[(cases k) (all_goals (simp_all [CljM.kwName CljM.kwIs]))])]
   ['CljM.kwIs_some
    (thm 'CljM.kwIs_some '[s :- String, x :- String, k :- CljM.V, h :- (= (Option String) (CljM.kwName k) (Option.some x))]
         '(= Bool (CljM.kwIs s k) (== s x))
         '[(cases k) (all_goals (simp_all [CljM.kwName CljM.kwIs]))])]
   ['CljM.kwName_eq_some
    (thm 'CljM.kwName_eq_some '[x :- String, k :- CljM.V, h :- (= (Option String) (CljM.kwName k) (Option.some x))]
         '(= CljM.V k (CljM.V.vkw x))
         '[(cases k) (all_goals (simp_all [CljM.kwName]))])]
   ['CljM.distinctKw
    (m/defm 'CljM.distinctKw '[[c CljM.V]] 'Bool
      (m/vm 'c 'Bool true
            {'ventry [['k 'w 'r]
                      '(match-as (CljM.kwName k) (Option String) Bool
                         (none (CljM.distinctKw r))
                         (some [s] (Bool.and (Bool.not (Option.isSome (CljM.findKw s r))) (CljM.distinctKw r))))]}))]
   ['CljM.disjointKw
    (m/defm 'CljM.disjointKw '[[a CljM.V] [b CljM.V]] 'Bool
      (m/vm 'b 'Bool true
            {'ventry [['k 'w 'r]
                      '(match-as (CljM.kwName k) (Option String) Bool
                         (none (CljM.disjointKw a r))
                         (some [s] (Bool.and (Bool.not (Option.isSome (CljM.findKw s a))) (CljM.disjointKw a r))))]}))]
   ['CljM.distinctKw_ventry_kw
    (thm 'CljM.distinctKw_ventry_kw
         '[s :- String, w :- CljM.V, r :- CljM.V,
           hf :- (= (Option CljM.V) (CljM.findKw s r) (AT-Option.none CljM.V)),
           hr :- (= Bool (CljM.distinctKw r) true)]
         '(= Bool (CljM.distinctKw (CljM.V.ventry (CljM.V.vkw s) w r)) true)
         '[(simp [CljM.distinctKw CljM.kwName hf hr Option.isSome])])]
   ['CljM.disjointKw_ventry_kw
    (thm 'CljM.disjointKw_ventry_kw
         '[s :- String, a :- CljM.V, w :- CljM.V, r :- CljM.V,
           hf :- (= (Option CljM.V) (CljM.findKw s a) (AT-Option.none CljM.V)),
           hr :- (= Bool (CljM.disjointKw a r) true)]
         '(= Bool (CljM.disjointKw a (CljM.V.ventry (CljM.V.vkw s) w r)) true)
         '[(simp [CljM.disjointKw CljM.kwName hf hr Option.isSome])])]
   ['CljM.distinctKw_dropK
    (thm 'CljM.distinctKw_dropK
         '[k :- CljM.V, c :- CljM.V, h :- (= Bool (CljM.distinctKw c) true)]
         '(= Bool (CljM.distinctKw (CljM.dropK k c)) true)
         '[(revert h) (induction c) (all_goals (try (intro _) (rfl)))
           (intro h) (rename_i k2 w t ih1 ih2 ih3)
           (cases hkn (CljM.kwName k2))
           (all_goals (try (rename_i x)))
           (all_goals (cases hq (CljM.keq k k2)))
           (all_goals (try (rename_i q))) (all_goals (try (cases q)))
           (all_goals (simp_all [CljM.dropK CljM.distinctKw CljM.isSome_findKw_dropK]))])]
   ['CljM.distinctKw_dedupKw
    (thm 'CljM.distinctKw_dedupKw '[e :- CljM.V]
         '(= Bool (CljM.distinctKw (CljM.dedupKw e)) true)
         '[(induction e) (all_goals (try (rfl)))
           (rename_i k2 w t ih1 ih2 ih3)
           (cases hkn (CljM.kwName k2))
           (all_goals (simp_all [CljM.dedupKw CljM.distinctKw CljM.kwName CljM.findKw_dropK_self CljM.distinctKw_dropK Option.isSome]))])]
   ['CljM.distinctKw_restOf
    (thm 'CljM.distinctKw_restOf '[r :- CljM.V]
         '(= Bool (CljM.distinctKw (CljM.restOf r)) true)
         '[(cases r) (all_goals (simp [CljM.restOf CljM.distinctKw CljM.distinctKw_dedupKw]))])]
   ['CljM.chainQ_dedupKw
    (thm 'CljM.chainQ_dedupKw '[e :- CljM.V]
         '(= Bool (CljM.chainQ (CljM.dedupKw e)) true)
         '[(induction e) (all_goals (try (rfl)))
           (rename_i k2 w t ih1 ih2 ih3)
           (cases hkn (CljM.kwName k2))
           (all_goals (simp_all [CljM.dedupKw CljM.chainQ CljM.chainQ_dropK]))])]
   ['CljM.chainQ_restOf
    (thm 'CljM.chainQ_restOf '[r :- CljM.V]
         '(= Bool (CljM.chainQ (CljM.restOf r)) true)
         '[(cases r) (all_goals (simp [CljM.restOf CljM.chainQ CljM.chainQ_dedupKw]))])]
   ['CljM.distinctKw_assocKw
    (thm 'CljM.distinctKw_assocKw
         '[s :- String, v :- CljM.V, c :- CljM.V, h :- (= Bool (CljM.distinctKw c) true)]
         '(= Bool (CljM.distinctKw (CljM.assocKw s v c)) true)
         '[(revert h) (induction c) (all_goals (try (intro _) (rfl)))
           (intro h) (rename_i k2 w t ih1 ih2 ih3)
           (cases hkn (CljM.kwName k2))
           (have hkw := (CljM.kwIs_none s k2 hkn))
           (simp_all [CljM.assocKw CljM.distinctKw])
           (rename_i x)
           (have hkw := (CljM.kwIs_some s x k2 hkn))
           (by_cases hx :- (= String s x))
           (all_goals (try (rw [(decide_eq_true hx)] at hkw)))
           (all_goals (try (rw [(decide_eq_false hx)] at hkw)))
           (all_goals (simp_all [CljM.assocKw CljM.distinctKw]))
           (have hxs (Not (= String x s))) (intro h1) (exact (hx (Eq.symm h1)))
           (have hne (= Bool (CljM.kwIs x (CljM.V.vkw s)) false))
           (simp [CljM.kwIs]) (exact hxs)
           (rw [(CljM.findKw_assocKw_other x s v t hne)])
           (simp_all)])]
   ['CljM.distinctKw_dissocKw
    (thm 'CljM.distinctKw_dissocKw
         '[s :- String, c :- CljM.V, h :- (= Bool (CljM.distinctKw c) true)]
         '(= Bool (CljM.distinctKw (CljM.dissocKw s c)) true)
         '[(revert h) (induction c) (all_goals (try (intro _) (rfl)))
           (intro h) (rename_i k2 w t ih1 ih2 ih3)
           (cases hkn (CljM.kwName k2))
           (have hkw := (CljM.kwIs_none s k2 hkn))
           (simp_all [CljM.dissocKw CljM.distinctKw])
           (rename_i x)
           (have hkw := (CljM.kwIs_some s x k2 hkn))
           (by_cases hx :- (= String s x))
           (all_goals (try (rw [(decide_eq_true hx)] at hkw)))
           (all_goals (try (rw [(decide_eq_false hx)] at hkw)))
           (all_goals (simp_all [CljM.dissocKw CljM.distinctKw]))
           (have hxs (Not (= String x s))) (intro h1) (exact (hx (Eq.symm h1)))
           (have hne (= Bool (CljM.kwIs x (CljM.V.vkw s)) false))
           (simp [CljM.kwIs]) (exact hxs)
           (rw [(CljM.findKw_dissocKw_other x s t hne)])
           (simp_all)])]
   ['CljM.disjointKw_tl
    (thm 'CljM.disjointKw_tl
         '[k :- CljM.V, w :- CljM.V, t :- CljM.V, b :- CljM.V,
           h :- (= Bool (CljM.disjointKw (CljM.V.ventry k w t) b) true)]
         '(= Bool (CljM.disjointKw t b) true)
         '[(revert h) (induction b) (all_goals (try (intro _) (rfl)))
           (intro h) (rename_i k2 w2 r ih1 ih2 ih3)
           (cases hkn (CljM.kwName k2))
           (simp_all [CljM.disjointKw])
           (rename_i x) (simp_all [CljM.disjointKw])
           (cases hkw (CljM.kwIs x k)) (all_goals (simp_all [CljM.findKw Option.isSome]))])]
   ['CljM.findKw_none_of_disjointKw
    (thm 'CljM.findKw_none_of_disjointKw
         '[s :- String, w :- CljM.V, t :- CljM.V, b :- CljM.V,
           h :- (= Bool (CljM.disjointKw (CljM.V.ventry (CljM.V.vkw s) w t) b) true)]
         '(= (Option CljM.V) (CljM.findKw s b) (AT-Option.none CljM.V))
         '[(revert h) (induction b) (all_goals (try (intro _) (rfl)))
           (intro h) (rename_i k2 w2 r ih1 ih2 ih3)
           (cases hkn (CljM.kwName k2))
           (have hkw := (CljM.kwIs_none s k2 hkn))
           (simp_all [CljM.disjointKw CljM.findKw])
           (rename_i x)
           (have hkw := (CljM.kwIs_some s x k2 hkn))
           (by_cases hx :- (= String s x))
           (all_goals (try (rw [(decide_eq_true hx)] at hkw)))
           (all_goals (try (rw [(decide_eq_false hx)] at hkw)))
           (all_goals (simp_all [CljM.disjointKw CljM.findKw CljM.kwIs Option.isSome]))])]
   ['CljM.distinctKw_appendE
    (thm 'CljM.distinctKw_appendE
         '[a :- CljM.V, b :- CljM.V,
           ha :- (= Bool (CljM.distinctKw a) true),
           hb :- (= Bool (CljM.distinctKw b) true),
           hd :- (= Bool (CljM.disjointKw a b) true)]
         '(= Bool (CljM.distinctKw (CljM.appendE a b)) true)
         '[(revert hd) (revert ha) (induction a) (all_goals (try (intro _ _) (exact hb)))
           (intro ha hd) (rename_i k2 w t ih1 ih2 ih3)
           (have hdt := (CljM.disjointKw_tl k2 w t b hd))
           (cases hkn (CljM.kwName k2))
           (simp_all [CljM.appendE CljM.distinctKw])
           (rename_i x)
           (have hkeq := (CljM.kwName_eq_some x k2 hkn))
           (rw [hkeq] at hd)
           (have hbnone := (CljM.findKw_none_of_disjointKw x w t b hd))
           (simp_all [CljM.appendE CljM.distinctKw CljM.isSome_findKw_appendE])])]
   ['CljM.findKw_dissocKw_self
    (thm 'CljM.findKw_dissocKw_self
         '[s :- String, c :- CljM.V, h :- (= Bool (CljM.distinctKw c) true)]
         '(= (Option CljM.V) (CljM.findKw s (CljM.dissocKw s c)) (AT-Option.none CljM.V))
         '[(revert h) (induction c) (all_goals (try (intro _) (rfl)))
           (intro h) (rename_i k2 w t ih1 ih2 ih3)
           (cases hkn (CljM.kwName k2))
           (have hkw := (CljM.kwIs_none s k2 hkn))
           (simp_all [CljM.dissocKw CljM.findKw CljM.distinctKw])
           (rename_i x)
           (have hkw := (CljM.kwIs_some s x k2 hkn))
           (by_cases hx :- (= String s x))
           (all_goals (try (rw [(decide_eq_true hx)] at hkw)))
           (all_goals (try (rw [(decide_eq_false hx)] at hkw)))
           (all_goals (simp_all [CljM.dissocKw CljM.findKw CljM.distinctKw CljM.isSome_false_eq_none]))])]
   ;; same over the other entries: two values built from one rest are the same term there,
   ;; and a plain term is the same as itself (CljM.sameId_self); the rest plain is the
   ;; premise a law takes when its proof needs it (writ.lean.clj-model.laws, `plain-rest`)
   ['CljM.plainRest (m/defm 'CljM.plainRest '[[ks CljM.V] [r CljM.V]] m/OV
                      '(Option.some (CljM.V.vbool (CljM.plain (CljM.dropAll ks (CljM.restOf r))))))]
   ['CljM.sameId_self
    (thm 'CljM.sameId_self '[a :- CljM.V, h :- (= Bool (CljM.plain a) true)]
         '(= Bool (CljM.sameId a a) true)
         '[(revert h) (induction a) (all_goals (try (intro _) (rfl))) (all_goals (simp_all [CljM.plain CljM.sameId CljM.isNil]))
           (all_goals (try (rename_i f))) (all_goals (try (cases (Float.beq f f)))) (all_goals (simp_all))])]
   ;; plain's step at a container, its recursive calls spelled as calls
   ['CljM.plain_ventry
    (thm 'CljM.plain_ventry '[k :- CljM.V, w :- CljM.V, t :- CljM.V]
         '(= Bool (CljM.plain (CljM.V.ventry k w t)) (Bool.and (CljM.plain k) (Bool.and (CljM.plain w) (CljM.plain t))))
         '[(rfl)])]
   ['CljM.plain_vcons
    (thm 'CljM.plain_vcons '[h :- CljM.V, t :- CljM.V]
         '(= Bool (CljM.plain (CljM.V.vcons h t)) (Bool.and (CljM.plain h) (CljM.plain t))) '[(rfl)])]
   ['CljM.plain_vumap (thm 'CljM.plain_vumap '[e :- CljM.V] '(= Bool (CljM.plain (CljM.V.vumap e)) (CljM.plain e)) '[(rfl)])]
   ['CljM.plain_vmap (thm 'CljM.plain_vmap '[e :- CljM.V] '(= Bool (CljM.plain (CljM.V.vmap e)) (CljM.plain e)) '[(rfl)])]
   ['CljM.plain_vvec (thm 'CljM.plain_vvec '[e :- CljM.V] '(= Bool (CljM.plain (CljM.V.vvec e)) (CljM.plain e)) '[(rfl)])]
   ['CljM.plain_vlist (thm 'CljM.plain_vlist '[e :- CljM.V] '(= Bool (CljM.plain (CljM.V.vlist e)) (CljM.plain e)) '[(rfl)])]
   ['CljM.plain_vset (thm 'CljM.plain_vset '[e :- CljM.V] '(= Bool (CljM.plain (CljM.V.vset e)) (CljM.plain e)) '[(rfl)])]
   ['CljM.plain_vrec (thm 'CljM.plain_vrec '[t :- String, e :- CljM.V] '(= Bool (CljM.plain (CljM.V.vrec t e)) (CljM.plain e)) '[(rfl)])]
   ;; the ops on the other entries keep them plain
   ['CljM.plain_dropK
    (thm 'CljM.plain_dropK '[k :- CljM.V, c :- CljM.V, h :- (= Bool (CljM.plain c) true)]
         '(= Bool (CljM.plain (CljM.dropK k c)) true)
         '[(revert h) (induction c) (all_goals (try (intro _) (rfl))) (all_goals (simp_all [CljM.plain CljM.dropK])) (rename_i k2 w t ih1 ih2 ih3)
           (cases hq (CljM.keq k k2)) (all_goals (simp_all [CljM.plain CljM.dropK]))
           (all_goals (try (rename_i q))) (all_goals (try (cases q))) (all_goals (simp_all [CljM.plain CljM.dropK]))])]
   ['CljM.plain_appendE
    (thm 'CljM.plain_appendE '[a :- CljM.V, b :- CljM.V, ha :- (= Bool (CljM.plain a) true), hb :- (= Bool (CljM.plain b) true)]
         '(= Bool (CljM.plain (CljM.appendE a b)) true)
         '[(revert ha) (induction a) (all_goals (try (intro _) (rfl))) (all_goals (simp_all [CljM.plain CljM.appendE]))])]
   ['CljM.plain_assocKw
    (thm 'CljM.plain_assocKw '[s :- String, v :- CljM.V, c :- CljM.V, hv :- (= Bool (CljM.plain v) true),
                               h :- (= Bool (CljM.plain c) true)]
         '(= Bool (CljM.plain (CljM.assocKw s v c)) true)
         '[(revert h) (induction c) (all_goals (try (intro _) (rfl))) (all_goals (simp_all [CljM.plain CljM.assocKw])) (rename_i k2 w t ih1 ih2 ih3)
           (cases hq (CljM.kwIs s k2)) (all_goals (simp_all [CljM.plain CljM.assocKw]))])]
   ['CljM.plain_dissocKw
    (thm 'CljM.plain_dissocKw '[s :- String, c :- CljM.V, h :- (= Bool (CljM.plain c) true)]
         '(= Bool (CljM.plain (CljM.dissocKw s c)) true)
         '[(revert h) (induction c) (all_goals (try (intro _) (rfl))) (all_goals (simp_all [CljM.plain CljM.dissocKw])) (rename_i k2 w t ih1 ih2 ih3)
           (cases hq (CljM.kwIs s k2)) (all_goals (simp_all [CljM.plain CljM.dissocKw]))])]
   ['CljM.plain_findKw
    (thm 'CljM.plain_findKw
         '[s :- String, c :- CljM.V, v :- CljM.V,
           hp :- (= Bool (CljM.plain c) true),
           hf :- (= (Option CljM.V) (CljM.findKw s c) (Option.some v))]
         '(= Bool (CljM.plain v) true)
         '[(revert hf) (revert hp) (induction c)
           (all_goals (intro hp hf))
           (all_goals (simp_all [CljM.findKw]))
           (rename_i k2 w t ih1 ih2 ih3)
           (simp [CljM.plain] at hp)
           (cases hq (CljM.kwIs s k2)) (all_goals (simp_all))])]
   ;; a keyword put in and taken out again, or put in twice: a frame's two sides
   ['CljM.dissocKw_assocKw
    (thm 'CljM.dissocKw_assocKw '[s :- String, v :- CljM.V, c :- CljM.V]
         '(= CljM.V (CljM.dissocKw s (CljM.assocKw s v c)) (CljM.dissocKw s c))
         (kw-induction '[(cases hq (CljM.kwIs s k2)) (all_goals (simp_all KW))]))]
   ['CljM.assocKw_assocKw
    (thm 'CljM.assocKw_assocKw '[s :- String, v :- CljM.V, w :- CljM.V, c :- CljM.V]
         '(= CljM.V (CljM.assocKw s w (CljM.assocKw s v c)) (CljM.assocKw s w c))
         (kw-induction '[(cases hq (CljM.kwIs s k2)) (all_goals (simp_all KW))]))]])

(defn- present? [n] (some? (env/lookup @state/lean-env (name/from-string (str n)))))

(defn install!
  "Prove the lemmas not yet in the env. Idempotent. Needs the model's `CljM.dropK`; without it
   it does nothing."
  []
  (locking #'install!
    (when (present? "CljM.dropK")
      (doseq [[n form] lemma-forms
              :when (not (present? n))]
        (m/eval-forms! [form]))))
  :installed)
