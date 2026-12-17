(ns writ.lean.clj-model.open
  "Lemmas about an open record's other entries, so a law that reads or changes a key the
   record names checks whatever other keys it holds.

   A law's open record is `vumap (appendE e (dropAll ks (restOf r)))` (writ.lean.clj-model,
   `CljM.openRec`): its named entries e, then the entries of a parameter r whose key is none
   of the record's keys ks, each dropped by a `CljM.dropK k` of its own. The chain past e is
   unknown, so an op that walks it is stuck there; but a key k of ks is not in it, and that
   is all a lookup, an assoc or a dissoc of k needs:

     find k c = some none                       (k is absent from c)
     CljM.find_ventry …     an op's step at an entry, by rfl (find, assocC, dissocC, clen)
     CljM.find_dropK_self   find k (dropK k c) = some none
     CljM.find_dropK        k absent from c → k absent from dropK j c
     CljM.find_appendE      k absent from c → find k (appendE c x) = find k x
     CljM.assocC_absent     k absent from c → assocC k v c = some (appendE c [k v])
     CljM.assocC_appendE    k absent from c → assocC k v (appendE c x) = (assocC k v x) after c
     CljM.dissocC_absent    k absent from c → dissocC k c = some c
     CljM.dissocC_appendE   k absent from c → dissocC k (appendE c x) = (dissocC k x) after c
     CljM.clen_keysC_dropK  clen (keysC (dropK k c)) = clen (dropK k c), and of valsC and
                            entriesC: keys, vals and seq of a record count its entries

   Each is a kernel-checked theorem (writ.lean.core/theorem, no sorry, no axiom), by
   induction on the chain c, about the model's own ops: they hold for every c, so they say
   nothing the model does not. writ.lean.clj-model.split applies them where its reduction is
   stuck on the rest (an `Eq.rec` the kernel checks), gives omega the count lemmas where a
   branch compares counts of the rest and of its keys, values or entries, and refuses at once
   a law stuck there any other way (`=` of the whole record, a set of its keys): those depend
   on the other entries, and no lemma here speaks of them."
  (:require [writ.lean.clj-model :as m]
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
   key comparison `(keq x k2)` for x in `keys`, and on the Bool it answers."
  [keys]
  (concat ['(revert h) '(induction c) (list 'all_goals (list 'simp_all unfolds)) '(all_goals (intro h))
           '(rename_i k2 w t ih1 ih2 ih3)]
          (map (fn [[n x]] (list 'all_goals (list 'cases n (list 'CljM.keq x 'k2)))) keys)
          [(list 'all_goals (list 'simp_all unfolds))
           '(all_goals (try (rename_i q))) '(all_goals (try (cases q))) (list 'all_goals (list 'try (list 'simp_all unfolds)))
           '(all_goals (try (rename_i q))) '(all_goals (try (cases q))) (list 'all_goals (list 'simp_all unfolds))]))

(defn- by-count
  "Induction on the chain c, a case on each key comparison `(keq k k2)` dropK makes."
  [f]
  ['(induction c) (list 'all_goals (list 'simp ['CljM.dropK f 'CljM.clen])) '(rename_i k2 w t ih1 ih2 ih3)
   '(cases hq (CljM.keq k k2)) (list 'all_goals (list 'simp_all ['CljM.dropK f 'CljM.clen]))
   '(rename_i q) '(cases q) (list 'all_goals (list 'simp_all ['CljM.dropK f 'CljM.clen]))])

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
   ['CljM.clen_ventry
    (thm 'CljM.clen_ventry '[k :- CljM.V, w :- CljM.V, t :- CljM.V]
         '(= Nat (CljM.clen (CljM.V.ventry k w t)) (+ 1 (CljM.clen t))) '[(rfl)])]
   ['CljM.clen_vcons
    (thm 'CljM.clen_vcons '[h :- CljM.V, t :- CljM.V]
         '(= Nat (CljM.clen (CljM.V.vcons h t)) (+ 1 (CljM.clen t))) '[(rfl)])]
   ['CljM.find_dropK_self
    (thm 'CljM.find_dropK_self '[k :- CljM.V, c :- CljM.V]
         (list '= '(Option (Option CljM.V)) '(CljM.find k (CljM.dropK k c)) some-none)
         '[(induction c) (all_goals (simp [CljM.dropK CljM.find])) (rename_i k2 w t ih1 ih2 ih3)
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
         (by-chain '[[hk k]]))]])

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
