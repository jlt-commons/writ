(ns writ.lean.clj-model.throws
  "The model's throw outcome, for laws that say something throws (writ.lean.clj-model.laws).

   The ops of writ.lean.clj-model answer `Option CljM.V`, where `none` means both \"Clojure
   throws\" and \"no claim\". Throw mode translates a function into the result type

     CljM.R := ret (v : CljM.V) | thr | nc

   `ret v`: Jolt returns a value whose EDN is v; `thr`: Jolt throws (something other than a
   writ error); `nc`: no claim. `CljM.R.bind` short-circuits thr and nc, `CljM.R.lift` reads
   an op's answer (some v → ret v, none → nc), `CljM.R.throwsQ` is writ's `throws?` (ret →
   ret false, thr → ret true, nc → nc), and `CljM.R.toOpt` takes a result back to the Option
   sort (ret v → some v, thr and nc → none), so a law's model keeps the conformance statement
   of writ.lean.clj-model.boundary.

   The ops are unchanged. Where an op can throw, a Bool predicate is true only where Jolt
   throws (each checked against Jolt, writ.lean.clj-model-throws-test); the translator emits
   `if thrOp args then thr else R.lift (op args)`
   (writ.lean.clj-model.translate/throw-predicates). An op without a predicate is
   `R.lift (op args)`, so a throw there is no claim.

     CljM.thrNum1 a     inc dec - zero? pos? neg? on a non-number (nil, a string, …)
     CljM.thrNum2 a b   + - * < <= > >= with either operand not a number
     CljM.thrCount v    count, seq, first, rest, next, second, last, empty?, vec, set,
                        reverse, distinct, frequencies, sort, keys, vals of a boolean, number,
                        character, keyword or symbol
     CljM.thrNth v k    nth (2 arguments) at an integer index: outside int range always; else
                        on nil never, on a list, vector, map entry or seq (ordered or not)
                        outside [0, count), on a string outside [0, code points), on a map,
                        set, boolean, number, character, keyword or symbol always; at nil
                        always; at a double never (it is truncated: no claim); at any other
                        index on everything but nil
     CljM.thrInvoke f x a value called with one argument: nil, a boolean, number, character,
                        string or seq; a vector (or map entry) at anything but an integer index
                        inside it
     CljM.thrInvoke3 f x d  with two: anything but a keyword, symbol or map

   Higher-order ops have throw-mode twins whose functions answer `CljM.R`: `CljM.R.mapv`,
   `.filterv`, `.reduce`, `.reduce3`, `.some`, `.every`, `.groupBy` (eager: a callback's thr is
   thr, in the order Jolt calls it; over a hash-ordered collection a call that does not
   return is nc), and `CljM.R.map`, `.filter`, `.remove`, `.keep`, which answer as if their
   seq were realised in full; the translator wraps them in `CljM.R.soft` (thr → nc) unless
   it is (Jolt realises a vector's seq in chunks of 32, a list's one element at a time). A
   recursive group runs on `CljM.rfix<k>` (out of fuel: nc).

   Installed through the kernel like the model (`install!`), on first use."
  (:require [writ.lean.attrs :as attrs]
            [writ.lean.core :as a]
            [writ.lean.config :as config]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.clj-model :as m]))

(def R 'CljM.R)
(def ^:private OV '(Option CljM.V))

(def ^:private F1R '(=> CljM.V CljM.R))
(def ^:private F2R '(=> CljM.V (=> CljM.V CljM.R)))

(defn- rb
  "`CljM.R.bind x (fun v => body)`."
  [x v body]
  (list 'CljM.R.bind x (list 'fn [v :- 'CljM.V] body)))

(defn- rfold
  "A structural recursion over a chain `cs` (the last parameter): `nil-body` at its end,
   `cons-body` (over h, t) at a cell."
  [nm params nil-body cons-body]
  (m/defm nm params R (m/vm 'cs R nil-body {'vcons [['h 't] cons-body]})))

(defn- outside [n]
  (list 'Bool.not (list 'Bool.and '(<= 0 i) (list '< 'i n))))

(def ^:private forms
  (into
  [(list 'writ.lean.core/inductive 'CljM.R [] '(ret [v CljM.V]) '(thr) '(nc))
   (m/defm 'CljM.R.bind '[[x CljM.R] [f (=> CljM.V CljM.R)]] R
     '(match-as x CljM.R CljM.R (ret [v] (f v)) (thr CljM.R.thr) (nc CljM.R.nc)))
   (m/defm 'CljM.R.lift [['o OV]] R
     (list 'match-as 'o OV R '(none CljM.R.nc) '(some [v] (CljM.R.ret v))))
   (m/defm 'CljM.R.throwsQ '[[x CljM.R]] R
     '(match-as x CljM.R CljM.R (ret [v] (CljM.R.ret (CljM.V.vbool false)))
                (thr (CljM.R.ret (CljM.V.vbool true))) (nc CljM.R.nc)))
   (m/defm 'CljM.R.toOpt '[[x CljM.R]] OV
     (list 'match-as 'x R OV '(ret [v] (Option.some v)) (list 'thr m/noneV) (list 'nc m/noneV)))
   (m/defm 'CljM.thrNum1 '[[a CljM.V]] 'Bool (m/vm 'a 'Bool true '{vlong [[i] false] vdouble [[f] false]}))
   (m/defm 'CljM.thrNum2 '[[a CljM.V] [b CljM.V]] 'Bool
     (m/vm 'a 'Bool true '{vlong [[i] (CljM.thrNum1 b)] vdouble [[f] (CljM.thrNum1 b)]}))
   (m/defm 'CljM.thrCount '[[v CljM.V]] 'Bool
     (m/vm 'v 'Bool false '{vbool [[b] true] vlong [[i] true] vdouble [[f] true] vchar [[c] true]
                            vkw [[s] true] vsym [[s] true]}))
   (m/defm 'CljM.thrNthAt '[[v CljM.V] [i Int]] 'Bool
     (m/vm 'v 'Bool true {'vnil [[] false] 'vcons [['h 't] false] 'ventry [['k 'w 'r] false]
                          'vlist [['it] (outside '(Int.ofNat (CljM.clen it)))]
                          'vvec [['it] (outside '(Int.ofNat (CljM.clen it)))]
                          'vlseq [['o 'it] (outside '(Int.ofNat (CljM.clen it)))]
                          'vstr [['s] (outside '(Int.ofNat (List.length (String.toList s))))]
                          ;; (repeat x) has every index but a negative one
                          'vrep [['x] '(< i 0)]}))
   (m/defm 'CljM.thrNotNil '[[v CljM.V]] 'Bool (m/vm 'v 'Bool true '{vnil [[] false] vcons [[h t] false] ventry [[k w r] false]}))
   ;; nth's index: an integer as thrNthAt; a double is truncated (no claim); nil throws on any
   ;; collection, nil included; any other index throws on everything but nil
   (m/defm 'CljM.thrNth '[[v CljM.V] [k CljM.V]] 'Bool
     (m/vm 'k 'Bool '(CljM.thrNotNil v)
           '{vlong [[i] (if (CljM.inInt i) (CljM.thrNthAt v i) true)] vdouble [[f] false]
             vnil [[] (Bool.or (CljM.isNil v) (CljM.thrNotNil v))]}))
   ;; a value called with one argument: a keyword, symbol, map or set looks it up; a vector
   ;; (or map entry) throws unless it is an integer index inside it; nil, a boolean, number,
   ;; character, string or seq is no function
   (m/defm 'CljM.thrInvoke '[[f CljM.V] [x CljM.V]] 'Bool
     (m/vm 'f 'Bool true {'vkw [['s] false] 'vsym [['s] false] 'vmap [['e] false] 'vset [['e] false] 'vumap [['e] false]
                          'vcons [['h 't] false] 'ventry [['k 'w 'r] false]
                          'vvec [['it] (m/vm 'x 'Bool true {'vlong [['i] (list 'if '(CljM.inInt i)
                                                                                (outside '(Int.ofNat (CljM.clen it))) true)]})]}))
   ;; with two arguments only keywords, symbols and maps are functions (a set takes one)
   (m/defm 'CljM.thrInvoke3 '[[f CljM.V] [x CljM.V] [d CljM.V]] 'Bool
     (m/vm 'f 'Bool true '{vkw [[s] false] vsym [[s] false] vmap [[e] false] vumap [[e] false]
                           vcons [[h t] false] ventry [[k w r] false]}))
 (m/defm 'CljM.R.soft '[[x CljM.R]] R
     '(match-as x CljM.R CljM.R (ret [v] (CljM.R.ret v)) (thr CljM.R.nc) (nc CljM.R.nc)))
   (m/defm 'CljM.R.ordered '[[o Bool] [x CljM.R]] R '(if o x (CljM.R.soft x)))
   ;; the elements of a seqable (ordered) value: thr where seq throws on it
   (m/defm 'CljM.R.elems '[[v CljM.V]] R '(if (CljM.thrCount v) CljM.R.thr (CljM.R.lift (CljM.elems v))))
   (m/defm 'CljM.R.oelems '[[v CljM.V]] R '(if (CljM.thrCount v) CljM.R.thr (CljM.R.lift (CljM.oelems v))))
   (rfold 'CljM.R.mapC [['f F1R] '[cs CljM.V]] '(CljM.R.ret CljM.V.vnil)
          (rb '(f h) 'y (rb '(CljM.R.mapC f t) 'r '(CljM.R.ret (CljM.V.vcons y r)))))
   (rfold 'CljM.R.filterC [['f F1R] '[keep Bool] '[cs CljM.V]] '(CljM.R.ret CljM.V.vnil)
          (rb '(f h) 'q (rb '(CljM.R.filterC f keep t) 'r
                            '(if (CljM.truthy q) (if keep (CljM.R.ret (CljM.V.vcons h r)) (CljM.R.ret r))
                                 (if keep (CljM.R.ret r) (CljM.R.ret (CljM.V.vcons h r)))))))
   (rfold 'CljM.R.keepC [['f F1R] '[cs CljM.V]] '(CljM.R.ret CljM.V.vnil)
          (rb '(f h) 'y (rb '(CljM.R.keepC f t) 'r '(if (CljM.isNil y) (CljM.R.ret r) (CljM.R.ret (CljM.V.vcons y r))))))
   (rfold 'CljM.R.foldC [['f F2R] '[acc CljM.V] '[cs CljM.V]] '(CljM.R.ret acc)
          (rb '(f acc h) 'a2 '(CljM.R.foldC f a2 t)))
   (rfold 'CljM.R.someC [['f F1R] '[cs CljM.V]] '(CljM.R.ret CljM.V.vnil)
          (rb '(f h) 'y '(if (CljM.truthy y) (CljM.R.ret y) (CljM.R.someC f t))))
   (rfold 'CljM.R.everyC [['f F1R] '[cs CljM.V]] '(CljM.R.ret (CljM.V.vbool true))
          (rb '(f h) 'y '(if (CljM.truthy y) (CljM.R.everyC f t) (CljM.R.ret (CljM.V.vbool false)))))
   (rfold 'CljM.R.groupC [['f F1R] '[acc CljM.V] '[cs CljM.V]] '(CljM.R.ret acc)
          (rb '(f h) 'k (rb '(CljM.R.lift (CljM.get3 acc k (CljM.V.vvec CljM.V.vnil))) 'g
                            (rb '(CljM.R.lift (CljM.conj1 g h)) 'g2
                                (rb '(CljM.R.lift (CljM.assoc acc k g2)) 'a2 '(CljM.R.groupC f a2 t))))))
   ;; the lazy ones (map, filter, remove, keep) answer as if realised: the translator softens
   ;; them (thr → nc) where the result may not be realised in full
   (m/defm 'CljM.R.map [['f F1R] '[v CljM.V]] R
     (rb '(CljM.R.elems v) 'it (list 'CljM.R.ordered '(CljM.ord v) (rb '(CljM.R.mapC f it) 'r '(CljM.R.ret (CljM.mkSeq (CljM.ord v) r))))))
   (m/defm 'CljM.R.mapv [['f F1R] '[v CljM.V]] R
     (rb '(CljM.R.oelems v) 'it (rb '(CljM.R.mapC f it) 'r '(CljM.R.ret (CljM.V.vvec r)))))
   (m/defm 'CljM.R.filter [['f F1R] '[v CljM.V]] R
     (rb '(CljM.R.elems v) 'it (list 'CljM.R.ordered '(CljM.ord v) (rb '(CljM.R.filterC f true it) 'r '(CljM.R.ret (CljM.mkSeq (CljM.ord v) r))))))
   (m/defm 'CljM.R.remove [['f F1R] '[v CljM.V]] R
     (rb '(CljM.R.elems v) 'it (list 'CljM.R.ordered '(CljM.ord v) (rb '(CljM.R.filterC f false it) 'r '(CljM.R.ret (CljM.mkSeq (CljM.ord v) r))))))
   (m/defm 'CljM.R.filterv [['f F1R] '[v CljM.V]] R
     (rb '(CljM.R.oelems v) 'it (rb '(CljM.R.filterC f true it) 'r '(CljM.R.ret (CljM.V.vvec r)))))
   (m/defm 'CljM.R.keep [['f F1R] '[v CljM.V]] R
     (rb '(CljM.R.elems v) 'it (list 'CljM.R.ordered '(CljM.ord v) (rb '(CljM.R.keepC f it) 'r '(CljM.R.ret (CljM.mkSeq (CljM.ord v) r))))))
   (m/defm 'CljM.R.reduce [['f0 R] ['f F2R] '[v CljM.V]] R
     (rb '(CljM.R.oelems v) 'it (m/vm 'it R 'f0 '{vcons [[h t] (CljM.R.foldC f h t)]})))
   (m/defm 'CljM.R.reduce3 [['f F2R] '[init CljM.V] '[v CljM.V]] R
     (rb '(CljM.R.oelems v) 'it '(CljM.R.foldC f init it)))
   ;; some / every? short-circuit in order; on a hash-ordered seq a call that does not return
   ;; is no claim (Clojure's order may reach it before or after the answer)
   (m/defm 'CljM.R.some [['f F1R] '[v CljM.V]] R
     (rb '(CljM.R.elems v) 'it
         (list 'if '(CljM.ord v) '(CljM.R.someC f it)
               (rb '(CljM.R.soft (CljM.R.mapC f it)) 'rs
                   '(if (CljM.agree (CljM.firstTruthy rs) rs) (CljM.R.ret (CljM.firstTruthy rs)) CljM.R.nc)))))
   (m/defm 'CljM.R.every [['f F1R] '[v CljM.V]] R
     (rb '(CljM.R.elems v) 'it
         (list 'if '(CljM.ord v) '(CljM.R.everyC f it)
               (rb '(CljM.R.soft (CljM.R.mapC f it)) 'rs '(CljM.R.ret (CljM.V.vbool (CljM.allTruthy rs)))))))
   (m/defm 'CljM.R.groupBy [['f F1R] '[v CljM.V]] R
     (rb '(CljM.R.oelems v) 'it '(CljM.R.groupC f (CljM.V.vmap CljM.V.vnil) it)))
   ;; R.lift matches on an Option, which the constructor lemmas do not enumerate: its own
   (list 'writ.lean.core/theorem 'CljM.R.lift_some '[v :- CljM.V]
         '(= CljM.R (CljM.R.lift (Option.some v)) (CljM.R.ret v)) '(rfl))
   (list 'writ.lean.core/theorem 'CljM.R.lift_none []
         (list '= R (list 'CljM.R.lift m/noneV) 'CljM.R.nc) '(rfl))
   (list 'writ.lean.core/theorem 'CljM.R.lift_bind
         '[x :- (Option CljM.V), f :- (=> CljM.V (Option CljM.V))]
         '(= CljM.R (CljM.R.lift (Option.bind x f)) (CljM.R.bind (CljM.R.lift x) (fn [v :- CljM.V] (CljM.R.lift (f v)))))
         '(cases x) '(all_goals (rfl)))
   ;; binds reassociated, so an op's continuation meets the next; throws? of a result that
   ;; only rebuilds a value is throws? of what it binds
   (list 'writ.lean.core/theorem 'CljM.R.bind_assoc '[x :- CljM.R, f :- (=> CljM.V CljM.R), g :- (=> CljM.V CljM.R)]
         '(= CljM.R (CljM.R.bind (CljM.R.bind x f) g) (CljM.R.bind x (fn [v :- CljM.V] (CljM.R.bind (f v) g))))
         '(cases x) '(all_goals (rfl)))
   (list 'writ.lean.core/theorem 'CljM.R.throwsQ_bind_ret '[x :- CljM.R, g :- (=> CljM.V CljM.V)]
         '(= CljM.R (CljM.R.throwsQ (CljM.R.bind x (fn [v :- CljM.V] (CljM.R.ret (g v))))) (CljM.R.throwsQ x))
         '(cases x) '(all_goals (rfl)))]
   ;; a recursive group's fixpoint in throw mode: nc when the fuel runs out
   (map #(m/fix-form "CljM.rfix" R 'CljM.R.nc %) (range 1 (inc m/max-fix-arity)))))

(def ^:private lift-lemmas ["CljM.R.lift_some" "CljM.R.lift_none" "CljM.R.lift_bind"])

(def ^:private bind-lemmas ["CljM.R.bind_assoc" "CljM.R.throwsQ_bind_ret"])

(defn installed? []
  (some? (env/lookup (a/env) (name/from-string (str "CljM.rfix" m/max-fix-arity)))))

(defn install!
  "Install the model (if needed), `CljM.R`, its ops and the throw predicates, and add R.lift's
   lemmas to the `clj_model` simp set (the other ops' lemmas are made on demand, as every
   op's). Idempotent."
  []
  (m/install-model!)
  (config/off-the-clock
   (fn []
     (locking #'install!
       (when-not (installed?)
         (m/eval-forms! forms)
         (swap! state/lean-env
                (fn [e] (-> (attrs/add-to-simp-set e "clj_model" (into lift-lemmas bind-lemmas))
                            (env/update-extension :clj-model-lemmas {} assoc "CljM.R.lift" lift-lemmas))))))))
  :installed)

(defn evaluate
  "Have the kernel evaluate the throw-mode term `form` (of type `CljM.R`). Returns {:ret edn},
   :thr or :nc."
  [form]
  (let [r (m/evaluate (list 'CljM.R.toOpt form))]
    (if r
      {:ret (:some r)}
      (if (m/evaluate (list 'CljM.R.toOpt (list 'CljM.R.throwsQ form))) :thr :nc))))
