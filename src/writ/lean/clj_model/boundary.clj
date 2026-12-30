(ns writ.lean.clj-model.boundary
  "Where the DSL's types meet the Clojure model: codecs `enc_T : T → CljM.V`,
   `dec_T : CljM.V → Option T` and a default `d_T`, and `define-modelled!`, which turns a plain
   Clojure function into kernel definitions:

     f.clj : CljM.V → … → Option CljM.V          the translated source (kernel-checked)
     f     : T → … → R := λ x…, Option.getD (Option.bind (f.clj (enc x)…) dec_R) d_R

   `f` is marked irreducible. The conformance statement
     f.conforms : ∀ x…, Option.isSome (Option.bind (f.clj (enc x)…) dec_R) = true
   is stored (never as an axiom), and `prove-conforms!` proves it (without tactics:
   writ.lean.clj-model.proof/default-script, or .recursion for a model entering a recursive
   group), adds f.spec : ∀ x…, Option.bind (f.clj (enc x)…) dec_R = some (f x), and the status
   becomes :proved.

   The :tested gap. In :tested, `f` is a definition proofs can unfold, so a theorem about `f`
   holds of the MODEL, which answers the default d_R where it makes no claim: for
   `(fn [x] (when (pos? x) x))` at Int, `f -1 = 0` is provable while Jolt returns nil. :proved closes the gap for inputs of the declared types: f.conforms says the model
   answers on all of them, and f.spec ties `f` to that answer. A law stated over `f.clj`
   directly (an `Option CljM.V` equation) has no gap: it is a claim about Clojure wherever it
   says `some`.

   Codecs: Nat (dec requires 0 ≤ i), Int, Bool, String; a keyword or a symbol from the String
   of its full name (`keyword-codec`, `symbol-codec`); `List T` (a vector; dec accepts nil, a
   list, a vector or an ordered seq; `list-rep-codec` encodes it as a list or a lazy seq
   instead), `Option T` (`none` is nil; refused when T's decoder accepts nil), `Prod A B` (a
   2-vector) and Float (a double), generated per type as `CljM.enc_<T>` / `CljM.dec_<T>` over
   polymorphic helpers. A function `A → … → B` has an encoder only, into the model's function
   sort (`fn-codec`): a parameter of that sort in `f.clj` (translate's :fn-params). `define-modelled!` takes the parameters' codecs given, for a parameter
   whose representation its type does not fix.

   Left out from Ansatz: everything that runs (the runtime wrapper, `paranoid-call`, the
   codecs' `->clj` conversions, `emit-foreign!`), the DSL `Value` codec (writ has no `Value`
   type), structure and Subtype codecs, and `port!` with its `a/csimp` registration (writ's
   laws are about the Clojure code, never rewritten in the DSL).

   Ported from Ansatz's src/ansatz/clj_model/boundary.clj (Apache 2.0). See NOTICE."
  (:require [clojure.string :as str]
            [clojure.java.io :as io]
            [writ.hash]
            [writ.lean.core :as a]
            [writ.lean.config :as config]
            [writ.lean.state :as state]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.keyed :as keyed]
            [writ.lean.clj-model.proof :as proof]
            [writ.lean.clj-model.translate :as translate]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.surface.elaborate :as elab]
            [writ.lean.surface.ingest :as ingest]))

;; ── Kernel codecs ───────────────────────────────────────────────────────────────────────

(defn- defm [nm params ret body]
  (list 'writ.lean.core/defn nm (vec (mapcat (fn [[p t]] [p :- t]) params)) ret body))

(defn- dec-form [nm ty ct body]
  (defm nm '[[v CljM.V]] (list 'Option ty)
    (list* 'match-as 'v 'CljM.V (list 'Option ty)
           (map (fn [[c fs]]
                  (if (= c ct) (list c '[i] body)
                      (let [none (list (symbol "@Option.none") ty)]
                        (if (empty? fs) (list c none) (list c (vec (repeatedly (count fs) #(gensym "_"))) none)))))
                m/ctors))))

(def ^:private scalar-forms
  [(defm 'CljM.encNat '[[n Nat]] 'CljM.V '(CljM.V.vlong (Int.ofNat n)))
   (dec-form 'CljM.decNat 'Nat 'vlong (list 'if '(<= 0 i) '(Option.some (Int.toNat i)) (list (symbol "@Option.none") 'Nat)))
   (defm 'CljM.encInt '[[n Int]] 'CljM.V '(CljM.V.vlong n))
   (dec-form 'CljM.decInt 'Int 'vlong '(Option.some i))
   (defm 'CljM.encBool '[[b Bool]] 'CljM.V '(CljM.V.vbool b))
   (dec-form 'CljM.decBool 'Bool 'vbool '(Option.some i))
   (defm 'CljM.encString '[[s String]] 'CljM.V '(CljM.V.vstr s))
   (dec-form 'CljM.decString 'String 'vstr '(Option.some i))
   ;; a keyword or a symbol by its full name ("ns/name" or "name")
   (defm 'CljM.encKw '[[s String]] 'CljM.V '(CljM.V.vkw s))
   (dec-form 'CljM.decKw 'String 'vkw '(Option.some i))
   (defm 'CljM.encSym '[[s String]] 'CljM.V '(CljM.V.vsym s))
   (dec-form 'CljM.decSym 'String 'vsym '(Option.some i))
   ;; once, for f.spec: a conforming result is `some` of its getD
   '(writ.lean.core/theorem CljM.some_getD [α :- Type, o :- (Option α), d :- α,
                                            h :- (= Bool (Option.isSome o) true)]
                            (= (Option α) o (Option.some (Option.getD o d)))
                            ;; `Option.isSome none` is no constructor until isSome unfolds
                            (cases o) (simp_all [Option.isSome]) (rfl))])

(defn- installed-const? [n] (some? (env/lookup (a/env) (name/from-string n))))

(defn install-codecs!
  "Install the model (if needed) and the scalar codecs."
  []
  (m/install-model!)
  (config/off-the-clock
   (fn []
     (locking #'install-codecs!
       (when-not (installed-const? "CljM.decSym")
         (m/eval-forms! scalar-forms)))))
  :installed)

;; ── Per-type boundary ───────────────────────────────────────────────────────────────────

(defn codec
  "The boundary of a type form: kernel enc/dec names and the default term."
  [ty]
  (case ty
    Nat {:enc "CljM.encNat" :dec "CljM.decNat" :default 0}
    Int {:enc "CljM.encInt" :dec "CljM.decInt" :default 0}
    Bool {:enc "CljM.encBool" :dec "CljM.decBool" :default false}
    String {:enc "CljM.encString" :dec "CljM.decString" :default ""}
    ((requiring-resolve 'writ.lean.clj-model.boundary/compound-codec) ty)))

;; ── Compound codecs (G2) ────────────────────────────────────────────────────────────────

(defn- none-t [t] (list (symbol "@Option.none") t))
(defn- nil-list [t] (list (symbol "@List.nil") t))

(def ^:private poly-forms
  (let [A '[α :- Type :implicit] AB '[α :- Type :implicit, β :- Type :implicit]
        defn* (fn [nm params ret body] (list 'writ.lean.core/defn nm params ret body))
        ;; an ordered sequential's items: a vector, a list, an ordered seq
        seq-arms (fn [ret k] {'vlist [['it] (k 'it)] 'vvec [['it] (k 'it)]
                              'vlseq [['o 'it] (list 'if 'o (k 'it) (none-t ret))]})
        pair (list 'if '(== (CljM.clen c) 2)
                   '(Option.bind (da (CljM.hd c))
                                 (fn [a :- α] (Option.bind (db (CljM.hd (CljM.tl c))) (fn [b :- β] (Option.some (Prod.mk a b))))))
                   (none-t '(Prod α β)))]
    [(defn* 'CljM.encListC (into A '[e :- (=> α CljM.V), xs :- (List α)]) 'CljM.V
       '(match-as xs (List α) CljM.V (nil CljM.V.vnil) (cons [h t] (CljM.V.vcons (e h) (CljM.encListC e t)))))
     (defn* 'CljM.encList (into A '[e :- (=> α CljM.V), xs :- (List α)]) 'CljM.V '(CljM.V.vvec (CljM.encListC e xs)))
     (defn* 'CljM.decListC (into A '[d :- (=> CljM.V (Option α)), c :- CljM.V]) '(Option (List α))
       (m/vm 'c '(Option (List α)) (none-t '(List α))
             {'vnil [[] (list 'Option.some (nil-list 'α))]
              'vcons [['h 't] '(Option.bind (d h) (fn [x :- α] (Option.bind (CljM.decListC d t)
                                                                            (fn [r :- (List α)] (Option.some (List.cons x r))))))]}))
     (defn* 'CljM.decList (into A '[d :- (=> CljM.V (Option α)), v :- CljM.V]) '(Option (List α))
       (m/vm 'v '(Option (List α)) (none-t '(List α))
             (assoc (seq-arms '(List α) (fn [it] (list 'CljM.decListC 'd it)))
                    'vnil [[] (list 'Option.some (nil-list 'α))])))
     (defn* 'CljM.encOption (into A '[e :- (=> α CljM.V), o :- (Option α)]) 'CljM.V
       '(match-as o (Option α) CljM.V (none CljM.V.vnil) (some [x] (e x))))
     (defn* 'CljM.decOption (into A '[d :- (=> CljM.V (Option α)), v :- CljM.V]) '(Option (Option α))
       (list 'if '(CljM.isNil v) (list 'Option.some (none-t 'α))
             '(Option.bind (d v) (fn [x :- α] (Option.some (Option.some x))))))
     (defn* 'CljM.encProd (into AB '[ea :- (=> α CljM.V), eb :- (=> β CljM.V), p :- (Prod α β)]) 'CljM.V
       '(CljM.V.vvec (CljM.V.vcons (ea (Prod.fst p)) (CljM.V.vcons (eb (Prod.snd p)) CljM.V.vnil))))
     (defn* 'CljM.decProd (into AB '[da :- (=> CljM.V (Option α)), db :- (=> CljM.V (Option β)), v :- CljM.V]) '(Option (Prod α β))
       (m/vm 'v '(Option (Prod α β)) (none-t '(Prod α β)) (seq-arms '(Prod α β) (fn [it] (list 'let ['c it] pair)))))
     '(writ.lean.core/defn CljM.encFloat [f :- Float] CljM.V (CljM.V.vdouble f))
     (m/defm 'CljM.decFloat '[[v CljM.V]] '(Option Float) (m/vm 'v '(Option Float) (none-t 'Float) {'vdouble [['f] '(Option.some f)]}))
     ;; Double/Float conformance at runtime is `number?`, covering both integers and doubles
     '(writ.lean.core/inductive CljM.Num [] (nint [i Int]) (nflt [f Float]))
     '(writ.lean.core/defn CljM.encNum [n :- CljM.Num] CljM.V
        (match-as n CljM.Num CljM.V (nint [i] (CljM.V.vlong i)) (nflt [f] (CljM.V.vdouble f))))
     (m/defm 'CljM.decNum '[[v CljM.V]] '(Option CljM.Num)
       (m/vm 'v '(Option CljM.Num) (none-t 'CljM.Num)
             {'vlong [['i] '(Option.some (CljM.Num.nint i))]
              'vdouble [['f] '(Option.some (CljM.Num.nflt f))]}))
     '(writ.lean.core/theorem CljM.decNum_encNum [n :- CljM.Num]
        (= (Option CljM.Num) (CljM.decNum (CljM.encNum n)) (Option.some n))
        (cases n) (all_goals (rfl)))
     '(writ.lean.core/theorem CljM.numberQ_encNum [n :- CljM.Num]
        (= (Option CljM.V) (CljM.numberQ (CljM.encNum n)) (Option.some (CljM.V.vbool true)))
        (cases n) (all_goals (rfl)))]))

(defn- install-poly! []
  (install-codecs!)
  (config/off-the-clock
   (fn []
     (locking #'install-codecs!
       (when-not (installed-const? "CljM.numberQ_encNum")
         (m/eval-forms! poly-forms))))))

(defn- mangle [ty]
  (cond (seq? ty) (str/join "_" (map mangle ty))
        :else (str/replace (str ty) #"[^A-Za-z0-9]" "_")))

(defn- define-codec! [enc forms]
  (config/off-the-clock
   (fn []
     (locking #'install-codecs!
       (when-not (installed-const? enc)
         (m/eval-forms! forms))))))

(def keyword-codec
  "A keyword as the String of its full name, `CljM.V.vkw s`. Every String is taken, so a
   statement over it covers every keyword (and strings no keyword has)."
  {:enc "CljM.encKw" :dec "CljM.decKw" :default ""})

(def symbol-codec
  "A symbol as the String of its full name, `CljM.V.vsym s`."
  {:enc "CljM.encSym" :dec "CljM.decSym" :default ""})

(declare compound-codec)

(defn list-rep-codec
  "The codec of a `List T` (T's codec from `codec`) carried as `rep`: :vector (the `List`
   codec), :list (a PersistentList, `vlist`) or :seq (an ordered seq, a lazy seq's `vlseq
   true`). The decoder is the `List` one, which reads all three."
  [rep elem-type]
  (let [ty (list 'List elem-type)
        base (codec ty)]
    (if (= :vector rep)
      base
      (let [c1 (codec elem-type)
            enc (str "CljM.enc" (case rep :list "L" :seq "S") "_" (mangle ty))
            wrap (case rep :list '(CljM.V.vlist) :seq '(CljM.V.vlseq true))]
        (define-codec! enc
          [(list 'writ.lean.core/defn (symbol enc) ['x :- ty] 'CljM.V
                 (concat wrap [(list 'CljM.encListC (symbol (:enc c1)) 'x)]))])
        (assoc base :enc enc)))))

(defn compound-codec
  "The boundary of a compound type form (List, Option, Prod, Float): monomorphic
   `CljM.enc_<T>`/`CljM.dec_<T>` defined on first use."
  [ty]
  (install-poly!)
  (let [head (if (seq? ty) (first ty) ty)
        enc (str "CljM.enc_" (mangle ty)) dec (str "CljM.dec_" (mangle ty))
        inner (when (seq? ty) (mapv codec (rest ty)))
        [c1 c2] inner
        sym symbol
        mono (fn [enc-body dec-body]
               (define-codec! enc
                 [(list 'writ.lean.core/defn (sym enc) ['x :- ty] 'CljM.V enc-body)
                  (list 'writ.lean.core/defn (sym dec) ['v :- 'CljM.V] (list 'Option ty) dec-body)]))]
    (case head
      List (do (mono (list 'CljM.encList (sym (:enc c1)) 'x) (list 'CljM.decList (sym (:dec c1)) 'v))
               {:enc enc :dec dec :default (nil-list (second ty)) :nil? true})
      Option (do (when (:nil? c1)
                   (throw (ex-info (str "clj-model: no codec for " (pr-str ty) ": its element can be nil, so nil would be ambiguous")
                                   {:kind :clj-model/no-codec :type ty})))
                 (mono (list 'CljM.encOption (sym (:enc c1)) 'x) (list 'CljM.decOption (sym (:dec c1)) 'v))
                 {:enc enc :dec dec :default (none-t (second ty)) :nil? true})
      Prod (do (mono (list 'CljM.encProd (sym (:enc c1)) (sym (:enc c2)) 'x) (list 'CljM.decProd (sym (:dec c1)) (sym (:dec c2)) 'v))
               {:enc enc :dec dec :default (list 'Prod.mk (:default c1) (:default c2))})
      Float {:enc "CljM.encFloat" :dec "CljM.decFloat" :default 0.0}
      (throw (ex-info (str "clj-model: no boundary codec for " (pr-str ty)
                           " (Nat, Int, Bool, String, Float, List, Option, Prod)")
                      {:kind :clj-model/no-codec :type ty})))))

;; ── Value codecs (a law's bound values) ─────────────────────────────────────────────────
;; A law quantifies over the values writ draws of a type. A type whose values are one kernel
;; parameter per representation (the scalars, a list of scalars) has a codec above; a
;; compound value inside a collection (a list of records, a map, a set) needs one kernel type
;; whose encodings take in every value writ draws, in every representation. `value-codec`
;; builds that encoder from a descriptor (writ.lean.clj-model.laws makes them from writ's
;; types):
;;   [:scalar kty enc eq]       a scalar codec; `eq` a kernel equality fn form, or nil
;;   [:opt d]                   Option: none is nil
;;   [:tuple d …]               nested Prod, a vector
;;   [:record [[k d opt?] …]]   nested Prod, an open record: its fields, then any value whose
;;                              entries are its others, a map of no claimed order (vumap); an
;;                              optional field is Option (Option T): absent, nil, a value;
;;                              [:record fields :closed] its fields alone (vumap too)
;;   [:list d]                  Option (Prod Bool (Prod Bool (List T))): nil, or a vector, a
;;                              list or an ordered seq of T
;;   [:vec d]                   List T, a vector ([:plist d] a list, [:lseq d] an ordered seq)
;;   [:set d]                   List T, a set of its distinct elements (by T's `eq`)
;;   [:map dk dv]               List (Prod K V), a map of its distinct keys (by K's `eq`)
;;   [:index k drec dk]         List R, a map from each record's field k to the record
;;   [:data name [[ctor [d …]] …]]  an inductive, `[:ctor field …]`; a field [:self] is the type
;;   [:lits [l …]]              an inductive of one constructor per literal (a keyword, string,
;;                              integer or boolean), encoded as that literal: exactly the values
;;                              of a choice of literals, (Or :white :black)
;; Maps and sets keep each key's last occurrence, so the encodings are exactly the maps and
;; sets with distinct keys, in every order: a map of at most 8 entries iterates in its chain's
;; order (an array map, built in any order writ chooses), one of 9+ entries and a set of 2+
;; elements in an order the model does not claim (colls: their seqs are `vlseq false`).

(def ^:private wf-any-form
  "`CljM.wfAny k x`: x as a value (k 0), a chain of items (1) or a chain of entries (2), its
   parts that are none (a bare chain cell, a `vrep`, a collection whose items are no chain)
   made `vnil`, so every value is one the model's ops answer on; the identity on the encoding
   of every Clojure value (`encode`, clj-model-values-test)."
  (let [w (fn [k x] (list 'CljM.wfAny k x))
        value '{vcons [[h t] CljM.V.vnil] ventry [[k v r] CljM.V.vnil] vrep [[x] CljM.V.vnil]}
        arm (fn [[ct fs]]
              (let [bs (mapv (comp symbol #(str "f" %)) (range (count fs)))
                    self (if (seq bs) (list* (m/c ct) bs) (m/c ct))
                    as-value (cond (contains? value ct) 'CljM.V.vnil
                                   ('#{vlist vvec vset} ct) (m/c ct (w 1 (first bs)))
                                   (= 'vlseq ct) (m/c ct (first bs) (w 1 (second bs)))
                                   ('#{vmap vumap} ct) (m/c ct (w 2 (first bs)))
                                   (= 'vrec ct) (m/c ct (first bs) (w 2 (second bs)))
                                   (= 'vment ct) (m/c ct (w 0 (first bs)) (w 0 (second bs)))
                                   :else self)
                    as-chain (if (= 'vcons ct) (m/c ct (w 0 (first bs)) (w 1 (second bs))) 'CljM.V.vnil)
                    as-entries (if (= 'ventry ct) (m/c ct (w 0 (first bs)) (w 0 (second bs)) (w 2 (nth bs 2))) 'CljM.V.vnil)
                    body (list 'if '(== k 0) as-value (list 'if '(== k 1) as-chain as-entries))]
                (if (seq bs) (list ct bs body) (list ct body))))]
    (list 'writ.lean.core/defn 'CljM.wfAny '[k :- Nat, x :- CljM.V] 'CljM.V
          (list* 'match-as 'x 'CljM.V 'CljM.V (map arm m/ctors)))))

(def ^:private value-poly-forms
  (let [AK '[α :- Type :implicit, κ :- Type :implicit]
        A '[α :- Type :implicit]
        defn* (fn [nm params ret body] (list 'writ.lean.core/defn nm params ret body))
        rep '(Option (Prod Bool (Prod Bool (List α))))]
    [(defn* 'CljM.memBy (into AK '[eq :- (=> κ (=> κ Bool)), key :- (=> α κ), k :- κ, xs :- (List α)]) 'Bool
       '(match-as xs (List α) Bool (nil false) (cons [h t] (Bool.or (eq k (key h)) (CljM.memBy eq key k t)))))
     (defn* 'CljM.dedupBy (into AK '[eq :- (=> κ (=> κ Bool)), key :- (=> α κ), xs :- (List α)]) '(List α)
       (list 'match-as 'xs '(List α) '(List α) (list 'nil (nil-list 'α))
             '(cons [h t] (if (CljM.memBy eq key (key h) t) (CljM.dedupBy eq key t) (List.cons h (CljM.dedupBy eq key t))))))
     (defn* 'CljM.entC (into A '[kf :- (=> α CljM.V), vf :- (=> α CljM.V), xs :- (List α)]) 'CljM.V
       '(match-as xs (List α) CljM.V (nil CljM.V.vnil) (cons [h t] (CljM.V.ventry (kf h) (vf h) (CljM.entC kf vf t)))))
     (defn* 'CljM.encRep (into A ['e :- '(=> α CljM.V), 'o :- rep]) 'CljM.V
       (list 'match-as 'o rep 'CljM.V '(none CljM.V.vnil)
             '(some [p] (if (Prod.fst p) (CljM.V.vvec (CljM.encListC e (Prod.snd (Prod.snd p))))
                            (if (Prod.fst (Prod.snd p)) (CljM.V.vlist (CljM.encListC e (Prod.snd (Prod.snd p))))
                                (CljM.V.vlseq true (CljM.encListC e (Prod.snd (Prod.snd p)))))))))
     wf-any-form
     ;; a value of Any: any model value, in a type of its own so a proof tells it from an open
     ;; record's other entries, which are a bare `CljM.V`
     '(writ.lean.core/inductive CljM.AnyV [] (mk [v CljM.V]))
     (defn* 'CljM.encAny '[x :- CljM.AnyV] 'CljM.V '(match-as x CljM.AnyV CljM.V (mk [v] (CljM.wfAny 0 v))))]))

(defn- install-value-poly! []
  (install-poly!)
  (config/off-the-clock
   (fn []
     (locking #'install-codecs!
       (when-not (installed-const? "CljM.encAny")
         (m/eval-forms! value-poly-forms))))))

(defn float-codec
  "The codec of a Float, CljM.encFloat installed (with the other polymorphic codecs) on first
  use: a law over a Double alone names it with no compound codec to install it first. Not
  in every session's base: there it makes each law that fails to check seconds slower."
  []
  (install-poly!)
  {:enc "CljM.encFloat"})

(defn- prod-type [tys] (reduce (fn [acc t] (list 'Prod t acc)) (reverse tys)))

(defn- prod-parts
  "The terms of the parts of `x`, a nested Prod of n parts."
  [x n]
  (if (= 1 n) [x] (into [(list 'Prod.fst x)] (prod-parts (list 'Prod.snd x) (dec n)))))

(defn- lam [ty body-fn] (let [p (gensym "p")] (list 'fn [p :- ty] (body-fn p))))

(declare value-codec)

(defn- enc-app [c x] (list (symbol (:enc c)) x))

(defn- chain-form [xs] (reduce (fn [acc x] (list 'CljM.V.vcons x acc)) 'CljM.V.vnil (reverse xs)))

(defn- data-codec!
  "The inductive of data descriptor d and its encoder."
  [nm ctors enc]
  (let [ty (symbol (str nm))
        self? #(= [:self] %)
        fty (fn [d] (if (self? d) ty (:ty (value-codec d))))
        fenc (fn [d x] (if (self? d) (list (symbol enc) x) (enc-app (value-codec d) x)))]
    (config/off-the-clock
     (fn []
       (locking #'install-codecs!
         (when-not (installed-const? enc)
           (m/eval-forms!
            [(list* 'writ.lean.core/inductive ty []
                    (for [[c ds] ctors]
                      (list* (symbol c) (map-indexed (fn [i d] [(symbol (str "f" i)) (fty d)]) ds))))
             (list 'writ.lean.core/defn (symbol enc) ['x :- ty] 'CljM.V
                   (list* 'match-as 'x ty 'CljM.V
                          (for [[c ds] ctors
                                :let [fs (mapv #(symbol (str "f" %)) (range (count ds)))]]
                            (if (empty? ds)
                              (list (symbol c) (list 'CljM.V.vvec (chain-form [(list 'CljM.V.vkw (str c))])))
                              (list (symbol c) fs
                                    (list 'CljM.V.vvec (chain-form (into [(list 'CljM.V.vkw (str c))]
                                                                         (map fenc ds fs)))))))))])))))
    {:ty ty :enc enc}))

;; Each kind of value descriptor: (codec d define!) its codec, define! (fn [ty body]) defining
;; the encoder of d (the name value-codec gave it) with that type and body.

(declare value-codec)

(defn- no-codec! [what d]
  (throw (ex-info (str "clj-model: no codec for " what) {:kind :clj-model/no-codec :type d})))

(defn- tuple-codec [d define!]
  (let [cs (mapv value-codec (rest d))
        ty (prod-type (map :ty cs))]
    (cond-> (define! ty (list 'CljM.V.vvec (chain-form (map enc-app cs (prod-parts 'x (count cs))))))
      ;; a tuple of keys is a key: Clojure's = on vectors is part by part
      (every? :eq cs)
      (assoc :eq (list 'fn ['a :- ty]
                       (list 'fn ['b :- ty]
                             (reduce (fn [acc [c pa pb]] (list 'Bool.and (list (list (:eq c) pa) pb) acc))
                                     true
                                     (reverse (map vector cs (prod-parts 'a (count cs)) (prod-parts 'b (count cs)))))))))))

(defn record-key
  "The `CljM.V` of a record's key k: a keyword, a string or an integer, as `m/encode` encodes
   the literal, so :p1 and \"p1\" stay two keys (one was read as the keyword of the string past
   its first char, which made \"p1\" and \"q1\" one key, :1)."
  [k]
  (when-not (or (keyword? k) (string? k) (int? k))
    (throw (ex-info "clj-model: a record key is a keyword, a string or an integer" {:key k})))
  (m/encode k))

(defn- record-entry
  "The entry chain `acc` with field k (codec c, its part of the product `part`) before it. An
   optional field's match names `acc` through a let, once, so a record of n optional fields
   is not 2^n copies of its last entries (writ-c7d.176)."
  [acc [[k _ opt?] c part]]
  (let [kw (record-key k)]
    (if opt?
      (let [y (gensym "y") r (gensym "r")]
        (list 'let [r 'CljM.V acc]
              (list 'match-as part (:fty c) 'CljM.V (list 'none r)
                    (list 'some [y] (list 'CljM.V.ventry kw (list 'CljM.encOption (symbol (:enc c)) y) r)))))
      (list 'CljM.V.ventry kw (enc-app c part) acc))))

(defn- closed-record? [d] (= :closed (nth d 2 nil)))

(defn- record-codec
  "An open record: its fields, then any value whose entries, those whose key is none of the
   record's (`CljM.dropAll`), are the record's others (`CljM.restOf`), in a map whose order
   the model does not claim (`vumap`), as writ reads a
   record type (README, Records); the last part of the product is that value, a `CljM.V`. A
   closed one ([:record fields :closed], a refinement of (Closed {...})): its fields alone, in
   a map whose order is not claimed either (code may build it in any order)."
  [d define!]
  (let [fields (second d)
        closed? (closed-record? d)
        cs (mapv (fn [[_ fd opt?]] (let [c (value-codec fd)]
                                     (assoc c :fty (if opt? (list 'Option (list 'Option (:ty c))) (:ty c)))))
                 fields)
        parts (prod-parts 'x (cond-> (count cs) (not closed?) inc))
        ks (chain-form (map (comp record-key first) fields))
        entries (reduce record-entry (if closed? 'CljM.V.vnil (list 'CljM.dropAll ks (list 'CljM.restOf (peek parts))))
                        (reverse (map vector fields cs (if closed? parts (pop parts)))))]
    (if closed?
      (cond-> (define! (prod-type (map :fty cs)) (list 'CljM.V.vumap entries))
        ;; a closed record of keys, none optional, is a key: Clojure's = on maps is entry by
        ;; entry, and the encodings of two of them have the same keys
        (and (seq cs) (every? :eq cs) (not-any? #(nth % 2) fields))
        (assoc :eq (let [ty (prod-type (map :fty cs))]
                     (list 'fn ['a :- ty]
                           (list 'fn ['b :- ty]
                                 (reduce (fn [acc [c pa pb]] (list 'Bool.and (list (list (:eq c) pa) pb) acc))
                                         true
                                         (reverse (map vector cs (prod-parts 'a (count cs)) (prod-parts 'b (count cs))))))))))
      (define! (prod-type (conj (mapv :fty cs) 'CljM.V)) (list 'CljM.V.vumap entries)))))

(defn- keyed-lemmas!
  "The lemmas `=` on encodings of key descriptor d answers by (writ.lean.clj-model.keyed)."
  [d]
  (config/off-the-clock #(keyed/install! proof/simp-set d value-codec)))

(defn- set-codec [d define!]
  (let [c (value-codec (second d))
        t (:ty c)]
    (when-not (:eq c) (no-codec! (str "a set of " (pr-str (second d))) d))
    (keyed-lemmas! (second d))
    (define! (list 'List t)
      (list 'CljM.V.vset (list 'CljM.encListC (symbol (:enc c))
                               (list 'CljM.dedupBy (:eq c) (lam t identity) 'x))))))

(defn- map-codec [d define!]
  (let [[_ dk dv] d
        ck (value-codec dk) cv (value-codec dv)
        pt (list 'Prod (:ty ck) (:ty cv))]
    (when-not (:eq ck) (no-codec! (str "a map keyed by " (pr-str dk)) d))
    (keyed-lemmas! dk)
    (define! (list 'List pt)
      (list 'CljM.V.vmap (list 'CljM.entC (lam pt #(enc-app ck (list 'Prod.fst %)))
                               (lam pt #(enc-app cv (list 'Prod.snd %)))
                               (list 'CljM.dedupBy (:eq ck) (lam pt #(list 'Prod.fst %)) 'x))))))

(defn- index-codec [d define!]
  (let [[_ i drec dk] d
        ;; i: the key field's place among the record's parts, n of them
        cr (value-codec drec) ck (value-codec dk)
        ;; and the record's other entries, its last part
        n (cond-> (count (second drec)) (not (closed-record? drec)) inc)
        key-of #(nth (prod-parts % n) i)]
    (when-not (:eq ck) (no-codec! (str "an index keyed by " (pr-str dk)) d))
    (define! (list 'List (:ty cr))
      (list 'CljM.V.vmap (list 'CljM.entC (lam (:ty cr) #(enc-app ck (key-of %)))
                               (lam (:ty cr) #(enc-app cr %))
                               (list 'CljM.dedupBy (:eq ck) (lam (:ty cr) key-of) 'x))))))

(defn- lits-codec
  "The codec of [:lits ls]: an inductive with a constructor per literal, each encoded as its
  literal (`m/encode`), so its encodings are the literals and nothing else; key equality is
  the constructors' (distinct literals are distinct keys)."
  [d enc]
  (let [ls (second d)
        ty (symbol (str "CljM.W" (subs (writ.hash/sha256 (writ.hash/pr-full d)) 0 16)))
        ctors (mapv #(symbol (str "l" %)) (range (count ls)))]
    (config/off-the-clock
     (fn []
       (locking #'install-codecs!
         (when-not (installed-const? enc)
           (m/eval-forms!
            [(list* 'writ.lean.core/inductive ty [] (map list ctors))
             (list 'writ.lean.core/defn (symbol enc) ['x :- ty] 'CljM.V
                   (list* 'match-as 'x ty 'CljM.V (map (fn [c l] (list c (m/encode l))) ctors ls)))
             (list 'writ.lean.core/defn (symbol (str enc "_eq")) ['a :- ty 'b :- ty] 'Bool
                   (list* 'match-as 'a ty 'Bool
                          (map (fn [c] (list c (list* 'match-as 'b ty 'Bool
                                                      (map (fn [c2] (list c2 (= c c2))) ctors))))
                               ctors)))])))))
    {:ty ty :enc enc :eq (list 'fn ['a :- ty] (list 'fn ['b :- ty] (list (symbol (str enc "_eq")) 'a 'b)))}))

(defn- wrapped-codec
  "The codec of an option or sequence descriptor [kind d']: d''s encoder under the kind's
   wrapper."
  [d define!]
  (let [c (value-codec (second d))
        e (symbol (:enc c))
        t (:ty c)]
    (case (first d)
      :opt (define! (list 'Option t) (list 'CljM.encOption e 'x))
      :list (define! (list 'Option (list 'Prod 'Bool (list 'Prod 'Bool (list 'List t)))) (list 'CljM.encRep e 'x))
      :vec (define! (list 'List t) (list 'CljM.encList e 'x))
      :plist (define! (list 'List t) (list 'CljM.V.vlist (list 'CljM.encListC e 'x)))
      :lseq (define! (list 'List t) (list 'CljM.V.vlseq true (list 'CljM.encListC e 'x))))))

(def ^:private kind-codecs
  {:opt wrapped-codec :list wrapped-codec :vec wrapped-codec :plist wrapped-codec :lseq wrapped-codec
   :tuple tuple-codec :record record-codec :set set-codec :map map-codec :index index-codec})

(defn value-codec
  "The codec {:ty kernel-type :enc name :eq form-or-nil} of value descriptor `d` (see above),
   its encoder defined on first use as `CljM.wenc_<hash of d>`."
  [d]
  (install-value-poly!)
  (let [kind (first d)
        enc (str "CljM.wenc_" (subs (writ.hash/sha256 (writ.hash/pr-full d)) 0 16))
        define! (fn [ty body] (define-codec! enc [(list 'writ.lean.core/defn (symbol enc) ['x :- ty] 'CljM.V body)])
                  {:ty ty :enc enc})]
    (case kind
      :scalar (let [[_ ty e eq] d] {:ty ty :enc e :eq eq})
      :lits (lits-codec d enc)
      :data (let [[_ _ ctors] d]
              (data-codec! (str "CljM.W" (subs (writ.hash/sha256 (writ.hash/pr-full d)) 0 16)) ctors enc))
      (if-let [f (kind-codecs kind)]
        (f d define!)
        (throw (IllegalArgumentException. (str "No matching clause: " kind)))))))

(defn fn-codec
  "The codec of a function `A₁ → … → Aₖ → B` (kernel types `arg-types`, `ret-type`) whose
   arguments cross by `arg-codecs` and result by `ret-codec`: the model's function sort,
     CljM.encFn_<A…B> f v₁ … vₖ := dec_A₁ v₁ >>= λ a₁ … dec_Aₖ vₖ >>= λ aₖ, some (enc_B (f a₁ … aₖ))
   so a value no decoder takes is no claim. Its type is `(A₁ → … → B) → CljM.V → … → Option
   CljM.V`: a model parameter of the function sort (writ.lean.clj-model.translate, :fn-params).
   No decoder: a function is never a result. Returns {:enc name :fn-arity k :forms [...]}:
   nothing is defined until `define-modelled!` takes it (`install-fn-codec!`)."
  [arg-types arg-codecs ret-type ret-codec]
  (let [k (count arg-types)
        suffix #(subs (:enc %) (count "CljM.enc"))
        enc (str "CljM.encFn_" (str/join "_" (map suffix (conj (vec arg-codecs) ret-codec))))
        fty (reduce (fn [acc t] (list '=> t acc)) ret-type (reverse arg-types))
        vs (mapv #(symbol (str "v" %)) (range k))
        as (mapv #(symbol (str "a" %)) (range k))
        body (reduce (fn [acc [v a t c]] (list 'Option.bind (list (symbol (:dec c)) v) (list 'fn [a :- t] acc)))
                     (list 'Option.some (list (symbol (:enc ret-codec)) (list* 'f as)))
                     (reverse (map vector vs as arg-types arg-codecs)))]
    {:enc enc :fn-arity k
     :forms [(list 'writ.lean.core/defn (symbol enc) (into ['f :- fty] (mapcat (fn [v] [v :- 'CljM.V]) vs))
                   '(Option CljM.V) body)]}))

(defn- install-fn-codec!
  "Define the function codec `c` (`fn-codec`) if it is not yet."
  [{:keys [enc forms]}]
  (install-poly!)
  (define-codec! enc forms))

;; ── Where the source comes from ─────────────────────────────────────────────────────────

(defn- read-source
  "The form defined at the var `v`'s :file/:line, read in its namespace (clojure.repl/source-fn
   does not find project sources on Jolt), or nil."
  [v]
  (let [{:keys [file line]} (meta v)]
    (when (and file line (not= "NO_SOURCE_PATH" file))
      (when-let [text (some-> (or (io/resource file) (let [f (io/file file)] (when (.exists f) f))) slurp)]
        (let [lines (str/split-lines text)
              rest-text (str/join "\n" (drop (dec line) lines))]
          (binding [*ns* (:ns (meta v)) *read-eval* false]
            (read-string rest-text)))))))

(defn model-source
  "The fn form to translate and the namespace to read it in: an inline fn literal; for a symbol
   naming a var, its defmodel source, else the defn form at the var's source line. A var
   defined at the REPL has no source: refused."
  [impl-form ns-sym]
  (if-not (symbol? impl-form)
    {:form impl-form :ns ns-sym :from :inline}
    (let [v (ns-resolve ns-sym impl-form)
          _ (when-not (var? v) (translate/refuse! :no-source impl-form))
          qname (str (ns-name (:ns (meta v))) "/" (:name (meta v)))]
      (or (get @@(requiring-resolve 'writ.lean.clj-model.callees/model-source-registry) qname)
          (let [form (try (read-source v) (catch Exception _ nil))
                _ (when-not (and (seq? form) (#{'defn 'defn- 'clojure.core/defn 'clojure.core/defn-} (first form))
                                 (= (:name (meta v)) (second form)))
                    (translate/refuse! :no-source impl-form))]
            {:form (translate/defn->fn form) :ns (ns-name (:ns (meta v))) :from :source :file (:file (meta v))})))))

;; ── define-modelled! ────────────────────────────────────────────────────────────────────

(defonce ^{:doc "name → {:params :ret :codecs :model-name :statement :status …}"}
  registry (atom {}))

(defn info [f] (or (get @registry (str f)) (throw (ex-info "clj-model: not a modelled function" {:fn f}))))

(defn- elab-closed [form]
  (elab/elaborate-in-context (a/env) {} form nil))

(defn define-modelled!
  "Translate `impl-form` (an inline fn literal, or a symbol naming a defmodel/defn var, read in
   `ns-sym`) into `f.clj`, and define `f` at the DSL types `params` → `ret-type` from it (see
   the namespace doc). The status starts :tested. Returns the kernel name of `f`. `opts`:
   :codecs, the parameters' codecs in place of each type's own `codec` (a keyword, a list
   carried as a PersistentList); :mode :throw, the source translated in throw mode
   (writ.lean.clj-model.throws), `f.clj` then `CljM.R.toOpt` of its result."
  [fn-name params ret-type impl-form ns-sym & [{given :codecs mode :mode assumed-hosts :assumed-hosts}]]
  (install-codecs!)
  (when (= :throw mode) ((requiring-resolve 'writ.lean.clj-model.throws/install!)))
  (let [pairs (ingest/parse-params params)
        _ (when (some #(not= :default (nth % 2)) pairs)
            (throw (ex-info "clj-model: the boundary takes explicit parameters only" {:params params})))
        codecs (or (some-> given vec) (mapv (comp codec second) pairs))
        _ (run! install-fn-codec! (filter :fn-arity codecs))
        rc (codec ret-type)
        source (model-source impl-form ns-sym)
        model-name (str fn-name ".clj")
        fn-params (into {} (keep-indexed (fn [i c] (when-let [k (:fn-arity c)] [i k]))) codecs)
        model-form (translate/model-defn model-name (:form source) (:ns source) fn-name
                                         (cond-> {:arity (count pairs)}
                                           mode (assoc :mode mode)
                                           (seq fn-params) (assoc :fn-params fn-params)
                                           (seq assumed-hosts) (assoc :assumed-hosts assumed-hosts)))
        arity (select-keys (meta model-form) [:clj-model/fixed :clj-model/rest?])
        _ (when-not (translate/accepts? arity (count pairs))
            (throw (ex-info "clj-model: the fn literal's arity differs from the declared parameters"
                            {:params params :impl impl-form})))
        _ (m/eval-forms! [model-form])
        args (mapv first pairs)
        model-app (list* (symbol model-name)
                         (translate/pack-args arity (map (fn [p c] (list (symbol (:enc c)) p)) args codecs)))
        result (list 'Option.bind model-app (symbol (:dec rc)))
        body (list 'Option.getD result (:default rc))
        statement (list '= 'Bool (list 'Option.isSome result) true)
        cname (str fn-name)]
    (m/eval-forms! [(list 'writ.lean.core/defn (symbol cname) params ret-type body)])
    (swap! state/lean-env env/update-extension :reducibility-status {} assoc cname "irreducible")
    (swap! registry assoc cname {:params params :ret ret-type :pairs pairs :codecs codecs
                                 :ret-codec rc :model-name model-name :ns ns-sym :arity arity
                                 :statement statement :status (atom :tested) :mode mode
                                 :source (:form source) :source-info (dissoc source :form)})
    cname))

(defn status [f] @(:status (info f)))

(defn statement
  "The conformance statement of `f` as [params prop]."
  [f]
  (let [{:keys [params statement]} (info f)] [params statement]))

(defn conformance-script
  "The tactics that prove `f.conforms` without user tactics: the `clj_model` simp set is
   prepared for `f`, then proof/default-script (proof/throw-script for a model in throw mode),
   or recursion/recursive-script when the model enters a recursive group (which proves the
   groups first)."
  [f]
  (let [{:keys [params statement pairs codecs ret-codec model-name mode]} (info f)
        cname (str f)]
    (proof/prepare! model-name codecs ret-codec)
    (if (proof/recursive-model? cname)
      ((requiring-resolve 'writ.lean.clj-model.recursion/recursive-script)
       params statement
       (proof/compute-script (mapv (fn [[p t]] [p t]) pairs) (proof/model-unfold cname) true)
       (proof/model-unfold cname) cname)
      ((if (= :throw mode) proof/throw-script proof/default-script) cname (mapv (fn [[p t]] [p t]) pairs)))))

(defn check-closed-conforms!
  "Admit `f.conforms` for an `f` of no parameters with the proof `Eq.refl true`, which the
  kernel checks by reducing the statement's left side (`decide` by kernel reduction, as
  Lean's `by decide`/`rfl` on a closed Bool equation leaves it to the kernel).  Nothing but
  the kernel decides it: the `rfl` tactic would reduce the term too, and the extracted
  proof would be checked twice more (extract/verify, then the env), three reductions of a
  model checker's certificate law where one is the check.  No `f.spec`: a law's theorem is
  `f.conforms`.  Throws when the kernel rejects it; `f` is then left :tested."
  [f]
  (let [{:keys [pairs statement] :as i} (info f)]
    (when (seq pairs)
      (throw (ex-info "clj-model: a closed conformance has no parameters" {:fn f})))
    (let [goal (:type-ansatz (a/elab-signature (a/env) [] statement))
          [head args] (e/get-app-fn-args goal)
          proof (e/app (e/app (e/const' (name/from-string "Eq.refl") (e/const-levels head)) (nth args 0)) (nth args 2))]
      (swap! state/lean-env env/check-constant (env/mk-thm (name/from-string (str f ".conforms")) [] goal proof))
      (reset! (:status i) :proved)
      :proved)))

(defn- refl-proof
  "`Eq.refl` of the right side of closed Eq statement `goal`: the kernel checks it by
   reducing the left side to the right."
  [goal]
  (let [[head args] (e/get-app-fn-args goal)]
    (e/app (e/app (e/const' (name/from-string "Eq.refl") (e/const-levels head)) (nth args 0)) (nth args 2))))

(defn- bool-cases-proof
  "A proof of `T`, `∀ b : Bool, …` down to a closed Eq: `Bool.casesOn` on each binder, and
   `Eq.refl` at each of the closed statements it leaves."
  [T]
  (if (e/forall? T)
    (let [nm (e/forall-name T)
          body (e/forall-body T)
          bool (e/const' (name/from-string "Bool") [])
          at (fn [c] (bool-cases-proof (e/instantiate1 body (e/const' (name/from-string c) []))))]
      (e/lam nm bool
             (e/app* (e/const' (name/from-string "Bool.casesOn") [lvl/zero])
                     (e/lam nm bool body :default) (e/bvar 0) (at "Bool.false") (at "Bool.true"))
             :default))
    (refl-proof T)))

(def max-finite-params
  "The most Bool parameters `check-finite-conforms!` takes: 2^n closed statements to reduce."
  12)

(defn check-finite-conforms!
  "Admit `f.conforms` for an `f` whose parameters are all Bool, at most `max-finite-params` of
   them, with the proof a `Bool.casesOn` on each and `Eq.refl true` at every leaf: the kernel
   checks it by reducing each of the 2^n closed statements, as `check-closed-conforms!` does
   the one of a closed law (Lean's `decide` over Bool, by kernel reduction).  A law over
   finite values (tuples and records of Bool and choices of literals,
   writ.lean.clj-model.laws/cases) is so; reducing it whole is cheaper than the script's
   simp and splits.  Throws when the kernel rejects it, which leaves the script to try."
  [f]
  (let [{:keys [pairs statement] :as i} (info f)]
    (when-not (and (seq pairs) (<= (count pairs) max-finite-params) (every? #(= 'Bool (second %)) pairs))
      (throw (ex-info "clj-model: a finite conformance has Bool parameters only, a few of them" {:fn f})))
    (let [goal (:type-ansatz (a/elab-signature (a/env) pairs statement))]
      (swap! state/lean-env env/check-constant
             (env/mk-thm (name/from-string (str f ".conforms")) [] goal (bool-cases-proof goal)))
      (reset! (:status i) :proved)
      :proved)))

(defn prove-conforms!
  "Prove `f.conforms` with `tactics` (default `conformance-script`), derive `f.spec`, and mark
   `f` :proved."
  [f tactics]
  (let [{:keys [params statement pairs ret ret-codec] :as i} (info f)
        cname (str f)
        args (mapv first pairs)
        result (nth (nth statement 2) 1)
        tactics (if (seq tactics) tactics (conformance-script f))]
    (a/prove-theorem (symbol (str cname ".conforms")) params statement tactics)
    ;; f.spec by the generic lemma; the kernel unfolds the (irreducible) f to check it
    (let [spec-type (:type-ansatz (a/elab-signature (a/env) pairs
                                                    (list '= (list 'Option ret) result
                                                          (list 'Option.some (list* (symbol cname) args)))))
          spec-proof (elab-closed (list 'fn (vec (mapcat (fn [[p t]] [p :- t]) pairs))
                                        (list 'CljM.some_getD ret result (:default ret-codec)
                                              (list* (symbol (str cname ".conforms")) args))))]
      (swap! state/lean-env env/check-constant
             (env/mk-thm (name/from-string (str cname ".spec")) [] spec-type spec-proof)))
    (reset! (:status i) :proved)
    :proved))

