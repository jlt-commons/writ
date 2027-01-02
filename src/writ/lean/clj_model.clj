(ns writ.lean.clj-model
  "A kernel model of plain Clojure: the universe `CljM.V`, truthiness, numbers, equality and
   the scalar/lookup ops here (G1); sequences, maps, sets, higher-order functions and strings in
   writ.lean.clj-model.colls (G2); the fuel-indexed fixpoints recursion runs on here (G3). Each op
   is `V… → Option V`, where `none` means NO CLAIM (clojure.core throws, the op is not
   modelled, or the answer depends on something the model does not track).
   Adequacy is one-directional: the model returning `some v` means clojure.core returns a value
   whose EDN is `v`.

   writ.lean.clj-model.translate turns the source of a plain Clojure function into this model,
   so the function becomes a kernel-checked definition `f.clj : CljM.V → … → Option CljM.V`
   and laws about it can be stated and proved (writ.lean.clj-model.proof, .recursion, .boundary).

   The model is written as `a/defn ^:lean` forms generated below and installed lazily by
   `install-model!`; every one goes through the kernel like any other declaration.
   Binary ops match the first argument, then a per-constructor helper (19 + 19 arms).
   Recursive equality takes Nat fuel (sized from the operands); running out is `none`.
   The ops are specified on encodings of Clojure values; on an ill-formed `V` (a bare chain
   cell used as a value) they answer `none` where that is cheap and are otherwise unspecified.
   Map order: a map of 9+ entries is a hash map in Clojure, so `dissoc` on one is `none`
   (its result's iteration order is the hash order, which the model does not know).
   `vumap` is a map whose iteration order the model does not claim (built from a seq of unknown
   order, as `(into {} #{…})` or `zipmap` of a set is): its keys are distinct, its chain is in
   some order, and only what holds in every order answers. `get`, `assoc`, `dissoc`, `count`,
   `=`, `every?` and a set of its keys do; `keys`, `vals` and `seq` are a tainted seq, so `first`
   or `vec` of them is `none`. It may be a hash map with few entries, so dropping all of it
   (`()` from an array map, an empty lazy seq from a hash map) answers only from 9 entries.
   `vrep x` is `(repeat x)`, the infinite lazy seq: `take` reads a prefix of it and `zipmap`
   pairs each key with x; it has no EDN and nothing compares it (`=` is `none`).

   The runtime is Jolt. Where Jolt differs from the JVM the model's claims were checked against
   Jolt (`jolt -e`): boxed `+ - * inc dec` and unary `-` promote a result past long range to a
   BigInt (also through fn arguments, `reduce` and loop locals, whatever initialises them), so
   the model computes them exactly on `Int`; only arithmetic on a primitive local (a `^long`,
   `^int` or `^double` hint, or a `(long x)` coercion) throws or converts, and the translator
   refuses primitive hints, while `long` and `unchecked-*` are not modelled (`quot`, `rem`
   and `mod` are, on integers: exact, a zero divisor or a double no claim); a BigInt operand computes exactly, and a result back in long range is a Long
   again; Jolt reads `1N` as a Long, so the model's
   integers (one `Int`, a BigInt outside long range) are exactly Jolt's; strings count code
   points on Jolt but compare by UTF-16 units, and the model answers only for strings in the
   Basic Multilingual Plane, where the two agree; Jolt's `case` dispatches by `=` and its hash
   collections treat 0.0 and -0.0 as one key, where the model's hashed-key test makes no claim.
   Where Jolt answers and the JVM throws (boxed arithmetic past long range promotes,
   `distinct` takes a set or a map) the model answers as Jolt does; on the JVM the same
   arithmetic throws, so the model's claims about it are Jolt's, not the JVM's.

   Left out from Ansatz: the compiled runtime (`model-fn`, the tagged representation,
   `edn->cljv`/`cljv->edn`, `pack-args`, `opt-value`, `strict=`): writ has no code generation.
   In their place, `encode` builds the kernel term of a Clojure value and `evaluate` has the
   kernel reduce a model application and reads the value back (a double through Init's Float
   model, from its IEEE bits), so the model is checked against Jolt by kernel evaluation
   (`agree?`). `encode-typed`/`evaluate-typed` do the same for a DSL function's typed values.

   Ported from Ansatz's src/ansatz/clj_model.clj (Apache 2.0). See NOTICE."
  (:require [clojure.string :as str]
            [writ.kernel.tc :as ktc]
            [writ.lean.core :as a]
            [writ.lean.config :as config]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.surface.elaborate :as elab]))

;; ── The universe ────────────────────────────────────────────────────────────────────────
;; Constructor order is APPEND-ONLY: the runtime representation and every exhaustive match
;; depend on it. Chains (cons cells, map entries) end in `vnil`.

(def ctors
  "[ctor [[field type] …]] in constructor-index order."
  '[[vnil []]
    [vbool [[b Bool]]]
    [vlong [[i Int]]]                    ;; any integer; outside long range = a BigInt
    [vdouble [[f Float]]]
    [vchar [[c Char]]]
    [vstr [[s String]]]
    [vkw [[s String]]]                   ;; "ns/name" or "name"
    [vsym [[s String]]]
    [vcons [[h CljM.V] [t CljM.V]]]      ;; sequence/set chain cell
    [ventry [[k CljM.V] [v CljM.V] [r CljM.V]]] ;; map chain cell
    [vlist [[items CljM.V]]]             ;; list? (PersistentList, ())
    [vlseq [[ordered Bool] [items CljM.V]]] ;; other seqs; ordered=false: hash order unknown
    [vvec [[items CljM.V]]]
    [vmap [[entries CljM.V]]]            ;; insertion order, no duplicate keys
    [vset [[items CljM.V]]]
    [vment [[k CljM.V] [v CljM.V]]]       ;; a map entry (map-entry? true): [k v] as a vector
    [vrec [[tag String] [entries CljM.V]]] ;; a defrecord value: its class, its entries (fields first)
    [vumap [[entries CljM.V]]]           ;; a map of unknown iteration order: distinct keys, the chain's order not claimed
    [vrep [[x CljM.V]]]])                ;; (repeat x): the infinite lazy seq of x

(def ctor-index (into {} (map-indexed (fn [i [c _]] [c i]) ctors)))

(def OV '(Option CljM.V))
(def OB '(Option Bool))
(def OOV '(Option (Option CljM.V)))

(defn none-of [t] (list (symbol "@Option.none") t))
(def noneV (none-of 'CljM.V))
(def noneB (none-of 'Bool))
(def noneOV (none-of OV))
(def someT '(Option.some true))
(def someF '(Option.some false))

(defn c [ctor & args]
  (let [s (symbol (str "CljM.V." ctor))] (if (seq args) (list* s args) s)))

(defn- vm* [disc ret dflt overrides]
  (list* 'match-as disc 'CljM.V ret
         (map (fn [[ct fs]]
                (if-let [[bs body] (get overrides ct)]
                  (if (empty? fs) (list ct body) (list ct (vec bs) body))
                  (if (empty? fs) (list ct dflt) (list ct (vec (repeatedly (count fs) #(gensym "_"))) dflt))))
              ctors)))

(defn- vrec-default
  "A record's arm in an op of result type `ret` that does not name `vrec`: no claim (`none`,
   or `nc` in throw mode) for an op answering an Option or a CljM.R, else `dflt`. A record is a
   map to the ops that read it but not to `=`, `empty`, `dissoc` of a field or the type
   predicates, so an op says what it does on one only where it names `vrec`."
  [ret dflt]
  (cond (and (seq? ret) (= 'Option (first ret))) (none-of (second ret))
        (= 'CljM.R ret) 'CljM.R.nc
        :else dflt))

(defn vm
  "`(match-as disc CljM.V ret …)`: `dflt` for every constructor except `overrides`
   (ctor → [[field-binders] body]). A record (`vrec`) without an override is no claim in an op
   answering an Option or a CljM.R (`vrec-default`).

   A map entry (`vment k v`) is the vector [k v] to every op that does not name it: without a
   `vment` override it takes the `vvec` arm with the items chain bound to (k v), or `dflt` when
   there is no `vvec` arm. On every host a map entry is a 2-vector except for the few operations
   that tell them apart (key, val, map-entry?, empty), which name `vment`."
  [disc ret dflt overrides]
  (let [overrides (if-let [[[it] body] (and (not (contains? overrides 'vment)) (get overrides 'vvec))]
                    (let [k (gensym "ek_") w (gensym "ev_")]
                      (assoc overrides 'vment
                             [[k w] (list 'let [it (c 'vcons k (c 'vcons w (c 'vnil)))] body)]))
                    overrides)
        overrides (if (contains? overrides 'vrec)
                    overrides
                    (assoc overrides 'vrec [['_rt '_re] (vrec-default ret dflt)]))]
    (vm* disc ret dflt overrides)))

(defn defm [nm params ret body]
  (list 'writ.lean.core/defn nm (vec (mapcat (fn [[p t]] [p :- t]) params)) ret body))

(defn bindV [x [v] body] (list 'Option.bind x (list 'fn [v :- 'CljM.V] body)))
(defn bindB [x [v] body] (list 'Option.bind x (list 'fn [v :- 'Bool] body)))
(defn someV [x] (list 'Option.some x))
(defn boolV [b] (someV (c 'vbool b)))

(def ^:private long-min -9223372036854775808)
(def ^:private long-max 9223372036854775807)

;; ── Form generators ─────────────────────────────────────────────────────────────────────

(defn- arith-forms
  "`op` on integers (exact: Jolt's boxed arithmetic promotes a long result past long range to a
   BigInt, and a BigInt operand computes exactly) and on doubles; mixed long/double is none
   until rows settle it."
  [op sym]
  (let [L (symbol (str "CljM." op "L")) D (symbol (str "CljM." op "D"))]
    [(defm L '[[i Int] [b CljM.V]] OV
       (vm 'b OV noneV {'vlong [['j] (someV (c 'vlong (list sym 'i 'j)))]}))
     (defm D '[[f Float] [b CljM.V]] OV
       (vm 'b OV noneV {'vdouble [['g] (someV (c 'vdouble (list sym 'f 'g)))]}))
     (defm (symbol (str "CljM." op)) '[[a CljM.V] [b CljM.V]] OV
       (vm 'a OV noneV {'vlong [['i] (list L 'i 'b)] 'vdouble [['f] (list D 'f 'b)]}))]))

(defn- cmp-forms
  "A comparison on longs (exact, BigInt included) and on doubles (IEEE)."
  [op sym]
  (let [L (symbol (str "CljM." op "L")) D (symbol (str "CljM." op "D"))]
    [(defm L '[[i Int] [b CljM.V]] OV (vm 'b OV noneV {'vlong [['j] (boolV (list sym 'i 'j))]}))
     (defm D '[[f Float] [b CljM.V]] OV (vm 'b OV noneV {'vdouble [['g] (boolV (list sym 'f 'g))]}))
     (defm (symbol (str "CljM." op)) '[[a CljM.V] [b CljM.V]] OV
       (vm 'a OV noneV {'vlong [['i] (list L 'i 'b)] 'vdouble [['f] (list D 'f 'b)]}))]))

(defn- unary-num [nm long-body double-body]
  (defm nm '[[a CljM.V]] OV (vm 'a OV noneV {'vlong [['i] long-body] 'vdouble [['f] double-body]})))

(defn pred
  "A type predicate: true on the constructors `overrides` names, false on the others, a
   record among them (Jolt: `(keyword? (->R 1))` and the rest are false of one; `map?`,
   `coll?` and `record?` name `vrec`)."
  [nm overrides]
  (defm nm '[[a CljM.V]] OV (vm 'a OV (boolV false) (update-vals (merge '{vrec [[_t _e] false]} overrides)
                                                                (fn [[bs b]] [bs (boolV b)])))))

(defn- scalar-eq
  "`=` of a scalar and any value: false unless b is a scalar of its kind. A record is no
   scalar, so it is false of one too (Jolt: `(= :a (->R 1))` is false, and so is a hashed
   lookup of :a among a map's record keys): an open record's other entries keep any record
   keys (writ.lean.clj-model.open), where `none` would have dropped them."
  [nm ty ct]
  (defm nm [['x ty] '[b CljM.V]] OB (vm 'b OB someF {ct [['y] '(Option.some (== x y))] 'vrec [['_t '_e] someF]})))

(defn- eqF-chain-arms
  "An equality's chain modes, built with `rec` (a recursive call of mode, a, b): [sub mem], sub
   (mode 1) each cell of chain `a` is in chain `b`, mem (mode 2) the probe cell `a` is in chain
   `b`, its key found by mode 3 and its value compared by mode 0."
  [rec]
  [(vm 'a OB noneB
       {'vnil [[] someT]
        'vcons [['h 't] (bindB (rec 2 (c 'vcons 'h (c 'vnil)) 'b) ['q]
                               (list 'if 'q (rec 1 't 'b) someF))]
        'ventry [['k 'w 'r] (bindB (rec 2 (c 'ventry 'k 'w (c 'vnil)) 'b) ['q]
                                   (list 'if 'q (rec 1 'r 'b) someF))]})
   (vm 'b OB noneB
       {'vnil [[] someF]
        'vcons [['h 't] (bindB (rec 3 '(CljM.hd a) 'h) ['q]
                               (list 'if 'q someT (rec 2 'a 't)))]
        'ventry [['k 'w 'r] (bindB (rec 3 '(CljM.hd a) 'k) ['q]
                                   (list 'if 'q (rec 0 '(CljM.ev a) 'w) (rec 2 'a 'r)))]})])

(defn- hashed-map
  "eqF's arm for a map `a` (entries e) in mode 3: as equiv when b is a map and neither holds a
   double, a record or a seq of unknown order at any depth (`CljM.hsafe`), whose hashes agree
   with equiv in Jolt (a map in a set, a map key); no claim when either does."
  [rec]
  (list 'if '(CljM.isMap b)
        (list 'if '(Bool.and (CljM.hsafe a) (CljM.hsafe b))
              (list 'if '(== (CljM.clen e) (CljM.clen (CljM.items b))) (rec 1 'e '(CljM.items b)) someF)
              noneB)
        someF))

(defn- eqF-form
  "Clojure `=` with fuel, `CljM.eqF`, or with `same?` writ.spec/same (writ.prove.term/same),
   `CljM.sameF`. Modes: 0 equiv; 3 hashed-key equivalence (as 0, but doubles and sets are
   none: hashing ±0.0 and NaN differs from equiv; two maps compare as 0 only when neither
   holds a double, a record or a seq of unknown order, `CljM.hsafe`); 1 every element/entry of chain `a` is
   in chain `b`; 2 the probe cell `a` is in chain `b` (keys by mode 3, map values by mode 0).
   Same differs from = in modes 0 to 2: a NaN is the same as a NaN (`CljM.sameDouble`), and a
   map (a record too: same asks map?, not the class) compares its entries with any map's or
   record's of as many entries; a set compares as `=` does. Two definitions, not one with more
   modes: `CljM.eqF`'s proofs are as they were."
  [nm same?]
  (let [rec (fn [m x y] (list nm 'n m x y))
        seq-arm (fn [items] (list 'if '(== (CljM.seqKind b) 1) (rec 'mode items '(CljM.items b))
                                  (list 'if '(== (CljM.seqKind b) 0) someF noneB)))
        ;; same of a map: any map, a record included, of as many entries, each in the other
        same-map (fn [e] (let [cmp (fn [e2] (list 'if (list '== '(CljM.clen e) (list 'CljM.clen e2))
                                                  (rec 1 e e2) someF))]
                           (list 'if '(== mode 3) noneB
                                 (vm 'b OB someF {'vmap [['e2] (cmp 'e2)] 'vumap [['e2] (cmp 'e2)]
                                                  'vrec [['_t2 'e2] (cmp 'e2)]}))))
        coll-arm (fn [is?] (list 'if '(== mode 3) (list 'if (list is? 'b) noneB someF)
                                 (list 'if (list is? 'b)
                                       (list 'if '(== (CljM.clen e) (CljM.clen (CljM.items b)))
                                             (rec 1 'e '(CljM.items b)) someF)
                                       someF)))
        map-arm (if same? (same-map 'e) (list 'if '(== mode 3) (hashed-map rec) (coll-arm 'CljM.isMap)))
        equiv (vm 'a OB noneB
                  {'vnil [[] '(Option.some (CljM.isNil b))]
                   'vbool [['x] '(CljM.eqBool x b)]
                   'vlong [['i] '(CljM.eqLong i b)]
                   ;; hashed: ±0.0 and NaN hash apart from equiv; a double never matches a non-double
                   'vdouble [['f] (list 'if '(== mode 3) (vm 'b OB someF {'vdouble [['g] noneB]})
                                        (if same? '(CljM.sameDouble f b) '(CljM.eqDouble f b)))]
                   'vchar [['x] '(CljM.eqChar x b)]
                   'vstr [['s] '(CljM.eqStr s b)]
                   'vkw [['s] '(CljM.eqKw s b)]
                   'vsym [['s] '(CljM.eqSym s b)]
                   'vcons [['h 't] (list 'if '(CljM.isCons b)
                                         (bindB (rec 'mode 'h '(CljM.hd b)) ['q]
                                                (list 'if 'q (rec 'mode 't '(CljM.tl b)) someF))
                                         someF)]
                   'vlist [['it] (seq-arm 'it)], 'vvec [['it] (seq-arm 'it)]
                   'vlseq [['o 'it] (list 'if 'o (seq-arm 'it)
                                          (list 'if '(== (CljM.seqKind b) 0) someF noneB))]
                   'vmap [['e] map-arm], 'vumap [['e] map-arm]
                   'vset [['e] (coll-arm 'CljM.isSet)]
                   ;; a record equals a record of its class with the same entries, nothing else;
                   ;; hashed (mode 3): no claim
                   'vrec [['t 'e] (if same?
                                    (same-map 'e)
                                    (list 'if '(== mode 3) noneB
                                          (vm 'b OB someF {'vrec [['t2 'e2]
                                                                  (list 'if '(== t t2)
                                                                        (list 'if '(== (CljM.clen e) (CljM.clen e2)) (rec 1 'e 'e2) someF)
                                                                        someF)]})))]})
        [sub mem] (eqF-chain-arms rec)]
    (defm nm '[[fuel Nat] [mode Nat] [a CljM.V] [b CljM.V]] OB
      (list 'match-as 'fuel 'Nat OB
            (list 'zero noneB)
            (list 'succ '[n] (list 'if '(== mode 1) sub (list 'if '(== mode 2) mem equiv)))))))

(declare recursion-forms record-forms open-record-forms)

(defn- value-forms
  "CljM.V, its structural helpers and literals."
  []
  [(list* 'writ.lean.core/inductive 'CljM.V []
          (map (fn [[ct fs]] (list* ct (map vec fs))) ctors))
   (defm 'CljM.truthy '[[v CljM.V]] 'Bool (vm 'v 'Bool true '{vnil [[] false] vbool [[b] b]}))
   (defm 'CljM.inLong '[[i Int]] 'Bool (list 'Bool.and (list '<= long-min 'i) (list '<= 'i long-max)))
   (defm 'CljM.inInt '[[i Int]] 'Bool '(Bool.and (<= -2147483648 i) (<= i 2147483647)))
   (defm 'CljM.lres '[[r Int]] OV (list 'if '(CljM.inLong r) (someV (c 'vlong 'r)) noneV))
   ;; structural helpers
   (defm 'CljM.isNil '[[v CljM.V]] 'Bool (vm 'v 'Bool false '{vnil [[] true]}))
   (defm 'CljM.isCons '[[v CljM.V]] 'Bool (vm 'v 'Bool false '{vcons [[h t] true]}))
   (defm 'CljM.isMap '[[v CljM.V]] 'Bool (vm 'v 'Bool false '{vmap [[e] true] vumap [[e] true]}))
   (defm 'CljM.isSet '[[v CljM.V]] 'Bool (vm 'v 'Bool false '{vset [[e] true]}))
   (defm 'CljM.hd '[[v CljM.V]] 'CljM.V (vm 'v 'CljM.V (c 'vnil) '{vcons [[h t] h] ventry [[k w r] k]}))
   (defm 'CljM.tl '[[v CljM.V]] 'CljM.V (vm 'v 'CljM.V (c 'vnil) '{vcons [[h t] t] ventry [[k w r] r]}))
   (defm 'CljM.ev '[[v CljM.V]] 'CljM.V (vm 'v 'CljM.V (c 'vnil) '{ventry [[k w r] w]}))
   (defm 'CljM.items '[[v CljM.V]] 'CljM.V
     (vm 'v 'CljM.V (c 'vnil) '{vlist [[it] it] vlseq [[o it] it] vvec [[it] it] vmap [[it] it] vset [[it] it]
                                vumap [[it] it]}))
   ;; 0 not sequential, 1 sequential of known order, 2 sequential of unknown order or length
   ;; (`=` against it is no claim: an infinite seq never finishes comparing)
   (defm 'CljM.seqKind '[[v CljM.V]] 'Nat
     (vm 'v 'Nat 0 '{vlist [[it] 1] vvec [[it] 1] vlseq [[o it] (if o 1 2)] vrep [[x] 2]}))
   (defm 'CljM.clen '[[v CljM.V]] 'Nat
     (vm 'v 'Nat 0 '{vcons [[h t] (+ 1 (CljM.clen t))] ventry [[k w r] (+ 1 (CljM.clen r))]}))
   (defm 'CljM.size '[[v CljM.V]] 'Nat
     (vm 'v 'Nat 1 '{vcons [[h t] (+ 1 (+ (CljM.size h) (CljM.size t)))]
                     ventry [[k w r] (+ 1 (+ (CljM.size k) (+ (CljM.size w) (CljM.size r))))]
                     vlist [[it] (+ 1 (CljM.size it))] vlseq [[o it] (+ 1 (CljM.size it))]
                     vvec [[it] (+ 1 (CljM.size it))] vmap [[it] (+ 1 (CljM.size it))]
                     vset [[it] (+ 1 (CljM.size it))]
                     vment [[k w] (+ 4 (+ (CljM.size k) (CljM.size w)))]
                     vrec [[t it] (+ 1 (CljM.size it))]
                     vumap [[it] (+ 1 (CljM.size it))] vrep [[x] (+ 1 (CljM.size x))]}))
   ;; a string in the Basic Multilingual Plane: code points = Java's UTF-16 units
   (defm 'CljM.bmpL '[[cs (List Char)]] 'Bool
     '(match-as cs (List Char) Bool (nil true) (cons [h t] (Bool.and (< (Char.toNat h) 65536) (CljM.bmpL t)))))
   (defm 'CljM.cnth '[[c CljM.V] [n Nat]] 'CljM.V
     '(match-as n Nat CljM.V (zero (CljM.hd c)) (succ [j] (CljM.cnth (CljM.tl c) j))))])

(def ^:private ident-fuel
  "The fuel `CljM.ident` starts with: past the depth of any term a law builds.  A Nat
   literal, which the kernel takes apart a step at a time with no traversal of the terms."
  1000000)

(defn- ident-forms
  "`CljM.ident a b`: are a and b the same term, constructor for constructor, with no double
   and no seq of unknown order in it (a `vumap` may be: `=` on maps ignores order)?  Then Clojure's `=` holds of them (the encoding is a
   function of the value: the same term is the same value, and every value but a NaN, which
   is a double, equals itself; an ordered seq compares in its order), so `CljM.eqS` may answer
   true without the semantic comparison.  False says nothing: `CljM.eqS` asks `CljM.eq`.
   Recursion on Nat fuel (`ident-fuel`, false when it runs out), a step per constructor of a,
   where `CljM.eq` sizes both sides for its fuel and looks each map key up in the other map."
  []
  (let [rec (fn [x y] (list 'CljM.identF 'n x y))
        and* (fn [& xs] (reduce (fn [acc x] (list 'Bool.and x acc)) (reverse xs)))
        scalar (fn [ct] [['x] (vm 'b 'Bool false {ct [['y] '(== x y)]})])
        one (fn [ct] [['it] (vm 'b 'Bool false {ct [['it2] (rec 'it 'it2)]})])
        body (vm 'a 'Bool false
                 {'vnil [[] '(CljM.isNil b)]
                  'vbool (scalar 'vbool) 'vlong (scalar 'vlong) 'vchar (scalar 'vchar)
                  'vstr (scalar 'vstr) 'vkw (scalar 'vkw) 'vsym (scalar 'vsym)
                  'vcons [['h 't] (vm 'b 'Bool false {'vcons [['h2 't2] (and* (rec 'h 'h2) (rec 't 't2))]})]
                  'ventry [['k 'w 'r] (vm 'b 'Bool false {'ventry [['k2 'w2 'r2] (and* (rec 'k 'k2) (rec 'w 'w2) (rec 'r 'r2))]})]
                  'vlist (one 'vlist) 'vvec (one 'vvec) 'vmap (one 'vmap) 'vset (one 'vset) 'vumap (one 'vumap)
                  'vlseq [['o 'it] (vm 'b 'Bool false {'vlseq [['o2 'it2] (and* 'o 'o2 (rec 'it 'it2))]})]
                  'vment [['k 'w] (vm 'b 'Bool false {'vment [['k2 'w2] (and* (rec 'k 'k2) (rec 'w 'w2))]})]
                  'vrec [['t 'e] (vm 'b 'Bool false {'vrec [['t2 'e2] (and* '(== t t2) (rec 'e 'e2))]})]})]
    [(defm 'CljM.identF '[[fuel Nat] [a CljM.V] [b CljM.V]] 'Bool
       (list 'match-as 'fuel 'Nat 'Bool (list 'zero false) (list 'succ '[n] body)))
     (defm 'CljM.ident '[[a CljM.V] [b CljM.V]] 'Bool (list 'CljM.identF ident-fuel 'a 'b))]))

(defn- same-id-forms
  "`CljM.sameId a b`: are a and b the same term, constructor for constructor, a double the
   same double as writ.spec/same takes it (equal, or both NaN), with no seq of unknown order
   and no infinite seq in it?  Then writ.spec/same holds of them: the encoding is a function
   of the value, and same is reflexive on a finite value (a map's key or a set's element is
   sought by same where no lookup finds it, a NaN), so two values with one encoding are the
   same; a seq of unknown order may be two orders of one encoding.  `CljM.sameS` answers true
   at once where it holds, else as `CljM.sameV`.  False says nothing.  `CljM.plain a`: a holds
   no seq of unknown order and no infinite seq, so `CljM.sameId a a` (writ.lean.clj-model.open,
   CljM.sameId_self).  Structural recursion on a: no fuel, so a lemma about it is an induction
   on the value."
  []
  (let [and* (fn [& xs] (reduce (fn [acc x] (list 'Bool.and x acc)) (reverse xs)))
        rec (fn [x y] (list 'CljM.sameId x y))
        scalar (fn [ct] [['x] (vm 'b 'Bool false {ct [['y] '(== x y)]})])
        one (fn [ct] [['it] (vm 'b 'Bool false {ct [['it2] (rec 'it 'it2)]})])]
    [(defm 'CljM.plain '[[a CljM.V]] 'Bool
       (vm 'a 'Bool true '{vcons [[h t] (Bool.and (CljM.plain h) (CljM.plain t))]
                           ventry [[k w r] (Bool.and (CljM.plain k) (Bool.and (CljM.plain w) (CljM.plain r)))]
                           vlist [[it] (CljM.plain it)] vvec [[it] (CljM.plain it)] vmap [[it] (CljM.plain it)]
                           vset [[it] (CljM.plain it)] vumap [[it] (CljM.plain it)]
                           vlseq [[o it] (Bool.and o (CljM.plain it))]
                           vment [[k w] (Bool.and (CljM.plain k) (CljM.plain w))]
                           vrec [[t e] (CljM.plain e)]
                           vrep [[x] false]}))
     (defm 'CljM.sameId '[[a CljM.V] [b CljM.V]] 'Bool
       (vm 'a 'Bool false
           {'vnil [[] '(CljM.isNil b)]
            'vbool (scalar 'vbool) 'vlong (scalar 'vlong) 'vchar (scalar 'vchar)
            'vstr (scalar 'vstr) 'vkw (scalar 'vkw) 'vsym (scalar 'vsym)
            'vdouble [['f] (vm 'b 'Bool false {'vdouble [['g] '(Bool.or (Float.beq f g)
                                                                        (Bool.and (Bool.not (Float.beq f f))
                                                                                  (Bool.not (Float.beq g g))))]})]
            'vcons [['h 't] (vm 'b 'Bool false {'vcons [['h2 't2] (and* (rec 'h 'h2) (rec 't 't2))]})]
            'ventry [['k 'w 'r] (vm 'b 'Bool false {'ventry [['k2 'w2 'r2] (and* (rec 'k 'k2) (rec 'w 'w2) (rec 'r 'r2))]})]
            'vlist (one 'vlist) 'vvec (one 'vvec) 'vmap (one 'vmap) 'vset (one 'vset) 'vumap (one 'vumap)
            'vlseq [['o 'it] (vm 'b 'Bool false {'vlseq [['o2 'it2] (and* 'o 'o2 (rec 'it 'it2))]})]
            'vment [['k 'w] (vm 'b 'Bool false {'vment [['k2 'w2] (and* (rec 'k 'k2) (rec 'w 'w2))]})]
            'vrec [['t 'e] (vm 'b 'Bool false {'vrec [['t2 'e2] (and* '(== t t2) (rec 'e 'e2))]})]}))
     (defm 'CljM.sameS '[[a CljM.V] [b CljM.V]] OV
       (list 'if '(CljM.sameId a b) (boolV true) '(CljM.sameV a b)))]))

(defn- equality-forms
  "Equality, truthiness and identity."
  []
  [(scalar-eq 'CljM.eqBool 'Bool 'vbool)
   (scalar-eq 'CljM.eqLong 'Int 'vlong)
   (scalar-eq 'CljM.eqChar 'Char 'vchar)
   (scalar-eq 'CljM.eqStr 'String 'vstr)
   (scalar-eq 'CljM.eqKw 'String 'vkw)
   (scalar-eq 'CljM.eqSym 'String 'vsym)
   ;; NaN compares unequal in Float.beq but a boxed NaN equals itself under identity: no claim
   (defm 'CljM.eqDouble '[[f Float] [b CljM.V]] OB
     (vm 'b OB someF {'vdouble [['g] (list 'if '(Bool.and (Float.beq f f) (Float.beq g g))
                                           '(Option.some (Float.beq f g)) noneB)]}))
   ;; writ.spec/same of doubles: equal, or both NaN (a NaN is the one double not equal to
   ;; itself); a formula, not an if, so a proof about an unknown double need not split on it
   (defm 'CljM.sameDouble '[[f Float] [b CljM.V]] OB
     (vm 'b OB someF {'vdouble [['g] '(Option.some (Bool.or (Float.beq f g)
                                                            (Bool.and (Bool.not (Float.beq f f))
                                                                      (Bool.not (Float.beq g g)))))]
                      'vrec [['_t '_e] someF]}))
   ;; a value whose hash Jolt computes as equiv compares it: no double (±0.0 and NaN hash apart
   ;; from equiv), no record (its hash is its class's), no seq of unknown order and no
   ;; infinite seq, at any depth
   (defm 'CljM.hsafe '[[a CljM.V]] 'Bool
     (vm 'a 'Bool true '{vdouble [[f] false]
                         vcons [[h t] (Bool.and (CljM.hsafe h) (CljM.hsafe t))]
                         ventry [[k w r] (Bool.and (CljM.hsafe k) (Bool.and (CljM.hsafe w) (CljM.hsafe r)))]
                         vlist [[it] (CljM.hsafe it)] vvec [[it] (CljM.hsafe it)] vmap [[it] (CljM.hsafe it)]
                         vset [[it] (CljM.hsafe it)] vumap [[it] (CljM.hsafe it)]
                         vlseq [[o it] (Bool.and o (CljM.hsafe it))]
                         vment [[k w] (Bool.and (CljM.hsafe k) (CljM.hsafe w))]
                         vrec [[t e] false]
                         vrep [[x] false]}))
   (eqF-form 'CljM.eqF false)
   (eqF-form 'CljM.sameF true)
   (defm 'CljM.fuel '[[a CljM.V] [b CljM.V]] 'Nat '(+ 4 (* 2 (+ (CljM.size a) (CljM.size b)))))
   (defm 'CljM.keq '[[a CljM.V] [b CljM.V]] OB '(CljM.eqF (CljM.fuel a b) 3 a b))
   (defm 'CljM.eq '[[a CljM.V] [b CljM.V]] OV (bindB '(CljM.eqF (CljM.fuel a b) 0 a b) ['q] (boolV 'q)))
   ;; writ.spec/same: = with a NaN the same as a NaN, at any depth (writ.prove.term/same)
   (defm 'CljM.sameV '[[a CljM.V] [b CljM.V]] OV (bindB '(CljM.sameF (CljM.fuel a b) 0 a b) ['q] (boolV 'q)))
   (defm 'CljM.neq '[[a CljM.V] [b CljM.V]] OV (bindB '(CljM.eqF (CljM.fuel a b) 0 a b) ['q] (boolV '(Bool.not q))))
   ;; writ.spec/same, the same term answered at once
   (nth (same-id-forms) 0)
   (nth (same-id-forms) 1)
   (nth (same-id-forms) 2)
   ;; `=` of two values, the same term answered at once (writ.spec.model-states/same?)
   (first (ident-forms))
   (second (ident-forms))
   (defm 'CljM.eqS '[[a CljM.V] [b CljM.V]] OV (list 'if '(CljM.ident a b) (boolV true) '(CljM.eq a b)))
   ;; `(= x x)`, x one local: the same object on both sides, which Jolt's = finds equal by
   ;; identity unless it is a number (jolt=2: `eq?` on a non-number), whatever it holds (a
   ;; NaN inside a collection, an infinite seq); a number is compared (a NaN is unequal to
   ;; itself: no claim)
   (defm 'CljM.eqSelf '[[a CljM.V]] OV
     (vm 'a OV (boolV true) {'vdouble [['f] '(CljM.eqS a a)] 'vrec [['t 'e] (boolV true)]}))
   ;; truthiness and identity
   (defm 'CljM.nilQ '[[a CljM.V]] OV (boolV '(CljM.isNil a)))
   (defm 'CljM.someQ '[[a CljM.V]] OV (boolV '(Bool.not (CljM.isNil a))))
   (defm 'CljM.not '[[a CljM.V]] OV (boolV '(Bool.not (CljM.truthy a))))
   (defm 'CljM.identity '[[a CljM.V]] OV (someV 'a))])

(defn- extra-num-forms
  "Absolute value (integers, exact with BigInt promotion; no claim on doubles, matching
   `quot`/`rem`/`mod` so `CljMR.abs_def` holds cleanly without IEEE float unfolding) and
   numeric equality (`==`)."
  []
  [(defm 'CljM.abs '[[a CljM.V]] OV
     (vm 'a OV noneV {'vlong [['i] (list 'if '(< i 0) (someV (c 'vlong '(- i))) (someV (c 'vlong 'i)))]}))
   (defm 'CljM.numEqL '[[i Int] [b CljM.V]] OV (vm 'b OV noneV {'vlong [['j] (boolV '(== i j))]}))
   (defm 'CljM.numEqD '[[f Float] [b CljM.V]] OV (vm 'b OV noneV {'vdouble [['g] (boolV '(Float.beq f g))]}))
   (defm 'CljM.numEq '[[a CljM.V] [b CljM.V]] OV
     (vm 'a OV noneV {'vlong [['i] '(CljM.numEqL i b)] 'vdouble [['f] '(CljM.numEqD f b)]}))])

(defn- number-forms
  "Arithmetic, comparison, the numeric and type predicates."
  []
  (concat
   (arith-forms "add" '+)
   (arith-forms "sub" '-)
   (arith-forms "mul" '*)
   (cmp-forms "lt" '<)
   (cmp-forms "le" '<=)
   (extra-num-forms)
   [(defm 'CljM.gt '[[a CljM.V] [b CljM.V]] OV '(CljM.lt b a))
    (defm 'CljM.ge '[[a CljM.V] [b CljM.V]] OV '(CljM.le b a))
    ;; (+ x) is (cast Number x), and (cast Number nil) is nil
    (defm 'CljM.num '[[a CljM.V]] OV (vm 'a OV noneV {'vnil [[] (someV 'a)] 'vlong [['i] (someV 'a)]
                                                      'vdouble [['f] (someV 'a)]}))
    (unary-num 'CljM.neg (someV (c 'vlong '(- i)))
               (someV (c 'vdouble '(- f))))
    (unary-num 'CljM.inc (someV (c 'vlong '(+ i 1)))
               (someV (c 'vdouble '(+ f 1.0))))
    (unary-num 'CljM.dec (someV (c 'vlong '(- i 1)))
               (someV (c 'vdouble '(- f 1.0))))
    ;; mod and rem on longs (exact, BigInt included); a zero divisor throws (no claim), and
    ;; so does a double (no claim either). mod takes the divisor's sign, rem the dividend's;
    ;; Int.emod is in [0, |j|)
    (defm 'CljM.modL '[[i Int] [b CljM.V]] OV
      (vm 'b OV noneV {'vlong [['j] (list 'if '(== j 0) noneV
                                          (list 'if '(< 0 j)
                                                (someV (c 'vlong '(Int.emod i j)))
                                                (someV (c 'vlong '(- (Int.emod (- i) (- j)))))))]}))
    (defm 'CljM.mod '[[a CljM.V] [b CljM.V]] OV (vm 'a OV noneV {'vlong [['i] '(CljM.modL i b)]}))
    (defm 'CljM.remL '[[i Int] [b CljM.V]] OV
      (vm 'b OV noneV {'vlong [['j] (list 'if '(== j 0) noneV
                                          (list 'if '(<= 0 i)
                                                (someV (c 'vlong '(Int.emod i j)))
                                                (someV (c 'vlong '(- (Int.emod (- i) j))))))]}))
    (defm 'CljM.rem '[[a CljM.V] [b CljM.V]] OV (vm 'a OV noneV {'vlong [['i] '(CljM.remL i b)]}))
    ;; quot on longs rounds toward zero (Int.tdiv), exact: Long/MIN_VALUE by -1 is a BigInt on
    ;; Jolt, as the model's Int is; a zero divisor throws and a double gives a double (no claim)
    (defm 'CljM.quotL '[[i Int] [b CljM.V]] OV
      (vm 'b OV noneV {'vlong [['j] (list 'if '(== j 0) noneV (someV (c 'vlong '(Int.tdiv i j))))]}))
    (defm 'CljM.quot '[[a CljM.V] [b CljM.V]] OV (vm 'a OV noneV {'vlong [['i] '(CljM.quotL i b)]}))
    (unary-num 'CljM.zeroQ (boolV '(== i 0)) (boolV '(Float.beq f 0.0)))
    (unary-num 'CljM.posQ (boolV '(< 0 i)) (boolV '(< 0.0 f)))
    (unary-num 'CljM.negQ (boolV '(< i 0)) (boolV '(< f 0.0)))
    ;; type predicates
    (pred 'CljM.stringQ '{vstr [[s] true]})
    (pred 'CljM.keywordQ '{vkw [[s] true]})
    (pred 'CljM.numberQ '{vlong [[i] true] vdouble [[f] true]})
    (pred 'CljM.intQ '{vlong [[i] (CljM.inLong i)]})
    ;; a long or a big integer, which the model's vlong is either way
    (pred 'CljM.integerQ '{vlong [[i] true]})
    (pred 'CljM.natIntQ {'vlong [['i] (list 'Bool.and '(<= 0 i) (list '<= 'i long-max))]})
    (pred 'CljM.posIntQ {'vlong [['i] (list 'Bool.and '(< 0 i) (list '<= 'i long-max))]})
    (pred 'CljM.negIntQ {'vlong [['i] (list 'Bool.and (list '<= long-min 'i) '(< i 0))]})
    (pred 'CljM.mapQ '{vmap [[e] true] vrec [[t e] true] vumap [[e] true]})
    (pred 'CljM.vectorQ '{vvec [[e] true]})]))

(defn- lookup-forms
  "Lookup in maps, sets and vectors."
  []
  ;; lookup in a map entry chain / set chain: none = undecided, some none = absent
  [(defm 'CljM.find '[[k CljM.V] [c CljM.V]] OOV
     (vm 'c OOV noneOV {'vnil [[] (someV noneV)]
                        'ventry [['k2 'w 'r] (bindB '(CljM.keq k k2) ['q]
                                                    (list 'if 'q '(Option.some (Option.some w)) '(CljM.find k r)))]}))
   (defm 'CljM.sfind '[[k CljM.V] [c CljM.V]] OOV
     (vm 'c OOV noneOV {'vnil [[] (someV noneV)]
                        'vcons [['h 't] (bindB '(CljM.keq k h) ['q]
                                               (list 'if 'q '(Option.some (Option.some h)) '(CljM.sfind k t)))]}))
   (defm 'CljM.lookD [['o OOV] '[d CljM.V]] OV
     (list 'Option.bind 'o (list 'fn ['r :- OV] '(Option.some (Option.getD r d)))))
   (defm 'CljM.found [['o OOV]] OV
     (list 'Option.bind 'o (list 'fn ['r :- OV] (boolV '(Option.isSome r)))))
   ;; vectors: an integer key is read with intValue (it wraps outside int range: no claim)
   (defm 'CljM.vecGet '[[it CljM.V] [k CljM.V] [d CljM.V]] OV
     (vm 'k OV (someV 'd)
         {'vlong [['i] (list 'if '(CljM.inInt i)
                             (list 'if '(Bool.and (<= 0 i) (< i (Int.ofNat (CljM.clen it))))
                                   (someV '(CljM.cnth it (Int.toNat i))) (someV 'd))
                             noneV)]}))
   (defm 'CljM.vecHas '[[it CljM.V] [k CljM.V]] OV
     (vm 'k OV (boolV false)
         {'vlong [['i] (list 'if '(CljM.inInt i)
                             (boolV '(Bool.and (<= 0 i) (< i (Int.ofNat (CljM.clen it)))))
                             noneV)]}))
   (defm 'CljM.get3 '[[m CljM.V] [k CljM.V] [d CljM.V]] OV
     (vm 'm OV (someV 'd) {'vmap [['e] '(CljM.lookD (CljM.find k e) d)]
                           'vumap [['e] '(CljM.lookD (CljM.find k e) d)]
                           'vrec [['t 'e] '(CljM.lookD (CljM.find k e) d)]
                           'vset [['e] '(CljM.lookD (CljM.sfind k e) d)]
                           'vvec [['it] '(CljM.vecGet it k d)]
                           ;; a number key indexes the string (a char): no claim in G1
                           'vstr [['s] (vm 'k OV (someV 'd) {'vlong [['i] noneV] 'vdouble [['f] noneV]})]
                           'vcons [['h 't] noneV] 'ventry [['x 'y 'z] noneV]}))
   (defm 'CljM.get '[[m CljM.V] [k CljM.V]] OV (list 'CljM.get3 'm 'k (c 'vnil)))
   (defm 'CljM.containsQ '[[m CljM.V] [k CljM.V]] OV
     (vm 'm OV noneV {'vnil [[] (boolV false)]
                      'vmap [['e] '(CljM.found (CljM.find k e))]
                      'vumap [['e] '(CljM.found (CljM.find k e))]
                      'vrec [['t 'e] '(CljM.found (CljM.find k e))]
                      'vset [['e] '(CljM.found (CljM.sfind k e))]
                      'vvec [['it] '(CljM.vecHas it k)]}))])

(defn- assoc-forms
  "assoc, dissoc and count."
  []
  ;; assoc: an existing key keeps its place (and its key object), a new key goes last
  [(defm 'CljM.assocC '[[k CljM.V] [v CljM.V] [c CljM.V]] OV
     (vm 'c OV noneV {'vnil [[] (someV (c 'ventry 'k 'v (c 'vnil)))]
                      'ventry [['k2 'w 'r]
                               (bindB '(CljM.keq k k2) ['q]
                                      (list 'if 'q (someV (c 'ventry 'k2 'v 'r))
                                            (bindV '(CljM.assocC k v r) ['r2] (someV (c 'ventry 'k2 'w 'r2)))))]}))
   ;; the chain c with its element n replaced by v, or v after its last (n its count)
   (defm 'CljM.assocN '[[c CljM.V] [n Nat] [v CljM.V]] OV
     (vm 'c OV noneV {'vnil [[] (list 'match-as 'n 'Nat OV (list 'zero (someV (c 'vcons 'v (c 'vnil)))) (list 'succ '[j] noneV))]
                      'vcons [['h 't] (list 'match-as 'n 'Nat OV (list 'zero (someV (c 'vcons 'v 't)))
                                            (list 'succ '[j] (bindV '(CljM.assocN t j v) ['t2] (someV (c 'vcons 'h 't2)))))]}))
   (defm 'CljM.vecAssoc '[[it CljM.V] [k CljM.V] [v CljM.V]] OV
     (vm 'k OV noneV {'vlong [['i] (list 'if '(Bool.and (CljM.inInt i) (<= 0 i))
                                         (bindV '(CljM.assocN it (Int.toNat i) v) ['it2] (someV (c 'vvec 'it2)))
                                         noneV)]}))
   (defm 'CljM.assoc '[[m CljM.V] [k CljM.V] [v CljM.V]] OV
     (vm 'm OV noneV {'vnil [[] (someV (c 'vmap (c 'ventry 'k 'v (c 'vnil))))]
                      'vmap [['e] (bindV '(CljM.assocC k v e) ['e2] (someV (c 'vmap 'e2)))]
                      ;; a map of unknown order stays one, whatever its size
                      'vumap [['e] (bindV '(CljM.assocC k v e) ['e2] (someV (c 'vumap 'e2)))]
                      ;; a record stays one of its class, whatever its size: no op reads the
                      ;; order of a record's entries (`record-forms`)
                      'vrec [['t 'e] (bindV '(CljM.assocC k v e) ['e2] (someV (c 'vrec 't 'e2)))]
                      'vvec [['it] '(CljM.vecAssoc it k v)]}))
   (defm 'CljM.dissocC '[[k CljM.V] [c CljM.V]] OV
     (vm 'c OV noneV {'vnil [[] (someV (c 'vnil))]
                      'ventry [['k2 'w 'r]
                               (bindB '(CljM.keq k k2) ['q]
                                      (list 'if 'q (someV 'r)
                                            (bindV '(CljM.dissocC k r) ['r2] (someV (c 'ventry 'k2 'w 'r2)))))]}))
   ;; a map of 9+ entries is a hash map; after dissoc its order is the hash order: no claim
   (defm 'CljM.dissoc '[[m CljM.V] [k CljM.V]] OV
     (vm 'm OV noneV {'vnil [[] (someV (c 'vnil))]
                      'vmap [['e] (list 'if '(<= 9 (CljM.clen e)) noneV
                                        (bindV '(CljM.dissocC k e) ['e2] (someV (c 'vmap 'e2))))]
                      'vumap [['e] (bindV '(CljM.dissocC k e) ['e2] (someV (c 'vumap 'e2)))]}))
   (defm 'CljM.count '[[m CljM.V]] OV
     (let [n (someV (c 'vlong '(Int.ofNat (CljM.clen it))))]
       (vm 'm OV noneV {'vnil [[] (someV (c 'vlong 0))]
                        'vlist [['it] n] 'vlseq [['o 'it] n] 'vvec [['it] n] 'vmap [['it] n] 'vset [['it] n]
                        'vrec [['t 'it] n] 'vumap [['it] n]
                        ;; a string: UTF-16 units, which are code points in the BMP
                        'vstr [['s] (list 'if '(CljM.bmpL (String.toList s))
                                          (someV (c 'vlong '(Int.ofNat (List.length (String.toList s))))) noneV)]})))])

(defn model-forms
  "The `a/defn ^:lean` forms defining `CljM.V` and the ops (G1 here, G2 in writ.lean.clj-model.colls),
   in dependency order."
  []
  (concat
   (value-forms)
   (equality-forms)
   (number-forms)
   (lookup-forms)
   (assoc-forms)
   (open-record-forms)
   (record-forms)
   ;; G2: sequences, maps, sets, higher-order functions, strings
   ((requiring-resolve 'writ.lean.clj-model.colls/model-forms))
   ;; G3: recursion
   (recursion-forms)))

;; ── Recursion (G3) ──────────────────────────────────────────────────────────────────────
;; A recursive Clojure function (self-calls, `recur`, `loop`, `letfn`, mutually recursive
;; a/defmodel functions) is a GROUP of members, one per arity, translated into one functional
;;   F : (Nat → V → … → Option V) → Nat → V → … → Option V      (self, member tag, arguments)
;; and run by `CljM.fix<k> F fuel tag x…`: structural recursion on the Nat fuel, `none` (no
;; claim) when it runs out. Fuel bounds the DEPTH of nested calls, not their number.

(def max-fix-arity
  "The most arguments a recursive member takes (`CljM.fix1` … `CljM.fix8`)."
  8)

(defn fix-type
  "`Nat → V → … → ret` with `k` value arguments (`ret` default `Option V`): a group's `self`."
  ([k] (fix-type k OV))
  ([k ret] (list '=> 'Nat (reduce (fn [acc _] (list '=> 'CljM.V acc)) ret (range k)))))

(defn fix-form
  "The fixpoint combinator `<base><k>` of a group whose members answer `ret`, `none` the
   answer at fuel zero: `CljM.fix<k>` (Option V, none), throw mode's `CljM.rfix<k>`
   (CljM.R, nc)."
  ([k] (fix-form "CljM.fix" OV noneV k))
  ([base ret none k]
   (let [nm (symbol (str base k))
         xs (mapv #(symbol (str "x" %)) (range 1 (inc k)))
         ys (mapv #(symbol (str "y" %)) (range 1 (inc k)))
         vs (fn [zs] (vec (mapcat (fn [z] [z :- 'CljM.V]) zs)))]
     (list 'writ.lean.core/defn nm (into ['F :- (list '=> (fix-type k ret) (fix-type k ret)) 'fuel :- 'Nat 'tag :- 'Nat] (vs xs)) ret
           (list 'match-as 'fuel 'Nat ret
                 (list 'zero none)
                 ;; the approximant is eta-expanded, so a compiled fix runs lazily
                 (list 'succ '[n] (list* 'F (list 'fn (into '[t :- Nat] (vs ys)) (list* nm 'F 'n 't ys)) 'tag xs)))))))

(defn- record-forms
  "A defrecord's map->R (Jolt's: the fields ks, each `(get m k)`, then m's other entries in its
   order, each assoc'd): a record of class t; ->R is it on the map of its arguments. m a map (a
   hash map of 9+ entries, in hash order: no claim), a record or nil; past 8 entries the
   record's order is not claimed. m a map of unknown order (`vumap`, an open record among
   them): the record's other entries are m's in some order. No op of the model reads the
   order of a record's entries (seq, keys, vals and the rest answer none on a record, `=`
   compares them as a set, `identF` only claims a term equal to itself), so the chain's order
   past the fields is not claimed either way."
  []
  [(defm 'CljM.recFieldsC '[[ks CljM.V] [e CljM.V] [more CljM.V]] OV
     (vm 'ks OV noneV {'vnil [[] (someV 'more)]
                       'vcons [['k 't] (bindV '(CljM.recFieldsC t e more) ['r]
                                              (bindV '(CljM.lookD (CljM.find k e) CljM.V.vnil) ['w]
                                                     (someV (c 'ventry 'k 'w 'r))))]}))
   (defm 'CljM.recExtrasC '[[ks CljM.V] [e CljM.V]] OV
     (vm 'e OV noneV {'vnil [[] (someV (c 'vnil))]
                      'ventry [['k 'w 'r] (bindV '(CljM.recExtrasC ks r) ['r2]
                                                 (bindV '(CljM.found (CljM.sfind k ks)) ['q]
                                                        (list 'if '(CljM.truthy q) (someV 'r2) (someV (c 'ventry 'k 'w 'r2)))))]}))
   (defm 'CljM.recFromC '[[t String] [ks CljM.V] [e CljM.V]] OV
     (list 'if '(<= 9 (CljM.clen e)) noneV
           (bindV '(CljM.recExtrasC ks e) ['x]
                  (bindV '(CljM.recFieldsC ks e x) ['r]
                         (list 'if '(<= 9 (CljM.clen r)) noneV (someV (c 'vrec 't 'r)))))))
   (defm 'CljM.mapToRec '[[t String] [ks CljM.V] [m CljM.V]] OV
     (vm 'm OV noneV {'vnil [[] '(CljM.recFromC t ks CljM.V.vnil)]
                      'vmap [['e] '(CljM.recFromC t ks e)]
                      'vrec [['t2 'e] '(CljM.recFromC t ks e)]
                      ;; a map of unknown order: its fields, then its other entries (`dropAll`,
                      ;; the fields are keywords, which keq compares with any key), in its order
                      'vumap [['e] (bindV '(CljM.recFieldsC ks e (CljM.dropAll ks e)) ['r] (someV (c 'vrec 't 'r)))]}))])

(defn- open-record-forms
  "An open record, as a law quantifies over one (writ.lean.clj-model.laws): its named
   entries, then the entries of any value `r` (a map's, nothing for any other value) whose
   keys are none of the record's keys `ks`, in a map whose order the model does not claim
   (`vumap`). Not a clojure.core op: it states which values a law ranges over. A map that
   conforms to the record holds each of its keys among the named entries or not at all (an
   absent Opt key), so its other entries are some `r` with those keys dropped (`dropAll`),
   in some order, and a law over the open record covers writ's open records; `CljM.dedupKw`
   drops any duplicate keyword entry from `r`'s chain (identity on every Clojure map, whose
   keys are distinct, while leaving non-keyword keys untouched), and `r` may still hold other
   values no map has, over which the law must hold too (a stronger claim). `CljM.dropK k c` is chain c without
   the entries whose key is k, or whose key the model cannot compare with k (none of a
   keyword: keq of a keyword answers for every key). `CljM.encV` is the identity, the codec
   of a parameter that is any value."
  []
  [(defm 'CljM.appendE '[[e CljM.V] [x CljM.V]] 'CljM.V
     (vm 'e 'CljM.V 'x {'ventry [['k 'v 't] (c 'ventry 'k 'v '(CljM.appendE t x))]}))
   (defm 'CljM.dropK '[[k CljM.V] [e CljM.V]] 'CljM.V
     (vm 'e 'CljM.V (c 'vnil)
         {'ventry [['k2 'w 't] '(match-as (CljM.keq k k2) (Option Bool) CljM.V
                                          (none (CljM.dropK k t))
                                          (some [q] (if q (CljM.dropK k t) (CljM.V.ventry k2 w (CljM.dropK k t)))))]}))
   (defm 'CljM.kwName '[[k CljM.V]] '(Option String)
     (vm 'k '(Option String) (none-of 'String) {'vkw [['s] '(Option.some s)]}))
   (defm 'CljM.dedupKw '[[e CljM.V]] 'CljM.V
     (vm 'e 'CljM.V (c 'vnil)
         {'ventry [['k 'w 't]
                   '(match-as (CljM.kwName k) (Option String) CljM.V
                      (none (CljM.V.ventry k w (CljM.dedupKw t)))
                      (some [s] (CljM.V.ventry (CljM.V.vkw s) w (CljM.dropK (CljM.V.vkw s) (CljM.dedupKw t)))))]}))
   (defm 'CljM.restOf '[[r CljM.V]] 'CljM.V
     (vm 'r 'CljM.V (c 'vnil) '{vmap [[e] (CljM.dedupKw e)] vumap [[e] (CljM.dedupKw e)]}))
   (defm 'CljM.dropAll '[[ks CljM.V] [e CljM.V]] 'CljM.V
     (vm 'ks 'CljM.V 'e '{vcons [[k t] (CljM.dropK k (CljM.dropAll t e))]}))
   (defm 'CljM.openRec '[[m CljM.V] [ks CljM.V] [r CljM.V]] OV
     (vm 'm OV noneV {'vnil [[] (someV (c 'vumap '(CljM.dropAll ks (CljM.restOf r))))]
                      'vmap [['e] (someV (c 'vumap '(CljM.appendE e (CljM.dropAll ks (CljM.restOf r)))))]}))
   '(writ.lean.core/defn CljM.encV [v :- CljM.V] CljM.V v)])

(defn recursion-forms
  "`CljM.weight` (the default fuel measure), `CljM.toFuel` (a user `:fuel` value) and the
   fixpoint combinators `CljM.fix1` … `CljM.fix8`."
  []
  (into
   [;; nodes, where an integer counts |i| + 1 and a string twice its length + 1: recursion
    ;; that walks a collection, shortens a string or counts an integer toward 0 has depth below
    ;; it. A string of n chars outweighs the seq of its rest, n - 1 chars at 2 each and 2
    ;; (`(next s)`), so a measure on it decreases there.
    (defm 'CljM.weight '[[v CljM.V]] 'Nat
      (vm 'v 'Nat 1 '{vlong [[i] (+ (Int.natAbs i) 1)]
                      vstr [[s] (+ (+ (List.length (String.toList s)) (List.length (String.toList s))) 1)]
                      vcons [[h t] (+ (+ (CljM.weight h) (CljM.weight t)) 1)]
                      ventry [[k w r] (+ (+ (CljM.weight k) (+ (CljM.weight w) (CljM.weight r))) 1)]
                      vlist [[it] (+ (CljM.weight it) 1)] vlseq [[o it] (+ (CljM.weight it) 1)]
                      vvec [[it] (+ (CljM.weight it) 1)] vmap [[it] (+ (CljM.weight it) 1)]
                      vset [[it] (+ (CljM.weight it) 1)]
                      vment [[k w] (+ (+ (CljM.weight k) (CljM.weight w)) 4)]
                      vrec [[t it] (+ (CljM.weight it) 1)]
                      vumap [[it] (+ (CljM.weight it) 1)]}))
    (defm 'CljM.toFuel [['r OV]] 'Nat
      (list 'Option.getD (list 'Option.bind 'r (list 'fn '[v :- CljM.V]
                                                     (vm 'v '(Option Nat) (none-of 'Nat)
                                                         {'vlong [['i] '(Option.some (Int.toNat i))]})))
            0))]
   (map fix-form (range 1 (inc max-fix-arity)))))


;; ── Installation ────────────────────────────────────────────────────────────────────────

(defn installed? []
  (some? (env/lookup (a/env) (name/from-string (str "CljM.fix" max-fix-arity)))))

(def ^:private model-ns 'writ.lean.clj-model.kernel)

(defn- the-model-ns []
  (state/prepared-ns model-ns #(binding [*ns* %] (refer-clojure))))

(defn eval-forms!
  "Evaluate generated declaration forms (`a/defn`, `a/inductive`, `a/theorem`) in the model's
   namespace, Lean-style (`config/*clj-surface*` false), quietly, as one build (a/atomically):
   when a form fails, none of the forms' declarations is kept."
  [forms]
  (binding [a/*verbose* false
            config/*clj-surface* false
            *ns* (the-model-ns)]
    (a/atomically #(doseq [f forms] (eval f)))))

(defn install-model!
  "Define `CljM.V` and the model's ops on the current env (an Init env: Int, Float, Char, String,
   Option). Idempotent. Returns :installed."
  []
  (locking #'install-model!
    (when-not (installed?)
      (eval-forms! (model-forms))))
  :installed)

;; ── Kernel evaluation (in place of Ansatz's compiled runtime) ───────────────────────────
;; `encode` is the surface term of a Clojure value (seqs in their iteration order: hash order
;; for hash maps and sets), `evaluate` has the kernel reduce a model application and reads the
;; result back as EDN, `agree?` compares it with what Jolt returns.

(defn- vctor [ct & args] (let [s (symbol (str "CljM.V." ct))] (if (seq args) (list* s args) s)))
(defn- chain-of [xs] (reduce (fn [acc x] (vctor 'vcons x acc)) (vctor 'vnil) (reverse xs)))

(defn record-tag
  "The tag of record `r`'s class in the model (`vrec`): the class as `str` prints it."
  [r]
  (str (type r)))

(defn- round-trippable-named? [x]
  (let [ns (namespace x)
        nm (name x)]
    (and (or (nil? ns) (and (seq ns) (not (str/includes? ns "/"))))
         (seq nm)
         (or (not (str/includes? nm "/")) (= "/" nm)))))

(defn round-trippable-sym?
  "Is `x` a symbol uniquely determined by `(str x)`? True iff its namespace (if any) is
   non-empty and contains no `/`, and its name is non-empty and either contains no `/` or is
   `/` itself (covering `'/` and `'clojure.core//`, while rejecting `(symbol nil \"foo/bar\")`
   which collides with `'foo/bar` under `(str x)`)."
  [x]
  (and (symbol? x) (round-trippable-named? x)))

(defn round-trippable-kw?
  "Is `x` a keyword uniquely determined by `(str x)`? True iff its namespace (if any) is
   non-empty and contains no `/`, and its name is non-empty and either contains no `/` or is
   `/` itself (rejecting `(keyword nil \"foo/bar\")` which collides with `:foo/bar` under
   `(str x)`)."
  [x]
  (and (keyword? x) (round-trippable-named? x)))

(defn valid-char?
  "Is `x` a character whose code point is a valid Unicode scalar value
   (0..0xD7FF or 0xE000..0x10FFFF)? Lean's `Char.ofNat` collapses surrogates
   and out-of-range values to 0."
  [x]
  (and (char? x)
       (let [n (long (int x))]
         (and (<= 0 n 0x10FFFF)
              (not (<= 0xD800 n 0xDFFF))))))

(defn- encode-char [x]
  (if (valid-char? x)
    (vctor 'vchar (list 'Char.ofNat (long (int x))))
    (throw (ex-info "clj-model: character is not a Unicode scalar value"
                    {:kind :clj/refused :reason :unmodelled-form :form x}))))

(defn- encode-sym [x]
  (if (round-trippable-sym? x)
    (vctor 'vsym (str x))
    (throw (ex-info "clj-model: symbol is not uniquely determined by (str x)"
                    {:kind :clj/refused :reason :unmodelled-form :form x}))))

(defn- encode-kw [x]
  (if (round-trippable-kw? x)
    (vctor 'vkw (subs (str x) 1))
    (throw (ex-info "clj-model: keyword is not uniquely determined by (str x)"
                    {:kind :clj/refused :reason :unmodelled-form :form x}))))

(defn sorted-coll?
  "Is x a sorted map or set? One keeps its keys in their comparator's order and throws on a
   key that does not compare, neither of which `vmap` and `vset` say, so it has no model."
  [x]
  (and (coll? x) (sorted? x)))

(defn- check-unsorted! [x]
  (when (sorted-coll? x)
    (throw (ex-info "clj-model: no model for a sorted map or set"
                    {:kind :clj/refused :reason :unmodelled-form :form x}))))

(defn map-ctor
  "The constructor of map x: `vmap`, its entries in the order they went in, or `vumap` for a
   hash map of at most 8 entries, as `(hash-map :z 1 :y 2)` makes, whose order is its hash's
   and changes with the next key. A larger `vmap` claims no order. Throws for a sorted map."
  [x]
  (check-unsorted! x)
  (if (and (instance? clojure.lang.PersistentHashMap x) (<= 2 (count x) 8)) 'vumap 'vmap))

(defn set-ctor
  "The constructor of set x, `vset`. Throws for a sorted set."
  [x]
  (check-unsorted! x)
  'vset)

(declare encode)

(defn- encode-entries [x]
  (reduce (fn [acc [k v]] (vctor 'ventry (encode k) (encode v) acc)) (vctor 'vnil) (reverse (seq x))))

(defn encode
  "The surface term of the `CljM.V` of a Clojure value. A seq is `vlseq true` (ordered), a list
   `vlist`; a map or set chains its entries in its iteration order (`map-ctor`), a sorted one
   is refused. A NaN is `0.0 / 0.0` and
   an infinity `1.0 / 0.0` (or its negation), which the kernel's Float evaluates to them."
  [x]
  (cond
    (nil? x) (vctor 'vnil)
    (boolean? x) (vctor 'vbool x)
    (integer? x) (vctor 'vlong x)
    (double? x) (vctor 'vdouble (cond (Double/isNaN x) '(Float.div 0.0 0.0)
                                      (Double/isInfinite x) (if (pos? x) '(Float.div 1.0 0.0)
                                                                '(Float.neg (Float.div 1.0 0.0)))
                                      ;; the elaborator takes no negative Float literal (-0.0 included)
                                      (str/starts-with? (str x) "-") (list 'Float.neg (- x))
                                      :else x))
    (char? x) (encode-char x)
    (string? x) (vctor 'vstr x)
    (keyword? x) (encode-kw x)
    (symbol? x) (encode-sym x)
    (map-entry? x) (vctor 'vment (encode (key x)) (encode (val x)))
    (record? x) (vctor 'vrec (record-tag x) (encode-entries x))
    (map? x) (vctor (map-ctor x) (encode-entries x))
    (set? x) (vctor (set-ctor x) (chain-of (map encode x)))
    (vector? x) (vctor 'vvec (chain-of (map encode x)))
    (list? x) (vctor 'vlist (chain-of (map encode x)))
    (seq? x) (vctor 'vlseq true (chain-of (map encode x)))
    :else (throw (ex-info "clj-model: no model for this value" {:x x :class (class x)}))))

(defn- evaluator
  "A fresh kernel checker that evaluates one closed model term in env. Sharing one across
   evaluations kept every whnf and unfolding result alive: on the codec tests that grew past a
   4 GB heap and ran 16x slower than a fresh checker per term."
  [env]
  (ktc/mk-tc env))

(defn- head-name [x]
  (let [h (e/get-app-fn x)] (when (e/const? h) (name/->string (e/const-name h)))))

(defn- nat-of [t x]
  (let [r (ktc/whnf t x)]
    (cond (e/lit-nat? r) (e/lit-nat-val r)
          (= "Nat.zero" (head-name r)) 0
          (= "Nat.succ" (head-name r)) (inc' (nat-of t (e/app-arg r)))
          :else (throw (ex-info "clj-model: not a numeral" {:expr (e/->string r)})))))

(defn- app-of [t s & args]
  (apply e/app* (e/const' (name/from-string s) []) args))

(defn- decode-int [t x]
  (let [r (ktc/whnf t x)]
    (case (head-name r)
      "Int.ofNat" (let [n (nat-of t (e/app-arg r))] (if (<= n Long/MAX_VALUE) (long n) (bigint n)))
      "Int.negSucc" (let [n (- (inc' (nat-of t (e/app-arg r))))] (if (>= n Long/MIN_VALUE) (long n) (bigint n)))
      (throw (ex-info "clj-model: not an Int" {:expr (e/->string r)})))))

(defn- decode-char [t x] (char (nat-of t (app-of t "Char.toNat" x))))

(defn- decode-list [t x elem]
  (loop [x x acc []]
    (let [r (ktc/whnf t x) [_ args] (e/get-app-fn-args r)]
      (case (head-name r)
        "List.nil" acc
        "List.cons" (recur (nth args 2) (conj acc (elem (nth args 1))))
        (throw (ex-info "clj-model: not a List" {:expr (e/->string r)}))))))

(defn- decode-string [t x]
  (let [r (ktc/whnf t x)]
    (if (e/lit-str? r)
      (e/lit-str-val r)
      (apply str (decode-list t (app-of t "String.toList" x) #(decode-char t %))))))

(defn- decode-double
  "A Float term's double: the kernel computes `Float.toBits` (Init's Float model), read as the
   IEEE bits."
  [t x]
  (let [n (nat-of t (app-of t "UInt64.toNat" (app-of t "Float.toBits" x)))
        bits (if (>= n 9223372036854775808N) (long (- n 18446744073709551616N)) (long n))]
    (Double/longBitsToDouble bits)))

(defn- decode-bool [t x]
  (case (head-name (ktc/whnf t x)) "Bool.true" true "Bool.false" false
        (throw (ex-info "clj-model: not a Bool" {:expr (e/->string x)}))))

(declare decode-v)

(defn- unchain [t x]
  (loop [x x acc []]
    (let [r (ktc/whnf t x) [_ args] (e/get-app-fn-args r)]
      (case (head-name r)
        "CljM.V.vnil" acc
        "CljM.V.vcons" (recur (nth args 1) (conj acc (decode-v t (nth args 0))))
        "CljM.V.ventry" (recur (nth args 2) (conj acc [(decode-v t (nth args 0)) (decode-v t (nth args 1))]))
        (throw (ex-info "clj-model: malformed chain" {:expr (e/->string r)}))))))

(defn decode-v
  "The Clojure value of a closed `CljM.V` term, reduced by the kernel. A hash-ordered seq
   (`vlseq false`) carries ::unordered metadata; a double is read from its IEEE bits."
  [t x]
  (let [r (ktc/whnf t x) [_ args] (e/get-app-fn-args r)]
    (case (head-name r)
      "CljM.V.vnil" nil
      "CljM.V.vbool" (decode-bool t (nth args 0))
      "CljM.V.vlong" (decode-int t (nth args 0))
      "CljM.V.vdouble" (decode-double t (nth args 0))
      "CljM.V.vchar" (decode-char t (nth args 0))
      "CljM.V.vstr" (decode-string t (nth args 0))
      "CljM.V.vkw" (keyword (decode-string t (nth args 0)))
      "CljM.V.vsym" (symbol (decode-string t (nth args 0)))
      "CljM.V.vlist" (apply list (unchain t (nth args 0)))
      "CljM.V.vlseq" (let [o (decode-bool t (nth args 0)) xs (unchain t (nth args 1))]
                       (with-meta (apply list xs) {::seq true ::unordered (not o)}))
      "CljM.V.vvec" (vec (unchain t (nth args 0)))
      "CljM.V.vmap" (reduce (fn [m [k v]] (assoc m k v)) {} (unchain t (nth args 0)))
      "CljM.V.vset" (set (unchain t (nth args 0)))
      "CljM.V.vumap" (reduce (fn [m [k v]] (assoc m k v)) {} (unchain t (nth args 0)))
      "CljM.V.vrep" (throw (ex-info "clj-model: an infinite seq, (repeat x), has no EDN" {:expr (e/->string r)}))
      "CljM.V.vment" (first {(decode-v t (nth args 0)) (decode-v t (nth args 1))})
      "CljM.V.vrec" (let [tag (decode-string t (nth args 0))
                          ;; "class a.b_c.R": map->R of namespace a.b-c
                          [_ nsp r] (re-matches #"(?:class )?(.+)\.([^.]+)" tag)
                          ctor (some-> nsp (str/replace "_" "-") symbol find-ns (ns-resolve (symbol (str "map->" r))))]
                      (when-not ctor (throw (ex-info "clj-model: no defrecord for this record's class" {:tag tag})))
                      (@ctor (reduce (fn [m [k v]] (assoc m k v)) (array-map) (unchain t (nth args 1)))))
      (throw (ex-info "clj-model: not a value" {:expr (e/->string r)})))))

(defn evaluate
  "Have the kernel evaluate the model term `form` (a surface term of type `Option CljM.V`, e.g.
   `(CljM.add (CljM.V.vlong 1) (CljM.V.vlong 2))`). Returns {:some edn}, or nil for `none`
   (no claim)."
  [form]
  (let [env (a/env)
        t (evaluator env)
        x (elab/elaborate env form)
        r (ktc/whnf t x)]
    (case (head-name r)
      "Option.none" nil
      "Option.some" {:some (decode-v t (e/app-arg r))}
      (throw (ex-info "clj-model: the model did not reduce to an Option" {:expr (e/->string r)})))))

(defn evaluate-op
  "`evaluate` the model op `op` (a name, e.g. \"CljM.add\") on Clojure values `args`."
  [op & args]
  (evaluate (list* (symbol op) (map encode args))))

;; ── Values of DSL types ─────────────────────────────────────────────────────────────────
;; A DSL function (an `a/defn`) has no Jolt runtime in writ: its Var holds the kernel name.
;; These read a Clojure value as a closed term of a DSL type and back, so the kernel can
;; evaluate a DSL function on Clojure values (Nat Int Bool String Float Unit, List, Option,
;; Prod, and a structure, read as a map of its fields).

(defn- float-term [x]
  (when (or (Double/isNaN x) (Double/isInfinite x))
    (throw (ex-info "clj-model: a NaN or an infinity has no literal" {:x x})))
  (if (str/starts-with? (str x) "-") (list 'Float.neg (- (double x))) (double x)))

(defn- structure-fields
  "[[field type] …] of the structure `ty` (one constructor), or nil."
  [ty]
  (when (symbol? ty)
    (when-let [ci (env/lookup (a/env) (name/from-string (str ty)))]
      (when (= 1 (count (:ctors ci)))
        (let [ctor (first (:ctors ci))
              fields (loop [t (:type (env/lookup (a/env) ctor)) acc []]
                       (if (e/forall? t) (recur (e/forall-body t) (conj acc (str (e/forall-name t)))) acc))]
          {:ctor (name/->string ctor) :fields (mapv keyword fields)})))))

(defn encode-typed
  "The surface term of the Clojure value `x` at the DSL type `ty`."
  [x ty]
  (let [head (if (seq? ty) (first ty) ty)]
    (case head
      Nat (do (when-not (and (integer? x) (not (neg? x))) (throw (ex-info "clj-model: not a Nat" {:x x}))) (bigint x))
      Int (if (neg? x) (list 'Int.negSucc (bigint (- (- x) 1))) (list 'Int.ofNat (bigint x)))
      Bool (boolean x)
      String x
      Float (float-term x)
      Unit 'Unit.unit
      List (let [t (second ty)]
             (reduce (fn [acc v] (list 'List.cons t (encode-typed v t) acc)) (list 'List.nil t) (reverse x)))
      Option (if (nil? x) (list 'Option.none (second ty)) (list 'Option.some (second ty) (encode-typed x (second ty))))
      Prod (let [[_ a b] ty] (list 'Prod.mk a b (encode-typed (first x) a) (encode-typed (second x) b)))
      (if-let [{:keys [ctor fields]} (structure-fields ty)]
        (let [ci (env/lookup (a/env) (name/from-string ctor))
              ftys (loop [t (:type ci) acc []] (if (e/forall? t) (recur (e/forall-body t) (conj acc (symbol (e/->string (e/forall-type t))))) acc))]
          (list* (symbol ctor) (map (fn [f t] (encode-typed (get x f) t)) fields ftys)))
        (throw (ex-info "clj-model: no reading of this type" {:type ty}))))))

(defn decode-typed
  "The Clojure value of the closed term `x` of DSL type `ty`, reduced by the kernel."
  [t x ty]
  (let [head (if (seq? ty) (first ty) ty)]
    (case head
      Nat (let [n (nat-of t x)] (if (<= n Long/MAX_VALUE) (long n) (bigint n)))
      Int (decode-int t x)
      Bool (decode-bool t x)
      String (decode-string t x)
      Float (decode-double t x)
      Unit nil
      List (decode-list t x #(decode-typed t % (second ty)))
      Option (let [r (ktc/whnf t x)]
               (case (head-name r)
                 "Option.none" nil
                 "Option.some" (decode-typed t (e/app-arg r) (second ty))
                 (throw (ex-info "clj-model: not an Option" {:expr (e/->string r)}))))
      Prod (let [r (ktc/whnf t x) [_ args] (e/get-app-fn-args r)]
             [(decode-typed t (nth args 2) (nth ty 1)) (decode-typed t (nth args 3) (nth ty 2))])
      (if-let [{:keys [fields]} (structure-fields ty)]
        (let [r (ktc/whnf t x) [_ args] (e/get-app-fn-args r)
              ci (env/lookup (a/env) (name/from-string (head-name r)))
              ftys (loop [ty (:type ci) acc []] (if (e/forall? ty) (recur (e/forall-body ty) (conj acc (symbol (e/->string (e/forall-type ty))))) acc))]
          (zipmap fields (map #(decode-typed t %1 %2) (take-last (count fields) args) ftys)))
        (throw (ex-info "clj-model: no reading of this type" {:type ty}))))))

(defn evaluate-typed
  "Have the kernel evaluate the closed surface term `form` of DSL type `ty`; its Clojure value."
  [form ty]
  (let [env (a/env)]
    (decode-typed (evaluator env) (elab/elaborate env form) ty)))

;; ── Comparing a model's answer with Jolt's ──────────────────────────────────────────────

(defn- seq-kind [x] (cond (vector? x) :vector (list? x) (if (::seq (meta x)) :seq :list) (seq? x) :seq))

(declare strict=)

(defn- same-elements? [xs ys]
  (and (= (count xs) (count ys))
       (empty? (reduce (fn [ys x]
                         (let [i (first (keep-indexed (fn [i y] (when (strict= x y) i)) ys))]
                           (if i (into (subvec ys 0 i) (subvec ys (inc i))) (reduced [::no]))))
                       (vec ys) xs))))

(defn- strict-number=
  "strict= when either side is a number."
  [x y]
  (cond
    (and (integer? x) (integer? y)) (== x y)
    (and (double? x) (double? y)) (or (and (Double/isNaN x) (Double/isNaN y))
                                      (and (== x y) (= (str x) (str y))))
    :else false))

(defn- strict-coll=
  "strict= when either side is a map or a set."
  [x y]
  (cond
    (and (map? x) (map? y)) (and (= (count x) (count y))
                                 (every? (fn [[k v]] (and (contains? y k) (strict= v (get y k)))) x))
    (and (set? x) (set? y)) (same-elements? (seq x) (seq y))
    :else false))

(defn- strict-seq=
  "strict= when either side is a seq kind; nil when neither is."
  [x y]
  (when (or (seq-kind x) (seq-kind y))
    (and (= (seq-kind x) (seq-kind y))
         (= (count x) (count y))
         (every? true? (map strict= x y)))))

(defn strict=
  "Clojure `=` that also keeps what `=` forgets but the EDN shows: a vector is not a seq, a
   list is not another seq, integers and doubles differ, 0.0 ≠ -0.0; NaN equals NaN. Maps and
   sets are compared order-free, and so is a seq either side marks hash-ordered (`decode-v`
   marks the model's)."
  [x y]
  (cond
    (and (or (::unordered (meta x)) (::unordered (meta y))) (seq? x) (seq? y)) (same-elements? x y)
    (or (number? x) (number? y)) (strict-number= x y)
    (or (map? x) (map? y) (set? x) (set? y)) (strict-coll= x y)
    (and (map-entry? x) (map-entry? y)) (and (strict= (key x) (key y)) (strict= (val x) (val y)))
    (or (seq-kind x) (seq-kind y)) (strict-seq= x y)
    :else (= x y)))

(defn agree?
  "Is the model's answer `claim` ({:some edn} or nil) adequate for Jolt's outcome, a thunk
   running the Clojure function? No claim agrees with anything; a claim needs Jolt to return
   that value (strict=) rather than throw."
  [claim thunk]
  (or (nil? claim)
      (let [r (try {:value (thunk)} (catch Throwable t {:threw t}))]
        (and (contains? r :value)
             (strict= (:some claim) (let [v (:value r)] (if (seq? v) (doall v) v)))))))

;; ── Dependency closure ──────────────────────────────────────────────────────────────────

(defn- direct-constants
  "The constants ci's type, value (of a definition, theorem or opaque) and constructors (of an
   inductive) mention, as a set."
  [ci]
  (let [acc (volatile! (transient #{}))
        seen (java.util.IdentityHashMap.)
        go (fn go [x]
             (when-not (.containsKey seen x)
               (.put seen x true)
               (case (e/tag x)
                 :const (vswap! acc conj! (e/const-name x))
                 :app (do (go (e/app-fn x)) (go (e/app-arg x)))
                 :lam (do (go (e/lam-type x)) (go (e/lam-body x)))
                 :forall (do (go (e/forall-type x)) (go (e/forall-body x)))
                 :let (do (go (e/let-type x)) (go (e/let-value x)) (go (e/let-body x)))
                 :mdata (go (e/mdata-expr x))
                 :proj (go (e/proj-struct x))
                 nil)))]
    (when (:type ci) (go (:type ci)))
    (when (and (#{:def :thm :opaque} (:kind ci)) (:value ci)) (go (:value ci)))
    (let [s (persistent! @acc)]
      (if (= :induct (:kind ci)) (into s (:ctors ci)) s))))

(defn closure-constants
  "The declarations (constant info maps) the constants `names` depend on, themselves included,
   through types, values and an inductive's constructors (as Lean's CollectAxioms walks them).
   Each declaration's own constants are collected once per environment. With `leaf?`, a
   declaration it is true of is included but what it depends on is not walked through it: a
   caller that knows those dependencies cannot hold what it looks for (the constants of a base
   environment, which the caller's declarations come after) need not walk Init again."
  ([environment names] (closure-constants environment names (constantly false)))
  ([environment names leaf?]
   ;; breadth first: `todo` is a queue, read from `i`
   (loop [todo (mapv #(name/from-string (str %)) names) i 0 visited (transient #{}) out (transient [])]
     (if (< i (count todo))
       (let [c (nth todo i)]
         (if (contains? visited c)
           (recur todo (inc i) visited out)
           (if-let [ci (env/lookup environment c)]
             (recur (if (leaf? c ci)
                      todo
                      (into todo (env/memo environment ::direct-constants c #(direct-constants ci))))
                    (inc i) (conj! visited c) (conj! out ci))
             (recur todo (inc i) (conj! visited c) out))))
       (persistent! out)))))
