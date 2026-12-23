(ns writ.kernel.reduce
  "Reduction to weak head normal form, as Lean's kernel does it: beta,
  zeta (let, and let-bound free variables), delta (definitions and
  theorems, by their values), iota (recursor rules, K-like recursors,
  structure eta on recursor majors), projections, quotient reduction, and
  the Nat literal extension (Nat.succ and the binary primitives evaluated
  on literals, literals turned into constructors) and string literals
  expanded to String.ofList.

  The checker state is the map writ.kernel.tc/mk-tc builds; this
  namespace reads its environment, local context, fuel and caches, and
  calls back into the checker through :infer-fn, :def-eq-fn and :prop-fn
  for K-like and structure-eta reduction of recursor majors (Lean's
  reduce_recursor takes the same three).

  Ported from Ansatz's kernel (src-java/ansatz/kernel/Reducer.java,
  Apache 2.0), itself a reimplementation of Lean 4's kernel
  (type_checker.cpp, inductive.cpp, quot.cpp; Apache 2.0, Microsoft
  Corporation).  See NOTICE."
  (:require [writ.kernel.budget :as b]
            [writ.kernel.env :as env]
            [writ.kernel.expr :as e]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n])
  (:import [java.util HashMap]))

(set! *warn-on-reflection* true)

(defn kernel-error
  "An ex-info carrying {:kernel/error kind} and data."
  ([kind msg] (kernel-error kind msg {}))
  ([kind msg data] (ex-info msg (assoc data :kernel/error kind))))

;; --- fuel ------------------------------------------------------------------------

(defn check-fuel!
  "Spend one step of tc's budget; out of fuel throws {:kernel/error :out-of-fuel}.
  A tc without a budget (:fuel holding nil) never runs out. Each step is a heartbeat
  (writ.kernel.budget/check-system!)."
  [tc]
  (b/check-system!)
  (let [f (:fuel tc)]
    (when-let [k @f]
      (when (neg? (vreset! f (dec k)))
        (throw (kernel-error :out-of-fuel "the kernel ran out of fuel"))))))

;; --- Lean's expression equality (operator==): binder names and info ignored ---

(defn expr-eq?
  "Lean's structural equality on expressions (expr_eq_fn without binder
  info): binder names and binder info do not matter.  Memoised on pairs of
  composite nodes (writ.kernel.expr/equal?)."
  [a b]
  (e/equal? a b false))

;; --- the checker's caches: open addressing on the stored hash ------------------------
;;
;; Keys are compared by full structural equality, binder names and binder info
;; included (Expr.equals, through the memoised e/equal?), so a hit returns what
;; was computed for the very same term, as the java.util.HashMap these replace
;; did.  The rest of what a value depends on is fixed for a checker: one
;; environment, one set of universe parameters (a constant carries its own
;; levels in the key), and free variables whose ids are never reused with a
;; different type (fresh ids only grow; add-local! refuses a public id again
;; with another type).  Lean keys its caches modulo binder names and info;
;; this does not, so a cached type or whnf keeps the binder names and info
;; of the term it was computed for.

;; h is a stored hash, non-negative and under 2^32, so its shifts are quotients by
;; powers of two: Jolt's bit-shift-right wraps its result to 64 bits through a
;; bignum mask, and this runs on every cache probe
(defn- spread ^long [^long h]
  (let [x (bit-xor h (quot h 8192))]
    (quot (* (bit-and x 0x3FFFFFF) 0x9E3779B) 1048576)))

(defn- same? [x k] (or (identical? x k) (and (== (e/hash-of x) (e/hash-of k)) (e/equal? x k true))))

(defn em-new "An empty expression map." [] (object-array [(object-array 16) (object-array 16) 0]))

(defn em-get [^objects m k]
  (let [^objects ks (aget m 0), mask (dec (alength ks))]
    (loop [i (bit-and (spread (e/hash-of k)) mask)]
      (let [x (aget ks i)]
        (cond (nil? x) nil
              (same? x k) (aget ^objects (aget m 1) i)
              :else (recur (bit-and (inc i) mask)))))))

(declare em-put!)

(defn- em-grow! [^objects m]
  (let [^objects ks (aget m 0), ^objects vs (aget m 1), n (* 2 (alength ks))]
    (aset m 0 (object-array n)) (aset m 1 (object-array n)) (aset m 2 0)
    (dotimes [i (alength ks)] (when-let [k (aget ks i)] (em-put! m k (aget vs i))))))

(defn em-put! [^objects m k v]
  (when (>= (* 2 (long (aget m 2))) (alength ^objects (aget m 0))) (em-grow! m))
  (let [^objects ks (aget m 0), mask (dec (alength ks))]
    (loop [i (bit-and (spread (e/hash-of k)) mask)]
      (let [x (aget ks i)]
        (cond (nil? x) (do (aset ks i k) (aset ^objects (aget m 1) i v) (aset m 2 (inc (long (aget m 2)))))
              (same? x k) (aset ^objects (aget m 1) i v)
              :else (recur (bit-and (inc i) mask)))))))

;; pair sets, for the definitional-equality caches: parallel arrays [as bs size]
(defn ps-new "An empty set of expression pairs." [] (object-array [(object-array 16) (object-array 16) 0]))

(defn- pair-hash ^long [a b] (bit-and (+ (* (e/hash-of a) 31) (e/hash-of b)) 0xFFFFFFF))

(defn ps-contains? [^objects m a b]
  (let [^objects as (aget m 0), ^objects bs (aget m 1), mask (dec (alength as))]
    (loop [i (bit-and (spread (pair-hash a b)) mask)]
      (let [x (aget as i)]
        (cond (nil? x) false
              (and (same? x a) (same? (aget bs i) b)) true
              :else (recur (bit-and (inc i) mask)))))))

(declare ps-add!)

(defn- ps-grow! [^objects m]
  (let [^objects as (aget m 0), ^objects bs (aget m 1), n (* 2 (alength as))]
    (aset m 0 (object-array n)) (aset m 1 (object-array n)) (aset m 2 0)
    (dotimes [i (alength as)] (when-let [a (aget as i)] (ps-add! m a (aget bs i))))))

(defn ps-add! [^objects m a b]
  (when (>= (* 2 (long (aget m 2))) (alength ^objects (aget m 0))) (ps-grow! m))
  (let [^objects as (aget m 0), ^objects bs (aget m 1), mask (dec (alength as))]
    (loop [i (bit-and (spread (pair-hash a b)) mask)]
      (let [x (aget as i)]
        (cond (nil? x) (do (aset as i a) (aset bs i b) (aset m 2 (inc (long (aget m 2)))))
              (and (same? x a) (same? (aget bs i) b)) nil
              :else (recur (bit-and (inc i) mask)))))))

;; --- one copy of each term the caches keep --------------------------------------------
;;
;; A long reduction rebuilds equal terms over and over (each instantiation of a body makes
;; its own copy), and the caches kept every copy: ewd840-spec's init:ready laws held 3+ GB
;; live in one checker (writ-c7d.147).  Once a checker's caches have stored *share-after*
;; terms, it shares what they hold through its table of shared nodes
;; (writ.kernel.expr/share), and from then on what they store, so equal terms are kept
;; once, and what it computes and returns is that one copy.  A shared node is equal to the
;; term it stands for in every field, binder names and info included (same?'s equality), so
;; every lookup finds what it found before, with the same answer.  Only the identity of
;; terms changes, which a heartbeat count sees where an identity test cuts a comparison
;; short; a check whose caches stay small is not changed at all.  The entries stored before
;; are shared too when sharing starts: left as they were, the mix of copies cost
;; ewd840-spec's init:ready 17% more heartbeats.

(def ^:dynamic *share-after*
  "How many terms a checker's caches store before it shares them."
  65536)

(def ^:private cache-keys
  [:whnf-core-cache :whnf-cache :unfold-cache :infer-cache :infer-only-cache :success :failure])

(defn- share-stored!
  "Every key and value tc's caches hold replaced by its table node, in place: a node's hash
  is its term's, so each stays in its slot."
  [tc]
  (let [t (:shared tc)]
    (doseq [k cache-keys]
      (let [^objects m (k tc), ^objects ks (aget m 0), ^objects vs (aget m 1)]
        (dotimes [i (alength ks)]
          (when-let [x (aget ks i)]
            (aset ks i (e/share t x))
            (aset vs i (e/share t (aget vs i)))))))))

(defn share
  "What tc's caches store for x: once they have stored *share-after* terms, the node of tc's
  table of shared nodes equal to x, else x."
  [tc x]
  (if-let [t (:shared tc)]
    (let [n (:stored tc), k (long @n)]
      (cond (neg? k) (e/share t x)
            (< k (long *share-after*)) (do (vreset! n (inc k)) x)
            :else (do (vreset! n -1) (share-stored! tc) (e/share t x))))
    x))

(defn known
  "x's node in tc's table when it has one known already, else x: an equal key, the same one
  when x is or came from what the caches returned, so a lookup need not walk x."
  [tc x]
  (if-let [t (:shared tc)] (e/known t x) x))

;; --- small helpers -----------------------------------------------------------------

(defn level-subst
  "{param level} pairing names with levels positionally (to the shorter)."
  [names levels]
  (zipmap names levels))

(defn const0?
  "e is the constant nm with no universe arguments."
  [x nm]
  (and (e/const? x) (= nm (e/const-name x)) (empty? (e/const-levels x))))

(defn has-value?
  "Declarations delta can unfold: definitions and theorems (Lean's has_value)."
  [ci]
  (contains? #{:def :thm} (:kind ci)))

(defn hints-code
  "Reducibility hints as Lean compares them: -1 opaque, -2 abbrev, else the
  regular height.  Non-definitions (and a definition without hints) are opaque."
  ^long [ci]
  (if (= :def (:kind ci))
    (let [h (:hints ci)]
      (cond (= h :abbrev) -2
            (integer? h) (long h)
            :else -1))
    -1))

(defn lctx-decl [tc id] (get @(:lctx tc) id))

(defn- let-fvar? [tc x]
  (some? (:value (lctx-decl tc (e/fvar-id x)))))

;; --- Nat literals (Lean's reduce_nat) ------------------------------------------------

(def nat-zero-const (e/const n/nat-zero []))
(def nat-succ-const (e/const n/nat-succ []))

(def ^:private two32 4294967296)
(def ^:private small-bound 4611686018427387904)

(defn- bit-length ^long [x]
  (if (< x small-bound)
    (- 64 (Long/numberOfLeadingZeros (long x)))
    (loop [x x, k 0]
      (cond (zero? x) k
            (>= x small-bound) (recur (quot x two32) (+ k 32))
            :else (recur (quot x 2) (inc k))))))

(defn- bitwise
  "op on two naturals, in 32-bit limbs where the host's bit ops would not reach."
  [op a b]
  (if (and (< a small-bound) (< b small-bound))
    (op (long a) (long b))
    (+' (op (long (mod a two32)) (long (mod b two32)))
        (*' two32 (bitwise op (quot a two32) (quot b two32))))))

(defn- pow-nat [base ^long k]
  (loop [r 1, b base, k k]
    (if (zero? k)
      r
      (recur (if (odd? k) (*' r b) r) (if (> k 1) (*' b b) b) (quot k 2)))))

(defn- gcd-nat [a b] (if (zero? b) a (recur b (mod a b))))

(def nat-max-bytes
  "Lean's LEAN_NAT_MAX_SIZE default: the largest numeral the kernel builds, in bytes."
  (* 128 1024 1024))

(defn nat-bytes
  "lean_nat_size_in_bytes on a 64-bit runtime."
  ^long [x]
  (let [bits (bit-length x)] (if (<= bits 63) 8 (* 8 (quot (+ bits 63) 64)))))

(defn check-nat-size!
  "Lean's check_nat_size: refuse a numeral over the maximum size."
  ([x] (check-nat-size! x nat-max-bytes))
  ([x max-bytes]
   (when (> (nat-bytes x) max-bytes)
     (throw (kernel-error :nat-too-large
                          "the kernel refused a `Nat` numeral because its size exceeds the maximum")))))

(defn- count-arg ^long [x op]
  (when (> (bit-length x) 32)
    (throw (kernel-error :nat-too-large
                         (str "the kernel refused to evaluate `" op
                              "` because its second argument does not fit in a 32-bit unsigned integer"))))
  (long x))

(defn mk-bool [b] (e/const (if b n/bool-true n/bool-false) []))

(defn- checked [x] (check-nat-size! x) (e/nat-lit x))

(def ^:private nat-binops
  #{n/nat-add n/nat-sub n/nat-mul n/nat-div n/nat-mod n/nat-pow n/nat-gcd n/nat-beq n/nat-ble
    n/nat-land n/nat-lor n/nat-xor n/nat-shift-left n/nat-shift-right})

(defn nat-binop
  "The primitive op on literals a and b, as Lean's reduce_bin_nat_op and friends."
  [op a b]
  (condp = op
    n/nat-add (checked (+' a b))
    n/nat-sub (e/nat-lit (max 0 (-' a b)))
    n/nat-mul (checked (*' a b))
    n/nat-div (e/nat-lit (if (zero? b) 0 (quot a b)))
    n/nat-mod (e/nat-lit (if (zero? b) a (mod a b)))
    n/nat-gcd (e/nat-lit (gcd-nat a b))
    n/nat-beq (mk-bool (== a b))
    n/nat-ble (mk-bool (<= a b))
    n/nat-land (e/nat-lit (bitwise bit-and a b))
    n/nat-lor (e/nat-lit (bitwise bit-or a b))
    n/nat-xor (e/nat-lit (bitwise bit-xor a b))
    n/nat-pow (let [k (count-arg b "Nat.pow")]
                (when (and (> a 1) (not (zero? k)) (> (nat-bytes a) (quot nat-max-bytes k)))
                  (throw (kernel-error :nat-too-large
                                       "the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size")))
                (cond (<= a 1) (e/nat-lit (if (and (zero? a) (not (zero? k))) 0 1))
                      (zero? k) (e/nat-lit 1)
                      :else (e/nat-lit (pow-nat a k))))
    n/nat-shift-left (if (zero? a)
                       (e/nat-lit 0)
                       (let [k (count-arg b "Nat.shiftLeft")]
                         (when (> (+ (nat-bytes a) (quot k 8) 1) nat-max-bytes)
                           (throw (kernel-error :nat-too-large
                                                "the kernel refused a `Nat` numeral because its size exceeds the maximum")))
                         (e/nat-lit (*' a (pow-nat 2 k)))))
    n/nat-shift-right (if (>= b (bit-length a))
                        (e/nat-lit 0)
                        (e/nat-lit (quot a (pow-nat 2 (long b)))))
    nil))

(defn nat-lit->constructor
  "Lean's nat_lit_to_constructor."
  [k]
  (if (zero? k) nat-zero-const (e/app nat-succ-const (e/nat-lit (dec k)))))

(defn nat-lit-ext
  "The value of a literal or of the constant Nat.zero, else nil."
  [x]
  (cond (e/nat-lit? x) (e/lit-value x)
        (const0? x n/nat-zero) 0
        :else nil))

(declare whnf whnf-core*)

(defn reduce-nat
  "Lean's reduce_nat: Nat.succ and the binary primitives on literals (after
  whnf of the operands, left first).  nil when e is not such an application."
  [tc x]
  (when (e/app? x)
    (let [f (e/app-fn x)]
      (if-not (e/app? f)
        (when (const0? f n/nat-succ)
          (when-let [v (nat-lit-ext (whnf tc (e/app-arg x)))]
            (let [v (inc' v)]
              (check-nat-size! v)
              (check-fuel! tc)
              (e/nat-lit v))))
        (let [op (e/app-fn f)]
          (when (and (e/const? op) (empty? (e/const-levels op)) (nat-binops (e/const-name op)))
            (when-let [a (nat-lit-ext (whnf tc (e/app-arg f)))]
              (when-let [b (nat-lit-ext (whnf tc (e/app-arg x)))]
                (check-fuel! tc)
                (nat-binop (e/const-name op) a b)))))))))

;; --- string literals ---------------------------------------------------------------

(defn string-lit->constructor
  "Lean's string_lit_to_constructor: String.ofList [Char.ofNat c1, ...] over
  the code points."
  [x]
  (let [char-t (e/const n/char-name [])
        nil-e (e/app (e/const n/list-nil [l/zero]) char-t)
        cons-e (e/app (e/const n/list-cons [l/zero]) char-t)
        of-nat (e/const n/char-of-nat [])
        ^String s (e/lit-value x)
        cps (loop [i 0, out []]
              (if (< i (count s))
                (let [cp (.codePointAt s (int i))]
                  ;; Chez strings are code-point indexed: one step per character
                  (recur (inc i) (conj out cp)))
                out))]
    (e/app (e/const n/string-of-list [])
           (reduce (fn [acc cp] (e/app (e/app cons-e (e/app of-nat (e/nat-lit cp))) acc))
                   nil-e
                   (rseq cps)))))

;; --- iota and quotients ----------------------------------------------------------

(defn- major-idx ^long [rec]
  (+ (:num-params rec) (:num-motives rec) (:num-minors rec) (:num-indices rec)))

(defn major-induct
  "Lean's recursor_val::get_major_induct: the inductive of the major premise."
  [rec]
  (loop [t (:type rec), i (major-idx rec)]
    (cond (not (e/pi? t)) nil
          (pos? i) (recur (e/binder-body t) (dec i))
          :else (let [h (e/get-app-fn (e/binder-type t))]
                  (when (e/const? h) (e/const-name h))))))

(defn non-rec-structure?
  "Lean's is_non_rec_structure: an unknown name is an error."
  [env nm]
  (let [ci (env/lookup! env nm)]
    (and (= :induct (:kind ci)) (= 1 (count (:ctors ci))) (zero? (:num-indices ci)) (not (:rec? ci)))))

(defn- constructor-app? [tc x]
  (let [f (e/get-app-fn x)]
    (and (e/const? f) (= :ctor (:kind (env/lookup (:env tc) (e/const-name f)))))))

(defn- rec-whnf [tc x cheap-rec? cheap-proj?]
  (if cheap-rec? (whnf-core* tc x cheap-rec? cheap-proj?) (whnf tc x)))

(defn- mk-nullary-cnstr [tc type num-params]
  (let [d (e/get-app-fn type), args (e/get-app-args type)]
    (when (and (e/const? d) (>= (count args) num-params))
      (let [ind (env/lookup (:env tc) (e/const-name d))]
        (when (and (= :induct (:kind ind)) (seq (:ctors ind)))
          (e/mk-apps (e/const (first (:ctors ind)) (e/const-levels d)) (subvec args 0 num-params)))))))

(defn- to-cnstr-when-k
  "Lean's to_cnstr_when_K."
  [tc rec x cheap-rec? cheap-proj?]
  (let [infer (:infer-fn tc)
        app-type (rec-whnf tc (infer tc x) cheap-rec? cheap-proj?)
        I (e/get-app-fn app-type)]
    (if-not (and (e/const? I) (= (e/const-name I) (major-induct rec)))
      x
      (if-let [c (mk-nullary-cnstr tc app-type (:num-params rec))]
        (if ((:def-eq-fn tc) tc app-type (infer tc c)) c x)
        x))))

(defn expand-eta-struct
  "Lean's expand_eta_struct: mk params (e.1) ... (e.n)."
  [tc e-type x]
  (let [I (e/get-app-fn e-type), args (e/get-app-args e-type)
        ind (env/lookup (:env tc) (e/const-name I))]
    (if (empty? (:ctors ind))
      x
      (let [ctor (env/lookup! (:env tc) (first (:ctors ind)))
            r (e/mk-apps (e/const (:name ctor) (e/const-levels I))
                         (subvec args 0 (min (:num-params ctor) (count args))))]
        (reduce (fn [r i] (e/app r (e/proj (e/const-name I) i x))) r (range (:num-fields ctor)))))))

(defn- to-cnstr-when-structure
  "Lean's to_cnstr_when_structure."
  [tc induct x cheap-rec? cheap-proj?]
  (if (or (nil? induct) (not (non-rec-structure? (:env tc) induct)) (constructor-app? tc x))
    x
    (let [t (rec-whnf tc ((:infer-fn tc) tc x) cheap-rec? cheap-proj?)
          I (e/get-app-fn t)]
      (if (or (not (e/const? I)) (not= induct (e/const-name I)) ((:prop-fn tc) tc t))
        x
        (expand-eta-struct tc t x)))))

(defn- inductive-reduce-rec
  "Lean's inductive_reduce_rec."
  [tc x cheap-rec? cheap-proj?]
  (let [rec-fn (e/get-app-fn x)]
    (when (e/const? rec-fn)
      (let [rec (env/lookup (:env tc) (e/const-name rec-fn))]
        (when (= :rec (:kind rec))
          (let [rec-args (e/get-app-args x), midx (major-idx rec)]
            (when (< midx (count rec-args))
              (let [major (nth rec-args midx)
                    major (if (:k? rec) (to-cnstr-when-k tc rec major cheap-rec? cheap-proj?) major)
                    major (rec-whnf tc major cheap-rec? cheap-proj?)
                    major (cond (e/nat-lit? major) (nat-lit->constructor (e/lit-value major))
                                (e/str-lit? major) (rec-whnf tc (string-lit->constructor major) cheap-rec? cheap-proj?)
                                :else (to-cnstr-when-structure tc (major-induct rec) major cheap-rec? cheap-proj?))
                    ctor (e/get-app-fn major)]
                (when (e/const? ctor)
                  (when-let [rule (first (filter #(= (:ctor %) (e/const-name ctor)) (:rules rec)))]
                    (let [major-args (e/get-app-args major)
                          nfields (:nfields rule)
                          rec-levels (e/const-levels rec-fn)]
                      (when (and (<= nfields (count major-args))
                                 (= (count rec-levels) (count (:level-params rec))))
                        (let [rhs (if (empty? rec-levels)
                                    (:rhs rule)
                                    ;; the rule comes from this checker's (fixed) environment by the
                                    ;; recursor's name, and rec-fn carries the levels: the key fixes the value
                                    (let [^HashMap c (:rec-rhs-cache tc), k [rec-fn (:ctor rule)]]
                                      (or (.get c k)
                                          (let [v (e/instantiate-lparams (:rhs rule) (level-subst (:level-params rec) rec-levels))]
                                            (.put c k v) v))))
                              rhs (e/mk-apps rhs (subvec rec-args 0 (+ (:num-params rec) (:num-motives rec) (:num-minors rec))))
                              ;; nested inductives: the constructor's parameters need not be the recursor's
                              rhs (e/mk-apps rhs (subvec major-args (- (count major-args) nfields)))]
                          (e/mk-apps rhs (subvec rec-args (inc midx))))))))))))))))

(defn- quot-reduce-rec
  "Lean's quot_reduce_rec: Quot.lift (major 5) / Quot.ind (major 4) on Quot.mk _ _ a."
  [tc x]
  (let [f (e/get-app-fn x), args (e/get-app-args x)
        mk-pos (cond (= n/quot-lift (e/const-name f)) 5
                     (= n/quot-ind (e/const-name f)) 4)]
    (when (and mk-pos (> (count args) mk-pos))
      (let [mk (whnf tc (nth args mk-pos)), mk-fn (e/get-app-fn mk), mk-args (e/get-app-args mk)]
        (when (and (e/const? mk-fn) (= n/quot-mk (e/const-name mk-fn)) (= 3 (count mk-args)))
          (e/mk-apps (e/app (nth args 3) (nth mk-args 2)) (subvec args (inc mk-pos))))))))

(defn- reduce-recursor [tc x cheap-rec? cheap-proj?]
  (let [f (e/get-app-fn x)]
    (or (when (and (e/const? f)
                   (let [nm (e/const-name f)] (or (= n/quot-lift nm) (= n/quot-ind nm)))
                   (env/quot-enabled? (:env tc)))
          (quot-reduce-rec tc x))
        (inductive-reduce-rec tc x cheap-rec? cheap-proj?))))

;; --- projections ---------------------------------------------------------------------

(defn proj-field
  "Field idx of a constructor application with args, or nil past the last."
  [ctor args idx]
  (when (and (>= idx 0) (< idx (- (count args) (:num-params ctor))))
    (nth args (+ (:num-params ctor) idx))))

(defn reduce-proj-core
  "Lean's reduce_proj_core: field idx of a constructor of structure sname
  (a string literal expanded first); nil when c is no such application."
  [tc c sname idx]
  (let [c (if (e/str-lit? c) (whnf tc (string-lit->constructor c)) c)
        mk (e/get-app-fn c)]
    (when (e/const? mk)
      (let [ci (env/lookup! (:env tc) (e/const-name mk))]
        (when (and (= :ctor (:kind ci)) (= sname (:induct ci)))
          (proj-field ci (e/get-app-args c) idx))))))

(defn- reduce-proj [tc x cheap-rec? cheap-proj?]
  (when (<= 0 (e/proj-idx x) 0xFFFFFFFF)
    (let [c (if cheap-proj?
              (whnf-core* tc (e/proj-struct x) cheap-rec? cheap-proj?)
              (whnf tc (e/proj-struct x)))]
      (reduce-proj-core tc c (e/proj-struct-name x) (e/proj-idx x)))))

;; --- delta ---------------------------------------------------------------------------

(defn delta-info
  "Lean's is_delta: the declaration of e's head constant when it has a value
  and is applied to its universe arity, else nil."
  [tc x]
  (let [h (e/get-app-fn x)]
    (when (e/const? h)
      (let [ci (env/lookup (:env tc) (e/const-name h))]
        (when (and ci (has-value? ci) (= (count (:level-params ci)) (count (e/const-levels h))))
          ci)))))

(defn- unfold-definition-core [tc c]
  (when-let [d (delta-info tc c)]
    (let [us (e/const-levels c)]
      (if (empty? us)
        (:value d)
        (let [cache (:unfold-cache tc)]
          (or (em-get cache (known tc c))
              (let [r (share tc (e/instantiate-lparams (:value d) (level-subst (:level-params d) us)))]
                (em-put! cache (share tc c) r)
                r)))))))

(defn unfold-definition
  "Lean's unfold_definition: e with its delta head unfolded, else nil."
  [tc x]
  (if (e/app? x)
    (when-let [f (unfold-definition-core tc (e/get-app-fn x))]
      (e/mk-apps f (e/get-app-args x)))
    (unfold-definition-core tc x)))

;; --- whnf_core -----------------------------------------------------------------------

(defn whnf-core*
  "Lean's whnf_core with its cheap flags: no delta.  The cache is read under
  any flags and written only without them."
  [tc x cheap-rec? cheap-proj?]
  (let [t (e/tag x)]
    (cond
      (case (int t) (0 1 2 4 5 7 8) true false) x
      (== t e/MDATA) (do (check-fuel! tc) (recur tc (e/mdata-expr x) cheap-rec? cheap-proj?))
      (and (== t e/FVAR) (not (let-fvar? tc x))) x
      :else
      (let [cache (:whnf-core-cache tc)]
        (or (em-get cache (known tc x))
            (if (== t e/FVAR)
              (do (check-fuel! tc)
                  (whnf-core* tc (:value (lctx-decl tc (e/fvar-id x))) cheap-rec? cheap-proj?))
              (let [r (case (int t)
                        10 (if-let [p (reduce-proj tc x cheap-rec? cheap-proj?)]
                             (do (check-fuel! tc) (whnf-core* tc p cheap-rec? cheap-proj?))
                             x)
                        3 (let [f0 (e/get-app-fn x)
                                f (whnf-core* tc f0 cheap-rec? cheap-proj?)]
                            (cond
                              (e/lam? f)
                              (do (check-fuel! tc)
                                  (let [args (e/get-app-args x)
                                        nargs (count args)
                                        [body m] (loop [b f, m 1]
                                                   (if (and (e/lam? (e/binder-body b)) (< m nargs))
                                                     (recur (e/binder-body b) (inc m))
                                                     [(e/binder-body b) m]))]
                                    (whnf-core* tc (e/mk-apps (e/instantiate-rev body (subvec args 0 m))
                                                              (subvec args m))
                                                cheap-rec? cheap-proj?)))
                              (or (identical? f f0) (expr-eq? f f0))
                              (if-let [red (reduce-recursor tc x cheap-rec? cheap-proj?)]
                                (do (check-fuel! tc) (reduced (whnf-core* tc red cheap-rec? cheap-proj?)))
                                (reduced x))
                              :else
                              (do (check-fuel! tc)
                                  (whnf-core* tc (e/mk-apps f (e/get-app-args x)) cheap-rec? cheap-proj?))))
                        6 (do (check-fuel! tc)
                              (whnf-core* tc (e/instantiate1 (e/let-body x) (e/let-value x)) cheap-rec? cheap-proj?))
                        x)]
                ;; a recursor step (or a stuck application) returns uncached, as the Java does
                (if (reduced? r)
                  @r
                  (if (or cheap-rec? cheap-proj?)
                    r
                    (let [r (share tc r)] (em-put! cache (share tc x) r) r))))))))))

(defn whnf-core
  ([tc x] (whnf-core* tc x false false))
  ([tc x cheap-rec? cheap-proj?] (whnf-core* tc x cheap-rec? cheap-proj?)))

;; --- whnf ----------------------------------------------------------------------------

(defn whnf
  "Lean's whnf: whnf_core, Nat literal reduction, delta, repeated."
  [tc x]
  (let [t (e/tag x)]
    (cond
      (case (int t) (0 1 5 7 8) true false) x
      (== t e/MDATA) (recur tc (e/mdata-expr x))
      (and (== t e/FVAR) (not (let-fvar? tc x))) x
      :else
      (let [cache (:whnf-cache tc)]
        (or (em-get cache (known tc x))
            (loop [y x]
              (let [y1 (whnf-core tc y)]
                (if-let [v (reduce-nat tc y1)]
                  (let [v (share tc v)] (em-put! cache (share tc x) v) v)
                  (if-let [nxt (unfold-definition tc y1)]
                    (do (check-fuel! tc) (recur nxt))
                    (let [y1 (share tc y1)] (em-put! cache (share tc x) y1) y1))))))))))
