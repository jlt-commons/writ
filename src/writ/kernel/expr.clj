(ns writ.kernel.expr
  "Terms of the Calculus of Inductive Constructions, as Lean's kernel has
  them: bound variables (de Bruijn indices), sorts, constants, application,
  lambda, pi, let, literals, metadata, projections, free variables and
  metavariables.  Metavariables (MVAR, and universe metavariables in
  writ.kernel.level) exist for the meta layer (writ.lean.meta) to build
  terms with holes; the kernel refuses any declaration that holds one, as
  Lean's check_no_metavar_no_fvar does.

  Each node carries, computed once when built, its hash, the range of its
  loose bound variables, and whether it holds a free variable, a universe
  parameter, a metavariable of either kind or an expression metavariable,
  so a traversal skips what it cannot change.

  Substitution -- lifting, instantiation, abstraction, lowering -- is one
  traversal, Lean's replace_rec_fn, cached by node identity at each binder
  depth, so a term shared many times over is walked once.

  Ported from Ansatz's kernel (src-java/ansatz/kernel/Expr.java and the
  substitution statics of Reducer.java, Apache 2.0), itself a
  reimplementation of Lean 4's kernel (Apache 2.0, Microsoft
  Corporation).  See NOTICE."
  (:refer-clojure :exclude [replace sort])
  (:require [writ.kernel.level :as l]
            [writ.kernel.name :as n])
  (:import [java.util IdentityHashMap]))

(set! *warn-on-reflection* true)

(def ^:const BVAR 0)
(def ^:const SORT 1)
(def ^:const CONST 2)
(def ^:const APP 3)
(def ^:const LAM 4)
(def ^:const PI 5)
(def ^:const LET 6)
(def ^:const NAT 7)
(def ^:const STR 8)
(def ^:const MDATA 9)
(def ^:const PROJ 10)
(def ^:const FVAR 11)
(def ^:const MVAR 12)

;; o0..o3 by tag:
;;   SORT level | CONST name levels | APP fn arg | LAM/PI name type body info
;;   LET name type value body | NAT BigInt | STR string | MDATA data expr
;;   PROJ struct-name struct (index in lval) | BVAR, FVAR, MVAR: index/id in lval
(declare equal?)

(deftype Expr [^long tag ^long hash ^long range ^long flags o0 o1 o2 o3]
  Object
  (equals [this o]
    (or (identical? this o)
        (and (instance? Expr o) (equal? this o true))))
  (hashCode [_] hash)
  (toString [_]
    (case tag
      0 (str "#" o2)
      1 (str "(Sort " o0 ")")
      2 (str o0 (when (seq o1) (str ".{" (clojure.string/join "," o1) "}")))
      3 (str "(" o0 " " o1 ")")
      4 (str "(fun (" o0 " : " o1 ") => " o2 ")")
      5 (str "((" o0 " : " o1 ") -> " o2 ")")
      6 (str "(let " o0 " : " o1 " := " o2 "; " o3 ")")
      7 (str o0)
      8 (pr-str o0)
      9 (str o1)
      10 (str o1 "." o2)
      11 (str "_fv" o2)
      12 (str "?m" o2))))

;; flags: 1 has a free variable, 2 has a universe parameter, 4 a non-dependent let,
;; 8 has a metavariable (expression or universe: Lean's hasMVar), 16 has an
;; expression metavariable (hasExprMVar).  A parent inherits every bit but 4.
(def ^:const INHERITED 27)

(defn tag ^long [^Expr e] (.-tag e))
(defn hash-of ^long [^Expr e] (.-hash e))
(defn loose-range ^long [^Expr e] (.-range e))
(defn has-fvar? [^Expr e] (odd? (.-flags e)))
(defn has-lparam? [^Expr e] (not (zero? (bit-and (.-flags e) 2))))
(defn has-mvar? [^Expr e] (not (zero? (bit-and (.-flags e) 8))))
(defn has-expr-mvar? [^Expr e] (not (zero? (bit-and (.-flags e) 16))))
(defn o0 [^Expr e] (.-o0 e))
(defn o1 [^Expr e] (.-o1 e))
(defn o2 [^Expr e] (.-o2 e))
(defn o3 [^Expr e] (.-o3 e))
(defn lval ^long [^Expr e] (if (== 6 (.-tag e)) (if (zero? (bit-and (.-flags e) 4)) 0 1) (.-o2 e)))

(defn bvar? [e] (== BVAR (tag e)))
(defn sort? [e] (== SORT (tag e)))
(defn const? [e] (== CONST (tag e)))
(defn app? [e] (== APP (tag e)))
(defn lam? [e] (== LAM (tag e)))
(defn pi? [e] (== PI (tag e)))
(defn let? [e] (== LET (tag e)))
(defn fvar? [e] (== FVAR (tag e)))
(defn proj? [e] (== PROJ (tag e)))
(defn mdata? [e] (== MDATA (tag e)))
(defn nat-lit? [e] (== NAT (tag e)))
(defn str-lit? [e] (== STR (tag e)))
(defn mvar? [e] (== MVAR (tag e)))

;; accessors by role
(defn bvar-idx ^long [e] (lval e))
(defn fvar-id ^long [e] (lval e))
(defn mvar-id ^long [e] (lval e))
(defn sort-level [e] (o0 e))
(defn const-name [e] (o0 e))
(defn const-levels [e] (o1 e))
(defn app-fn [e] (o0 e))
(defn app-arg [e] (o1 e))
(defn binder-name [e] (o0 e))
(defn binder-type [e] (o1 e))
(defn binder-body [e] (o2 e))
(defn binder-info [e] (o3 e))
(defn let-type [e] (o1 e))
(defn let-value [e] (o2 e))
(defn let-body [e] (o3 e))
(defn let-nondep? [e] (not (zero? (lval e))))
(defn lit-value [e] (o0 e))
(defn mdata-expr [e] (o1 e))
(defn proj-struct-name [e] (o0 e))
(defn proj-idx ^long [e] (lval e))
(defn proj-struct [e] (o1 e))

(defn- mix ^long [^long a ^long b] (bit-and (+ (* a 31) b) 0xFFFFFFFF))

(defn bvar [^long i]
  (when (neg? i) (throw (ex-info "a bound variable index is negative" {:index i})))
  (Expr. BVAR (mix (hash i) BVAR) (inc i) 0 nil nil i nil))

(defn sort [level]
  (Expr. SORT (mix (hash level) SORT) 0
         (+ (if (l/has-param? level) 2 0) (if (l/has-mvar? level) 8 0))
         level nil nil nil))

(defn const [nm levels]
  (let [levels (vec levels)]
    (Expr. CONST (mix (mix (hash nm) (hash levels)) CONST) 0
           (+ (if (some l/has-param? levels) 2 0) (if (some l/has-mvar? levels) 8 0))
           nm levels nil nil)))

(defn app [^Expr f ^Expr a]
  (Expr. APP (bit-and (+ (* (+ (* (.-hash f) 31) (.-hash a)) 31) APP) 0xFFFFFFFF)
         (let [r (.-range f), s (.-range a)] (if (< r s) s r))
         (bit-or (.-flags f) (.-flags a))
         f a nil nil))

(defn- binder-nm [x]
  (cond (instance? writ.kernel.name.Name x) x
        (nil? x) n/anonymous
        (string? x) (n/mk-str n/anonymous x)
        :else (throw (ex-info "a binder name must be a Name or a string" {:name x}))))

(defn- binder [t nm ^Expr ty ^Expr body info]
  (Expr. t (mix (mix (.-hash ty) (.-hash body)) t)
         (max (.-range ty) (max 0 (dec (.-range body))))
         (bit-and (bit-or (.-flags ty) (.-flags body)) INHERITED)
         (binder-nm nm) ty body (or info :default)))

(defn lam [nm ty body info] (binder LAM nm ty body info))
(defn pi [nm ty body info] (binder PI nm ty body info))

(defn let-expr
  ([nm ty v body] (let-expr nm ty v body false))
  ([nm ^Expr ty ^Expr v ^Expr body nondep?]
   (Expr. LET (mix (mix (mix (.-hash ty) (.-hash v)) (.-hash body)) LET)
          (max (.-range ty) (max (.-range v) (max 0 (dec (.-range body)))))
          (+ (bit-and (bit-or (.-flags ty) (bit-or (.-flags v) (.-flags body))) INHERITED) (if nondep? 4 0))
          (binder-nm nm) ty v body)))

(defn nat-lit
  "A Nat literal; negative values cannot be a Nat, and are refused."
  [k]
  (let [k (bigint k)]
    (when (neg? k) (throw (ex-info "a Nat literal must be non-negative" {:value k})))
    (Expr. NAT (mix (hash k) NAT) 0 0 k nil nil nil)))

(defn str-lit [^String s] (Expr. STR (mix (hash s) STR) 0 0 s nil nil nil))

(defn mdata [data ^Expr e]
  (Expr. MDATA (mix (.-hash e) MDATA) (.-range e) (bit-and (.-flags e) INHERITED) data e nil nil))

(defn proj [nm ^long i ^Expr s]
  (when (neg? i) (throw (ex-info "a projection index is negative" {:index i})))
  (Expr. PROJ (mix (bit-and (+ (* (hash nm) 31) (* (hash i) 17) (.-hash s)) 0xFFFFFFFF) PROJ)
         (.-range s) (bit-and (.-flags s) INHERITED) nm s i nil))

(defn fvar [^long id] (Expr. FVAR (mix (hash id) FVAR) 0 1 nil nil id nil))

(defn mvar
  "The expression metavariable with id id: a hole of the meta layer, never
  admitted by the kernel."
  [^long id]
  (Expr. MVAR (mix (hash id) MVAR) 0 24 nil nil id nil))

(defn equal?
  "Structural equality.  With binders? true it is Expr.equals: every field,
  binder names and binder info included.  With binders? false it is Lean's
  expr_eq_fn without binder info: binder names and binder info do not
  matter (mdata, let non-dependence, projection indices still do).  Pairs
  of composite nodes are memoised once the comparison grows, so shared DAGs
  are walked once per pair rather than once per path."
  [^Expr a ^Expr b binders?]
  (cond
    (identical? a b) true
    (not (and (== (.-hash a) (.-hash b)) (== (.-tag a) (.-tag b)) (== (.-flags a) (.-flags b)))) false
    ;; leaves without allocating the walk's state
    (or (== (.-tag a) BVAR) (== (.-tag a) FVAR) (== (.-tag a) MVAR)) (== (long (.-o2 a)) (long (.-o2 b)))
    (or (== (.-tag a) SORT) (== (.-tag a) NAT) (== (.-tag a) STR)) (= (.-o0 a) (.-o0 b))
    (== (.-tag a) CONST) (and (= (.-o0 a) (.-o0 b)) (= (.-o1 a) (.-o1 b)))
    :else
    (let [memo (volatile! nil), composites (volatile! 0)]
      (letfn [(seen? [x y]
                (when (> (long (vswap! composites inc)) 64)
                  (let [^IdentityHashMap m (or @memo (vreset! memo (IdentityHashMap.)))
                        ^IdentityHashMap inner (or (.get m x) (let [i (IdentityHashMap.)] (.put m x i) i))]
                    (if (.containsKey inner y) true (do (.put inner y true) false)))))
              (go [^Expr x ^Expr y]
                (or (identical? x y)
                    (and (== (.-hash x) (.-hash y))
                         (== (.-tag x) (.-tag y))
                         (== (.-flags x) (.-flags y))
                         (case (int (.-tag x))
                           (0 11 12) (== (long (.-o2 x)) (long (.-o2 y)))
                           (1 7 8) (= (.-o0 x) (.-o0 y))
                           2 (and (= (.-o0 x) (.-o0 y)) (= (.-o1 x) (.-o1 y)))
                           (or (seen? x y)
                               (case (int (.-tag x))
                                 3 (and (go (.-o1 x) (.-o1 y)) (go (.-o0 x) (.-o0 y)))
                                 (4 5) (and (or (not binders?)
                                                (and (= (.-o0 x) (.-o0 y)) (= (.-o3 x) (.-o3 y))))
                                            (go (.-o1 x) (.-o1 y))
                                            (go (.-o2 x) (.-o2 y)))
                                 6 (and (or (not binders?) (= (.-o0 x) (.-o0 y)))
                                        (go (.-o1 x) (.-o1 y))
                                        (go (.-o2 x) (.-o2 y))
                                        (go (.-o3 x) (.-o3 y)))
                                 9 (and (= (.-o0 x) (.-o0 y)) (go (.-o1 x) (.-o1 y)))
                                 10 (and (== (long (.-o2 x)) (long (.-o2 y)))
                                         (= (.-o0 x) (.-o0 y))
                                         (go (.-o1 x) (.-o1 y)))))))))]
        (go a b)))))

;; --- rebuilding with new children, the node itself when nothing changed ------

(defn update-app [e f a]
  (if (and (identical? f (app-fn e)) (identical? a (app-arg e))) e (app f a)))

(defn update-binder [e ty body]
  (if (and (identical? ty (binder-type e)) (identical? body (binder-body e)))
    e
    (binder (tag e) (binder-name e) ty body (binder-info e))))

(defn update-let [e ty v body]
  (if (and (identical? ty (let-type e)) (identical? v (let-value e)) (identical? body (let-body e)))
    e
    (let-expr (binder-name e) ty v body (let-nondep? e))))

(defn update-mdata [e x] (if (identical? x (mdata-expr e)) e (mdata (o0 e) x)))
(defn update-proj [e s] (if (identical? s (proj-struct e)) e (proj (proj-struct-name e) (proj-idx e) s)))

;; --- the one traversal -------------------------------------------------------

(defn- depth-cache ^IdentityHashMap [^java.util.ArrayList caches ^long offset]
  (while (<= (.size caches) offset) (.add caches nil))
  (or (.get caches offset)
      (let [c (IdentityHashMap.)] (.set caches offset c) c)))

(defn replace
  "e with each subterm x, at binder depth offset, for which (f x offset)
  gives a value replaced by it.  (skip? x offset) says x holds nothing f
  would replace.  Lean's replace_rec_fn, cached by identity at each depth;
  leaves (f's own answers) are not cached."
  [e skip? f]
  (let [caches (java.util.ArrayList.)]
    (letfn [(go [x ^long offset]
              (if (skip? x offset)
                x
                (or (f x offset)
                    (let [t (tag x)]
                      (if (or (== t 3) (== t 4) (== t 5) (== t 6) (== t 9) (== t 10))
                        (let [c (depth-cache caches offset)]
                          (or (.get c x)
                              (let [r (case (int t)
                                        3 (update-app x (go (app-fn x) offset) (go (app-arg x) offset))
                                        (4 5) (update-binder x (go (binder-type x) offset)
                                                             (go (binder-body x) (inc offset)))
                                        6 (update-let x (go (let-type x) offset) (go (let-value x) offset)
                                                      (go (let-body x) (inc offset)))
                                        9 (update-mdata x (go (mdata-expr x) offset))
                                        10 (update-proj x (go (proj-struct x) offset)))]
                                (.put c x r)
                                r)))
                        x)))))]
      (go e 0))))

(defn- no-loose-at? [x ^long offset] (<= (loose-range x) offset))
(defn- no-fvar? [x _] (not (has-fvar? x)))

(defn lift
  "e with each loose bound variable at or past c raised by d."
  ([e d] (lift e d 0))
  ([e ^long d ^long c]
   (if (or (zero? d) (<= (loose-range e) c))
     e
     (replace e (fn [x o] (no-loose-at? x (+ c o)))
              (fn [x ^long o] (when (bvar? x)
                                (let [i (bvar-idx x)] (if (>= i (+ c o)) (bvar (+ i d)) x))))))))

(defn instantiate-rev
  "e with loose variables 0..n-1 replaced by subst (a vector), in
  application order: the last element replaces #0.  Lean's
  instantiate_rev; the rest of the loose variables drop by n."
  [e subst]
  (let [n (count subst)]
    (if (or (zero? n) (zero? (loose-range e)))
      e
      (let [caches (java.util.ArrayList.)]
        (letfn [(go [x ^long o]
                  (if (<= (loose-range x) o)
                    x
                    (let [t (tag x)]
                      (if (== t 0)
                        (let [i (bvar-idx x)]
                          (cond (< i o) x
                                (< (- i o) n) (lift (nth subst (- n 1 (- i o))) o)
                                :else (bvar (- i n))))
                        (let [c (depth-cache caches o)]
                          (or (.get c x)
                              (let [r (case (int t)
                                        3 (update-app x (go (app-fn x) o) (go (app-arg x) o))
                                        (4 5) (update-binder x (go (binder-type x) o) (go (binder-body x) (inc o)))
                                        6 (update-let x (go (let-type x) o) (go (let-value x) o) (go (let-body x) (inc o)))
                                        9 (update-mdata x (go (mdata-expr x) o))
                                        10 (update-proj x (go (proj-struct x) o))
                                        x)]
                                (.put c x r)
                                r)))))))]
          (go e 0))))))

(defn instantiate
  "e with loose variables 0..n-1 replaced by subst, #0 by the first."
  [e subst]
  (instantiate-rev e (vec (rseq (vec subst)))))

(defn instantiate1 [e v] (if (zero? (loose-range e)) e (instantiate-rev e [v])))

(defn abstract-fvars
  "e with the free variables of ids (a vector) made loose bound variables,
  the last of them #0.  Lean's abstract."
  [e ids]
  (let [n (count ids)
        at (into {} (map-indexed (fn [i id] [id i])) ids)]
    (if (or (zero? n) (not (has-fvar? e)))
      e
      (replace e no-fvar?
               (fn [x ^long o]
                 (when (fvar? x)
                   (if-let [i (get at (fvar-id x))] (bvar (+ o (- n i 1))) x)))))))

(defn abstract1 [e id] (abstract-fvars e [id]))

(defn lower-loose-bvars
  "e with each loose bound variable at or past s lowered by d."
  [e ^long s ^long d]
  (if (<= (loose-range e) s)
    e
    (replace e (fn [x o] (no-loose-at? x (+ s o)))
             (fn [x ^long o] (when (bvar? x)
                               (let [i (bvar-idx x)] (if (>= i (+ s o)) (bvar (- i d)) x)))))))

(defn has-loose-bvar?
  "Does e hold loose bound variable i?"
  [e ^long i]
  (let [found (volatile! false)]
    (replace e (fn [x o] (or @found (<= (loose-range x) (+ i o))))
             (fn [x ^long o] (when (and (bvar? x) (== (bvar-idx x) (+ i o))) (vreset! found true)) nil))
    @found))

(defn instantiate-lparams
  "e with each universe parameter in subst ({name level}) replaced."
  [e subst]
  (if (or (empty? subst) (not (has-lparam? e)))
    e
    (replace e (fn [x _] (not (has-lparam? x)))
             (fn [x _]
               (case (int (tag x))
                 1 (sort (l/instantiate (sort-level x) subst))
                 2 (const (const-name x) (mapv #(l/instantiate % subst) (const-levels x)))
                 nil)))))

;; --- applications --------------------------------------------------------------

(defn get-app-fn [e] (if (app? e) (recur (app-fn e)) e))

(defn get-app-args
  "The arguments e applies its head to, in order."
  [e]
  (loop [e e, args ()] (if (app? e) (recur (app-fn e) (conj args (app-arg e))) (vec args))))

(defn get-app-num-args ^long [e] (loop [e e, k 0] (if (app? e) (recur (app-fn e) (inc k)) k)))

(defn mk-apps [f args] (reduce app f args))

(defn const-app? [e nm] (let [h (get-app-fn e)] (and (const? h) (= nm (const-name h)))))

(defn cheap-beta-reduce
  "Lean's cheap_beta_reduce: (fun x => b) a ... when b is closed or a bound
  variable, without a full substitution."
  [e]
  (if-not (app? e)
    e
    (let [f (get-app-fn e), args (get-app-args e), nargs (count args)]
      (if-not (lam? f)
        e
        (let [[body i] (loop [b f, i 0] (if (and (lam? b) (< i nargs)) (recur (binder-body b) (inc i)) [b i]))
              rest-args (subvec args i)]
          (cond
            (zero? (loose-range body)) (mk-apps body rest-args)
            (and (bvar? body) (< (bvar-idx body) i))
            (mk-apps (nth args (- i 1 (bvar-idx body))) rest-args)
            :else e))))))

(def prop (sort l/zero))
