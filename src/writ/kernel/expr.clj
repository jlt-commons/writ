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
;; mvar? is set by an expression or a universe metavariable, emvar? by an
;; expression metavariable only (Lean's hasMVar and hasExprMVar).
(deftype Expr [^long tag ^long hash ^long range fvar? lparam? mvar? emvar? o0 o1 o2 o3 ^long lval]
  Object
  (equals [this o]
    (or (identical? this o)
        (and (instance? Expr o)
             (let [^Expr o o]
               (and (== tag (.-tag o)) (== hash (.-hash o)) (== range (.-range o))
                    (case tag
                      (0 11 12) (== lval (.-lval o))
                      (1 7 8) (= o0 (.-o0 o))
                      (2 3 9) (and (= o0 (.-o0 o)) (= o1 (.-o1 o)))
                      (4 5) (and (= o1 (.-o1 o)) (= o2 (.-o2 o)) (= o0 (.-o0 o)) (= o3 (.-o3 o)))
                      6 (and (= o1 (.-o1 o)) (= o2 (.-o2 o)) (= o3 (.-o3 o)) (= o0 (.-o0 o))
                             (== lval (.-lval o)))
                      10 (and (== lval (.-lval o)) (= o0 (.-o0 o)) (= o1 (.-o1 o)))))))))
  (hashCode [_] hash)
  (toString [_]
    (case tag
      0 (str "#" lval)
      1 (str "(Sort " o0 ")")
      2 (str o0 (when (seq o1) (str ".{" (clojure.string/join "," o1) "}")))
      3 (str "(" o0 " " o1 ")")
      4 (str "(fun (" o0 " : " o1 ") => " o2 ")")
      5 (str "((" o0 " : " o1 ") -> " o2 ")")
      6 (str "(let " o0 " : " o1 " := " o2 "; " o3 ")")
      7 (str o0)
      8 (pr-str o0)
      9 (str o1)
      10 (str o1 "." lval)
      11 (str "_fv" lval)
      12 (str "?m" lval))))

(defn tag ^long [^Expr e] (.-tag e))
(defn hash-of ^long [^Expr e] (.-hash e))
(defn loose-range ^long [^Expr e] (.-range e))
(defn has-fvar? [^Expr e] (.-fvar? e))
(defn has-lparam? [^Expr e] (.-lparam? e))
(defn has-mvar? [^Expr e] (.-mvar? e))
(defn has-expr-mvar? [^Expr e] (.-emvar? e))
(defn o0 [^Expr e] (.-o0 e))
(defn o1 [^Expr e] (.-o1 e))
(defn o2 [^Expr e] (.-o2 e))
(defn o3 [^Expr e] (.-o3 e))
(defn lval ^long [^Expr e] (.-lval e))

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

(defn- mix ^long [^long a ^long b] (unchecked-add-int (unchecked-multiply-int a 31) b))

(defn bvar [^long i]
  (when (neg? i) (throw (ex-info "a bound variable index is negative" {:index i})))
  (Expr. BVAR (mix (hash i) BVAR) (inc i) false false false false nil nil nil nil i))

(defn sort [level]
  (Expr. SORT (mix (hash level) SORT) 0 false (l/has-param? level) (l/has-mvar? level) false
         level nil nil nil 0))

(defn const [nm levels]
  (let [levels (vec levels)]
    (Expr. CONST (mix (mix (hash nm) (hash levels)) CONST) 0 false
           (boolean (some l/has-param? levels)) (boolean (some l/has-mvar? levels)) false
           nm levels nil nil 0)))

(defn app [^Expr f ^Expr a]
  (Expr. APP (mix (mix (.-hash f) (.-hash a)) APP)
         (max (.-range f) (.-range a))
         (or (.-fvar? f) (.-fvar? a)) (or (.-lparam? f) (.-lparam? a))
         (or (.-mvar? f) (.-mvar? a)) (or (.-emvar? f) (.-emvar? a))
         f a nil nil 0))

(defn- binder-nm [x]
  (cond (instance? writ.kernel.name.Name x) x
        (nil? x) n/anonymous
        (string? x) (n/mk-str n/anonymous x)
        :else (throw (ex-info "a binder name must be a Name or a string" {:name x}))))

(defn- binder [t nm ^Expr ty ^Expr body info]
  (Expr. t (mix (mix (.-hash ty) (.-hash body)) t)
         (max (.-range ty) (max 0 (dec (.-range body))))
         (or (.-fvar? ty) (.-fvar? body)) (or (.-lparam? ty) (.-lparam? body))
         (or (.-mvar? ty) (.-mvar? body)) (or (.-emvar? ty) (.-emvar? body))
         (binder-nm nm) ty body (or info :default) 0))

(defn lam [nm ty body info] (binder LAM nm ty body info))
(defn pi [nm ty body info] (binder PI nm ty body info))

(defn let-expr
  ([nm ty v body] (let-expr nm ty v body false))
  ([nm ^Expr ty ^Expr v ^Expr body nondep?]
   (Expr. LET (mix (mix (mix (.-hash ty) (.-hash v)) (.-hash body)) LET)
          (max (.-range ty) (max (.-range v) (max 0 (dec (.-range body)))))
          (or (.-fvar? ty) (.-fvar? v) (.-fvar? body))
          (or (.-lparam? ty) (.-lparam? v) (.-lparam? body))
          (or (.-mvar? ty) (.-mvar? v) (.-mvar? body))
          (or (.-emvar? ty) (.-emvar? v) (.-emvar? body))
          (binder-nm nm) ty v body (if nondep? 1 0))))

(defn nat-lit
  "A Nat literal; negative values cannot be a Nat, and are refused."
  [k]
  (let [k (bigint k)]
    (when (neg? k) (throw (ex-info "a Nat literal must be non-negative" {:value k})))
    (Expr. NAT (mix (hash k) NAT) 0 false false false false k nil nil nil 0)))

(defn str-lit [^String s] (Expr. STR (mix (hash s) STR) 0 false false false false s nil nil nil 0))

(defn mdata [data ^Expr e]
  (Expr. MDATA (mix (.-hash e) MDATA) (.-range e) (.-fvar? e) (.-lparam? e) (.-mvar? e) (.-emvar? e)
         data e nil nil 0))

(defn proj [nm ^long i ^Expr s]
  (when (neg? i) (throw (ex-info "a projection index is negative" {:index i})))
  (Expr. PROJ (mix (unchecked-add-int (unchecked-add-int (unchecked-multiply-int (hash nm) 31)
                                                          (unchecked-multiply-int (hash i) 17))
                                       (.-hash s))
                   PROJ)
         (.-range s) (.-fvar? s) (.-lparam? s) (.-mvar? s) (.-emvar? s) nm s nil nil i))

(defn fvar [^long id] (Expr. FVAR (mix (hash id) FVAR) 0 true false false false nil nil nil nil id))

(defn mvar
  "The expression metavariable with id id: a hole of the meta layer, never
  admitted by the kernel."
  [^long id]
  (Expr. MVAR (mix (hash id) MVAR) 0 false false true true nil nil nil nil id))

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

(defn replace
  "e with each subterm x, at binder depth offset, for which (f x offset)
  gives a value replaced by it.  (skip? x offset) says x holds nothing f
  would replace.  Lean's replace_rec_fn, cached by identity at each depth."
  [e skip? f]
  (let [caches (java.util.HashMap.)]
    (letfn [(cache ^IdentityHashMap [offset]
              (or (.get caches offset)
                  (let [c (IdentityHashMap.)] (.put caches offset c) c)))
            (go [x ^long offset]
              (if (skip? x offset)
                x
                (let [c (cache offset)]
                  (or (.get c x)
                      (let [r (or (f x offset)
                                  (case (int (tag x))
                                    3 (update-app x (go (app-fn x) offset) (go (app-arg x) offset))
                                    (4 5) (update-binder x (go (binder-type x) offset)
                                                         (go (binder-body x) (inc offset)))
                                    6 (update-let x (go (let-type x) offset) (go (let-value x) offset)
                                                  (go (let-body x) (inc offset)))
                                    9 (update-mdata x (go (mdata-expr x) offset))
                                    10 (update-proj x (go (proj-struct x) offset))
                                    x))]
                        (.put c x r)
                        r)))))]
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
      (replace e no-loose-at?
               (fn [x ^long o]
                 (when (bvar? x)
                   (let [i (bvar-idx x)]
                     (cond (< i o) x
                           (< (- i o) n) (lift (nth subst (- n 1 (- i o))) o)
                           :else (bvar (- i n))))))))))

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
