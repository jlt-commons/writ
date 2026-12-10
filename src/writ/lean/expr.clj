(ns writ.lean.expr
  "The expression API the meta layer is written against: Ansatz's
  ansatz.kernel.expr names (keyword tags, lam-*/forall-* accessors,
  sort'/const'/forall', instantiate in application order) over
  writ.kernel.expr, so code ported from Ansatz reads as it did there.

  Nothing here is trusted: these are views and constructors of kernel
  terms, and every term the meta layer builds is checked again by the
  kernel before it is admitted.

  Ported from Ansatz's src/ansatz/kernel/expr.clj (Apache 2.0).  See
  NOTICE."
  (:refer-clojure :exclude [forall])
  (:require [clojure.string :as str]
            [writ.kernel.expr :as k]
            [writ.lean.level :as lvl]))

(def ^:private tag-kws
  [:bvar :sort :const :app :lam :forall :let :lit-nat :lit-str :mdata :proj :fvar :mvar])

(defn tag [e] (nth tag-kws (k/tag e)))

;; --- constructors ------------------------------------------------------------------

(defn bvar [idx] (k/bvar (long idx)))
(defn sort' [level] (k/sort level))
(defn const' [nm levels] (k/const nm levels))
(defn app [f a] (k/app f a))
(defn lam [nm ty body info] (k/lam nm ty body (or info :default)))
(defn forall' [nm ty body info] (k/pi nm ty body (or info :default)))
(def forall forall')
(defn let'
  ([nm ty v body] (k/let-expr nm ty v body false))
  ([nm ty v body nondep] (k/let-expr nm ty v body (boolean nondep))))
(defn update-let [e ty v body] (k/update-let e ty v body))
(defn let-nondep? [e] (and (k/let? e) (k/let-nondep? e)))
(defn lit-nat [n] (k/nat-lit n))
(defn lit-str [s] (k/str-lit s))
(defn mdata [data e] (k/mdata data e))
(defn proj [type-name idx struct]
  (when-not (and (integer? idx) (<= 0 idx Long/MAX_VALUE))
    (throw (ex-info (str "a projection index must be a non-negative integer, got " idx) {:idx idx})))
  (k/proj type-name (long idx) struct))
(defn fvar [id] (k/fvar (long id)))
(defn mvar [id] (k/mvar (long id)))

;; --- flags -------------------------------------------------------------------------

(defn bvar-range ^long [e] (k/loose-range e))
(defn has-fvar-flag [e] (k/has-fvar? e))
(defn has-level-param-flag [e] (k/has-lparam? e))
(defn has-mvar? "Lean's Expr.hasMVar: an expression or universe metavariable occurs." [e] (k/has-mvar? e))
(defn has-expr-mvar? "Lean's Expr.hasExprMVar." [e] (k/has-expr-mvar? e))

;; --- predicates and accessors --------------------------------------------------------

(defn bvar? [e] (k/bvar? e))
(defn sort? [e] (k/sort? e))
(defn const? [e] (k/const? e))
(defn app? [e] (k/app? e))
(defn lam? [e] (k/lam? e))
(defn forall? [e] (k/pi? e))
(defn let? [e] (k/let? e))
(defn lit-nat? [e] (k/nat-lit? e))
(defn lit-str? [e] (k/str-lit? e))
(defn mdata? [e] (k/mdata? e))
(defn proj? [e] (k/proj? e))
(defn fvar? [e] (k/fvar? e))
(defn mvar? [e] (k/mvar? e))

;; Ansatz's Expr read a node's long field as 0 on a node without one, and code ported from it
;; asks a node of any kind (an index argument that is not a free variable, say); the kernel's
;; Expr keeps these ids in a field other nodes use for a child, so the kind is checked here.
(defn bvar-idx ^long [e] (if (k/bvar? e) (k/bvar-idx e) 0))
(defn mvar-id ^long [e] (if (k/mvar? e) (k/mvar-id e) 0))
(defn fvar-id ^long [e] (if (k/fvar? e) (k/fvar-id e) 0))
(defn sort-level [e] (k/sort-level e))
(defn const-name [e] (k/const-name e))
(defn const-levels [e] (k/const-levels e))
(defn app-fn [e] (k/app-fn e))
(defn app-arg [e] (k/app-arg e))
(defn lam-name [e] (k/binder-name e))
(defn lam-type [e] (k/binder-type e))
(defn lam-body [e] (k/binder-body e))
(defn lam-info [e] (k/binder-info e))
(defn forall-name [e] (k/binder-name e))
(defn forall-type [e] (k/binder-type e))
(defn forall-body [e] (k/binder-body e))
(defn forall-info [e] (k/binder-info e))
(defn let-name [e] (k/binder-name e))
(defn let-type [e] (k/let-type e))
(defn let-value [e] (k/let-value e))
(defn let-body [e] (k/let-body e))
(defn lit-nat-val [e] (k/lit-value e))
(defn lit-str-val [e] (k/lit-value e))
(defn mdata-data [e] (k/o0 e))
(defn mdata-expr [e] (k/mdata-expr e))
(defn proj-type-name [e] (k/proj-struct-name e))
(defn proj-idx ^long [e] (if (k/proj? e) (k/proj-idx e) 0))
(defn proj-struct [e] (k/proj-struct e))

;; --- convenience constructors ------------------------------------------------------

(defn app* [f & args] (reduce k/app f args))
(defn arrow [a b] (forall' nil a b :default))
(defn lam-default [nm ty body] (lam nm ty body :default))
(defn forall-default [nm ty body] (forall' nm ty body :default))

(defn uses-const?
  "Does root mention the constant named n?  Shared subterms are visited once."
  [root n]
  (let [seen (java.util.IdentityHashMap.)]
    (letfn [(go [x]
              (and (not (.containsKey seen x))
                   (do (.put seen x true)
                       (case (k/tag x)
                         2 (= n (k/const-name x))
                         3 (or (go (k/app-fn x)) (go (k/app-arg x)))
                         (4 5) (or (go (k/binder-type x)) (go (k/binder-body x)))
                         6 (or (go (k/let-type x)) (go (k/let-value x)) (go (k/let-body x)))
                         9 (go (k/mdata-expr x))
                         10 (go (k/proj-struct x))
                         false))))]
      (go root))))

;; --- de Bruijn operations -----------------------------------------------------------

(defn has-loose-bvars?
  "Does e hold a loose bound variable at or past depth?"
  ([e] (pos? (k/loose-range e)))
  ([e depth] (> (k/loose-range e) depth)))

(defn lift [e d c] (k/lift e d c))

(defn mk-arrows
  "hyp-types -> ... -> conclusion, each lifted past the arrows before it."
  [hyp-types conclusion]
  (let [n (count hyp-types)
        concl (if (zero? n) conclusion (lift conclusion n 0))]
    (loop [i (dec n) result concl]
      (if (neg? i)
        result
        (let [hyp (nth hyp-types i)]
          (recur (dec i) (arrow (if (zero? i) hyp (lift hyp i 0)) result)))))))

(defn instantiate1 [e v] (k/instantiate1 e v))

(defn instantiate
  "e with loose variables replaced by vals in application order (the last
  of them replaces #0): Lean's instantiate_rev."
  [e vals]
  (k/instantiate-rev e (vec vals)))

(defn abstract1 [e fv-id] (k/abstract1 e (long fv-id)))

(defn abstract-many
  "e with the free variables fv-ids (outermost first) made loose bound
  variables, the last of them #0."
  [e fv-ids]
  (k/abstract-fvars e (mapv long fv-ids)))

(defn instantiate-level-params [e subst] (k/instantiate-lparams e subst))

;; --- applications ------------------------------------------------------------------

(defn get-app-fn [e] (k/get-app-fn e))
(defn get-app-args [e] (k/get-app-args e))
(defn get-app-fn-args [e] [(k/get-app-fn e) (k/get-app-args e)])

;; --- display -------------------------------------------------------------------------

(defn ->string
  "A human-readable rendering, for messages; not meant to be read back."
  ([e] (->string e 0))
  ([e depth]
   (if (> depth 20)
     "..."
     (let [d (inc depth)]
       (case (tag e)
         :bvar (str "#" (bvar-idx e))
         :sort (str "(Sort " (lvl/->string (sort-level e)) ")")
         :const (let [ls (const-levels e)]
                  (if (seq ls) (str (const-name e) ".{" (str/join ", " (map lvl/->string ls)) "}") (str (const-name e))))
         :app (let [[h args] (get-app-fn-args e)]
                (str "(" (->string h d) " " (str/join " " (map #(->string % d) args)) ")"))
         :lam (str "(fun : " (->string (lam-type e) d) " => " (->string (lam-body e) d) ")")
         :forall (str "(forall : " (->string (forall-type e) d) ", " (->string (forall-body e) d) ")")
         :let (str "(let : " (->string (let-type e) d) " := " (->string (let-value e) d)
                   " in " (->string (let-body e) d) ")")
         :lit-nat (str (lit-nat-val e))
         :lit-str (pr-str (lit-str-val e))
         :mdata (->string (mdata-expr e) d)
         :proj (str (proj-type-name e) "." (proj-idx e) "(" (->string (proj-struct e) d) ")")
         :fvar (str "?fv" (fvar-id e))
         :mvar (str "?mv" (mvar-id e)))))))

(defn size
  "The number of nodes of e as a tree."
  ^long [e]
  (case (tag e)
    (:bvar :sort :const :lit-nat :lit-str :fvar :mvar) 1
    :app (+ 1 (size (app-fn e)) (size (app-arg e)))
    (:lam :forall) (+ 1 (size (k/binder-type e)) (size (k/binder-body e)))
    :let (+ 1 (size (let-type e)) (size (let-value e)) (size (let-body e)))
    :mdata (+ 1 (size (mdata-expr e)))
    :proj (+ 1 (size (proj-struct e)))))
