(ns writ.lean.surface.native
  "Which Init types never run as nil or false: the type predicate the Clojure surface mode
   of the elaborator reads to decide whether Clojure's truthiness test on an Option is
   Lean's none test (if-let, when-let, (or o d)).

   Ansatz keeps this in its codegen (ansatz.codegen.native), next to the runtime
   representations it is derived from. writ has no codegen, so only the predicate and the
   facts it reads come over: the runtime builtin structures (by name), Option's native
   representation, and Lean's hasTrivialStructure? (Compiler/LCNF/Irrelevant.lean,
   v4.33.1). A field is irrelevant when it is a proof or a type former, decided here with
   the meta layer's type checker in place of Ansatz's codegen type classifier.

   Ported from Ansatz's src/ansatz/codegen/native.clj (Apache 2.0). See NOTICE."
  (:require [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.reduce :as red]
            [writ.lean.surface.ingest :refer [structure-registry]]
            [writ.lean.tc :as tc]))

(def native-structures
  "Lean's runtime builtin types (Compiler/LCNF/Util.lean builtinRuntimeTypes) that are
   structures, by name. Other structures follow `trivial-structure-field`."
  #{"ByteArray" "String" "Array" "UInt8" "UInt16" "UInt32" "UInt64" "USize"})

(def native-inductives
  "Inductives with several constructors whose runtime representation is not the generic
   one. Option runs as Clojure passes an optional value: none is nil."
  #{"Option"})

(defn native-inductive
  "Is `type-name` a multi-constructor inductive with a native representation?"
  [type-name]
  (contains? native-inductives type-name))

(defn- irrelevant-type?
  "Lean's isProp ∨ isTypeFormerType for the type `t` in the local context of `st`."
  [st t]
  (or (let [r (loop [x (tc/cached-whnf st t)]
                (if (e/forall? x)
                  (recur (tc/cached-whnf st (e/forall-body x)))
                  x))]
        (e/sort? r))
      (let [s (tc/cached-whnf st (tc/infer-type st t))]
        (and (e/sort? s) (lvl/level-zero? (e/sort-level s))))))

(defn- compute-trivial-field [env ind]
  ;; Lean Compiler/LCNF/Irrelevant.lean computeHasTrivialStructure? (v4.33.1): not unsafe,
  ;; not recursive, one constructor, exactly one field that is neither a proof nor a type
  ;; (getRelevantCtorFields? with isProp ∨ isTypeFormerType).
  (when (and (not (env/unsafe-ci? ind)) (not (:rec? ind)) (= 1 (count (:ctors ind)))
             ;; a proposition's values are erased already (Lean: ctorType.isErased)
             (not (let [r (loop [t (:type ind)] (if (e/forall? t) (recur (e/forall-body t)) t))]
                    (and (e/sort? r) (lvl/level-zero? (e/sort-level r))))))
    (let [ctor (env/lookup env (first (:ctors ind)))
          relevant (loop [t (:type ctor) i 0 st (tc/mk-tc-state env) acc []]
                     (if (e/forall? t)
                       (let [id (+ 7700000 i)
                             dom (e/forall-type t)
                             acc (if (< i (:num-params ctor))
                                   acc
                                   (conj acc (not (try (irrelevant-type? st dom)
                                                       (catch Exception _ false)))))]
                         (recur (e/instantiate1 (e/forall-body t) (e/fvar id)) (inc i)
                                (update st :lctx red/lctx-add-local id (str "x" i) dom)
                                acc))
                       acc))]
      (when (= 1 (count (filter true? relevant)))
        (first (keep-indexed (fn [i r] (when r i)) relevant))))))

(defn trivial-structure-field
  "Lean hasTrivialStructure?: the index of the only relevant field of a one-constructor,
   non-recursive inductive, which is then represented by that field alone. Excludes types
   whose representation was chosen explicitly: the runtime builtin structures and
   registered records (`a/structure`)."
  [env ind-name]
  (when-not (or (contains? native-structures ind-name) (contains? @structure-registry ind-name))
    (when-let [ind (env/lookup env (name/from-string ind-name))]
      (when (and (env/induct? ind) (= 1 (count (:ctors ind))))
        (compute-trivial-field env ind)))))

;; ── values that never run as nil or false ────────────────────────────────────────────────────

(def ^:private truthy-scalars
  "Init types whose runtime values are Clojure numbers, strings or code points."
  #{"Nat" "Int" "Float" "String" "Char"})

(defn- ctor-field-type
  "The type of field `i` of the one constructor of `ind`, at the parameters `params`; nil when
   it depends on an earlier field."
  [env ind params i]
  (let [ctor (env/lookup env (first (:ctors ind)))]
    (when (= (count params) (:num-params ctor))
      (let [t (reduce (fn [t p] (if (e/forall? t) (e/instantiate1 (e/forall-body t) p) t))
                      (:type ctor) params)
            t (nth (iterate #(when (and % (e/forall? %)) (e/forall-body %)) t) i)]
        (when (and t (e/forall? t) (not (e/has-loose-bvars? (e/forall-type t))))
          (e/forall-type t))))))

(defn runs-truthy?
  "Does every value of the type `ty` run as a Clojure value that is neither nil nor false?
   Then `some x` of it runs as x itself, so Clojure's truthiness test on an `Option ty` is
   Lean's `none` test (the nil checks `if-let`, `when-let` and `(or o d)` rely on it).

   A closed, syntactic rule on the head of `ty` after `whnf`: Nat, Int, Float, String and Char;
   the runtime builtin structures (Array, ByteArray, UIntN); a trivial structure when its one
   relevant field's type qualifies (it runs as that field); any other inductive whose every
   constructor has fields (a record or a vector). Everything else is refused: a constructor
   without fields can run as nil (`none`, the empty list, `Unit`, a `Bool` is false), and a
   type variable can be any of them."
  [env whnf ty]
  (let [ty (whnf ty)
        [h as] (e/get-app-fn-args ty)
        hn (when (e/const? h) (name/->string (e/const-name h)))]
    (boolean
     (when hn
       (cond
         (contains? truthy-scalars hn) true
         (contains? native-structures hn) true
         (native-inductive hn) false
         :else
         (when-let [ind (env/lookup env (name/from-string hn))]
           (when (and (env/induct? ind) (pos? (count (:ctors ind))))
             (if-let [i (trivial-structure-field env hn)]
               (when-let [ft (ctor-field-type env ind (vec as) i)]
                 (runs-truthy? env whnf ft))
               (every? (fn [c] (pos? (:num-fields (env/lookup env c))))
                       (:ctors ind))))))))))
