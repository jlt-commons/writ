(ns writ.lean.reduce
  "The meta layer's reducer and local context: whnf with metavariables
  (a metavariable is a stuck leaf), beta, delta, iota, zeta, projections,
  Nat literals and quotients, following Lean 4's type_checker.cpp and
  Meta/WHNF.lean (toCtorWhenStructure).  Not trusted: the kernel's own
  reducer is writ.kernel.reduce, and every term built here is checked
  again by the kernel.

  A local context is a sorted map from fvar id to {:tag :local|:let-decl
  :id :name :type [:value]}; ids are allocated in increasing order, so the
  map's order is declaration order, as in Lean's LocalContext.

  Ported from Ansatz's src/ansatz/kernel/reduce.clj (Apache 2.0).  See
  NOTICE."
  (:require [writ.kernel.name :as kn]
            [writ.kernel.reduce :as kr]
            [writ.lean.config :as config]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]))

;; --- local context ---------------------------------------------------------------------

(defn ordered-lctx
  "lctx as a map sorted by id, ascending (declaration order).  A sorted map
  with another comparator is re-sorted."
  [lctx]
  (if (and (sorted? lctx)
           (identical? (.comparator lctx) (.comparator (sorted-map))))
    lctx
    (into (sorted-map) lctx)))

(defn lctx-decls [lctx] (seq (ordered-lctx lctx)))

(defn find-from-user-name?
  "Lean's LocalContext.findFromUserName?: the newest accessible
  declaration with that user name."
  [lctx user-name]
  (let [user-name (name/binder user-name)]
    (some (fn [[id decl]]
            (when (and (not (:inaccessible decl)) (= user-name (:name decl)))
              (assoc decl :id id)))
          (rseq (ordered-lctx lctx)))))

(defn with-user-names
  "lctx with every declaration's :name a Name."
  [lctx]
  (if (every? (fn [[_ d]] (instance? writ.kernel.name.Name (:name d))) lctx)
    lctx
    (reduce-kv (fn [m id d] (assoc m id (update d :name name/binder))) lctx lctx)))

(defn user-name-key
  "Lean Name equality includes macro scopes, not only the printed base name."
  [decl]
  [(:name decl) (when (:inaccessible decl) (or (:user-name-scope decl) (:id decl)))])

(defn preserve-user-name
  "Lean's introNP keeps the original complete user name across reintroduction."
  [decl original]
  (cond-> (assoc (dissoc decl :user-name-scope)
                 :name (:name original) :inaccessible (boolean (:inaccessible original)))
    (:inaccessible original) (assoc :user-name-scope (second (user-name-key original)))))

(defn empty-lctx [] (sorted-map))

(defn lctx-add-local
  "lctx with the assumption id : type, named user-name."
  [lctx id user-name type]
  (assoc (ordered-lctx lctx) id {:tag :local :id id :name (name/binder user-name) :type type}))

(defn lctx-add-let
  "lctx with the let-binding id : type := value."
  [lctx id user-name type value]
  (assoc (ordered-lctx lctx) id {:tag :let-decl :id id :name (name/binder user-name) :type type :value value}))

(defn lctx-lookup [lctx id] (get lctx id))

;; --- Nat literals ----------------------------------------------------------------------

(defn- make-level-subst [param-names levels] (into {} (map vector param-names levels)))

(def ^:private nat-binop-names
  #{kn/nat-add kn/nat-sub kn/nat-mul kn/nat-div kn/nat-mod kn/nat-pow kn/nat-gcd kn/nat-beq
    kn/nat-ble kn/nat-land kn/nat-lor kn/nat-xor kn/nat-shift-left kn/nat-shift-right})

(defn- nat-lit->constructor [k] (kr/nat-lit->constructor k))

(defn- nat-const?
  "x is the constant n with no universe arguments: Lean's reduce_nat
  compares complete constants."
  [x n]
  (and (e/const? x) (= n (e/const-name x)) (empty? (e/const-levels x))))

(defn- nat-succ-lit [x] (kr/nat-binop kn/nat-add (e/lit-nat-val x) 1))

(defn- reduce-nat-binop [op a b]
  (when (and (e/lit-nat? a) (e/lit-nat? b))
    (kr/nat-binop op (e/lit-nat-val a) (e/lit-nat-val b))))

(defn- whnf-to-nat
  "x as a literal, following Nat.succ chains, or nil."
  [whnf-fn x]
  (let [x' (whnf-fn x)]
    (cond (e/lit-nat? x') x'
          (and (e/app? x') (nat-const? (e/app-fn x') kn/nat-succ))
          (when-let [inner (whnf-to-nat whnf-fn (e/app-arg x'))] (nat-succ-lit inner))
          (nat-const? x' kn/nat-zero) (e/lit-nat 0)
          :else nil)))

(defn try-reduce-nat
  "A primitive Nat operation on two arguments that reduce to literals,
  reduced; else nil."
  [head args whnf-fn]
  (when (and (e/const? head) (empty? (e/const-levels head)) (= 2 (count args)))
    (let [op (e/const-name head)]
      (when (nat-binop-names op)
        ;; reduce_bin_nat_op: the right operand is normalised only once the left is a literal
        (when-let [a (whnf-to-nat whnf-fn (first args))]
          (when-let [b (whnf-to-nat whnf-fn (second args))]
            (reduce-nat-binop op a b)))))))

;; --- iota --------------------------------------------------------------------------------

(defn- mk-nullary-cnstr
  "For K-recursors: the nullary constructor from the major premise's type."
  [env major-type num-params]
  (let [[type-head type-args] (e/get-app-fn-args major-type)]
    (when (and (e/const? type-head) (>= (count type-args) num-params))
      (let [ind-ci (env/lookup env (e/const-name type-head))]
        (when (and ind-ci (env/induct? ind-ci) (= 1 (count (:ctors ind-ci))))
          (let [ctor-name (first (:ctors ind-ci))
                ctor-ci (env/lookup env ctor-name)]
            (when (and ctor-ci (env/ctor? ctor-ci) (zero? (:num-fields ctor-ci)))
              (reduce e/app (e/const' ctor-name (e/const-levels type-head))
                      (subvec (vec type-args) 0 num-params)))))))))

(defn- use-eta-struct
  "Lean 4.33.1 Meta/Basic.lean useEtaStruct."
  [env induct-name opts]
  (case (:eta-struct opts :all)
    :none false
    :not-classes (not (or (contains? (env/get-extension env :classes #{}) (str induct-name))
                          (contains? (env/get-extension env :instances {}) induct-name)))
    :all true))

(defn- to-ctor-when-structure
  "Lean 4.33.1 Meta/WHNF.lean toCtorWhenStructure."
  [env rec-ci major whnf-fn infer-fn opts]
  (if-not (and infer-fn whnf-fn)
    major
    (let [major-idx (+ (:num-params rec-ci) (:num-motives rec-ci) (:num-minors rec-ci) (:num-indices rec-ci))
          domain (loop [ty (:type rec-ci) n major-idx]
                   (when (e/forall? ty)
                     (if (zero? n) (e/forall-type ty) (recur (e/forall-body ty) (dec n)))))
          ind-head (when domain (e/get-app-fn domain))
          ind-name (when (and ind-head (e/const? ind-head)) (e/const-name ind-head))
          ind-ci (when ind-name (env/lookup env ind-name))
          head (e/get-app-fn major)
          head-ci (when (e/const? head) (env/lookup env (e/const-name head)))]
      (if-not (and ind-ci (env/induct? ind-ci) (= 1 (count (:ctors ind-ci)))
                   (zero? (:num-indices ind-ci)) (not (:rec? ind-ci))
                   (use-eta-struct env ind-name opts)
                   (not (and head-ci (env/ctor? head-ci))))
        major
        (let [major-type (whnf-fn env (infer-fn major))
              [type-head params] (e/get-app-fn-args major-type)]
          (if-not (and (e/const? type-head) (= ind-name (e/const-name type-head)))
            major
            (let [sort (whnf-fn env (infer-fn major-type))]
              (when-not (e/sort? sort)
                (throw (ex-info "Type expected during structure eta reduction"
                                {:kind :type-error :expr major-type :type sort})))
              (if (= lvl/zero (e/sort-level sort))
                major
                (let [ctor-name (first (:ctors ind-ci))
                      ctor-ci (env/lookup! env ctor-name)]
                  (reduce e/app (e/const' ctor-name (e/const-levels type-head))
                          (concat (take (:num-params ctor-ci) params)
                                  (map #(e/proj ind-name % major) (range (:num-fields ctor-ci))))))))))))))

(defn- find-rule [rules cn] (some #(when (= cn (:ctor %)) %) rules))

(defn- str-lit->ctor
  "x, or when it is a string literal its constructor application (Lean's Expr.toCtorIfLit,
  the kernel's string_lit_to_constructor), put in whnf by whnf-fn when given."
  [env x whnf-fn]
  (if (e/lit-str? x)
    (let [c (kr/string-lit->constructor x)] (if whnf-fn (whnf-fn env c) c))
    x))

(defn- try-reduce-recursor
  "Iota: a recursor applied to a constructor, reduced; else nil."
  [env head args whnf-fn infer-fn is-def-eq-fn opts]
  (when (e/const? head)
    (when-let [ci (env/lookup env (e/const-name head))]
      (when (env/recursor? ci)
        (let [num-params (:num-params ci), num-motives (:num-motives ci)
              num-minors (:num-minors ci), num-indices (:num-indices ci)
              rules (:rules ci), is-k (:k? ci)
              expected-args (+ num-params num-motives num-minors num-indices 1)]
          (when (>= (count args) expected-args)
            (let [args (vec args)
                  major-idx (+ num-params num-motives num-minors num-indices)
                  major (if whnf-fn (whnf-fn env (nth args major-idx)) (nth args major-idx))
                  ;; Lean's toCtorIfLit: a string literal is `String.ofList` of its characters
                  major (str-lit->ctor env major whnf-fn)
                  major (to-ctor-when-structure env ci major whnf-fn infer-fn opts)
                  extra-args (subvec args (inc major-idx))
                  [ctor-head ctor-args] (e/get-app-fn-args major)
                  ctor-head (if (e/lit-nat? major)
                              (e/get-app-fn (nat-lit->constructor (e/lit-nat-val major)))
                              ctor-head)
                  direct-rule (when (e/const? ctor-head) (find-rule rules (e/const-name ctor-head)))
                  [major ctor-head ctor-args]
                  (if (and is-k (not direct-rule) infer-fn is-def-eq-fn)
                    (try
                      (let [major-type (whnf-fn env (infer-fn major))
                            new-cnstr (mk-nullary-cnstr env major-type num-params)]
                        (if (and new-cnstr (is-def-eq-fn major-type (infer-fn new-cnstr)))
                          (let [[ch ca] (e/get-app-fn-args new-cnstr)] [new-cnstr ch ca])
                          [major ctor-head ctor-args]))
                      (catch Exception _ [major ctor-head ctor-args]))
                    [major ctor-head ctor-args])]
              (when (e/const? ctor-head)
                (let [ctor-name (e/const-name ctor-head)
                      rule (or direct-rule (find-rule rules ctor-name))]
                  ;; inductive_reduce_rec: the recursor's universe arity must match
                  (when (and rule (= (count (:level-params ci)) (count (e/const-levels head))))
                    (let [rhs (if (empty? (e/const-levels head))
                                (:rhs rule)
                                (env/memo env ::rule-rhs [head ctor-name]
                                          #(e/instantiate-level-params
                                            (:rhs rule)
                                            (make-level-subst (vec (:level-params ci)) (e/const-levels head)))))
                          params (subvec args 0 num-params)
                          motives (subvec args num-params (+ num-params num-motives))
                          minors (subvec args (+ num-params num-motives) (+ num-params num-motives num-minors))
                          actual-ctor-args (if (e/lit-nat? major)
                                             (e/get-app-args (nat-lit->constructor (e/lit-nat-val major)))
                                             (let [ci-ctor (env/lookup env ctor-name)
                                                   np (if ci-ctor (:num-params ci-ctor) num-params)]
                                               (subvec (vec ctor-args) np)))
                          result (reduce e/app rhs (concat params motives minors actual-ctor-args))]
                      (reduce e/app result extra-args))))))))))))

;; --- quotients and projections ----------------------------------------------------------

(defn- try-reduce-quot
  "Lean's quot_reduce_rec: Quot.lift's major is argument 5 of 6, Quot.ind's
  argument 4 of 5; the function is argument 3.  The major must reduce to
  Quot.mk applied to exactly three arguments."
  [env head args whnf-fn]
  (when (and (e/const? head) (env/quot-enabled? env))
    (let [nm (e/const-name head)
          mk-pos (cond (= nm kn/quot-lift) 5 (= nm kn/quot-ind) 4)]
      (when (and mk-pos (> (count args) mk-pos))
        (let [mk (whnf-fn env (nth args mk-pos))
              [mk-head mk-args] (e/get-app-fn-args mk)]
          (when (and (e/const? mk-head) (= kn/quot-mk (e/const-name mk-head)) (= 3 (count mk-args)))
            (reduce e/app (e/app (nth args 3) (nth mk-args 2)) (subvec (vec args) (inc mk-pos)))))))))

(defn- try-reduce-proj
  "A projection of a constructor of its own structure, reduced; else nil."
  [env x whnf-fn]
  (when (and (e/proj? x) (<= 0 (e/proj-idx x) 0xffffffff))
    (let [struct (str-lit->ctor env (whnf-fn env (e/proj-struct x)) whnf-fn)
          [head args] (e/get-app-fn-args struct)]
      (when (e/const? head)
        ;; reduce_proj_core: an unknown head constant is an error
        (let [ci (env/lookup! env (e/const-name head))]
          (when (and (env/ctor? ci) (= (:induct ci) (e/proj-type-name x)))
            (let [field-start (:num-params ci), i (e/proj-idx x)]
              (when (and (<= 0 i) (< i (- (count args) field-start)))
                (nth args (+ field-start i))))))))))

;; --- delta ---------------------------------------------------------------------------------

(defn try-unfold-def
  "head's definition with its universes instantiated, or nil.  As the
  kernel's is_delta, a constant with the wrong number of universes is not
  unfolded."
  [env head]
  (when (e/const? head)
    (when-let [ci (env/lookup env (e/const-name head))]
      (when-let [value (when (= (count (:level-params ci)) (count (e/const-levels head)))
                         (env/get-value ci))]
        (if (empty? (e/const-levels head))
          value
          ;; the kernel's unfold cache (writ.kernel.reduce/unfold-definition-core), kept per env
          (env/memo env ::unfold head
                    #(e/instantiate-level-params value (make-level-subst (vec (:level-params ci))
                                                                         (e/const-levels head)))))))))

;; --- whnf ------------------------------------------------------------------------------------

(declare whnf)

(def ^:dynamic *whnf-fuel*
  "nil, or an atom of the reduction steps left; running out throws."
  nil)

(def ^:dynamic ^:private *whnf-depth* nil)

(defn- beta-rev
  "f applied to args (a vector) with as many leading lambdas as there are args instantiated in one
   pass, Lean's Expr.betaRev; an instantiate per argument walks the body once for each."
  [f args]
  (let [nargs (count args)]
    (loop [b f n 0]
      (if (and (e/lam? b) (< n nargs))
        (recur (e/lam-body b) (inc n))
        (reduce e/app (e/instantiate b (subvec args 0 n)) (subvec args n))))))

(defn- check-fuel!
  "A step of reduction: a heartbeat (config/check-system!, which polls the deadline), and one
  of *whnf-fuel* when it is bound."
  []
  (config/check-system!)
  (when *whnf-fuel*
    (when (neg? (swap! *whnf-fuel* dec))
      (throw (ex-info "WHNF reduction fuel exhausted" {:cause :fuel-exhausted})))))

(defn- whnf-core
  "x in weak head normal form without delta."
  [env x lctx opts]
  (case (e/tag x)
    (:bvar :sort :lam :forall :lit-nat :lit-str :mvar) x
    :fvar (if-let [decl (when lctx (lctx-lookup lctx (e/fvar-id x)))]
            (if-let [v (:value decl)] (do (check-fuel!) (recur env v lctx opts)) x)
            x)
    :const (if (nat-const? x kn/nat-zero) (e/lit-nat 0) x)
    :mdata (do (check-fuel!) (recur env (e/mdata-expr x) lctx opts))
    :let (do (check-fuel!) (recur env (e/instantiate1 (e/let-body x) (e/let-value x)) lctx opts))
    ;; the structure is reduced by whnf, or by (:proj-whnf-fn opts), the meta layer's whnf at a
    ;; restricted transparency (Lean's whnfCore reduces it at the current transparency)
    :proj (if-let [r (try-reduce-proj env x (or (:proj-whnf-fn opts) (fn [env y] (whnf env y lctx opts))))]
            (recur env r lctx opts)
            x)
    :app (let [[head args] (e/get-app-fn-args x)
               head' (whnf-core env head lctx opts)]
           (if (e/lam? head')
             (do (check-fuel!)
                 (recur env (beta-rev head' args) lctx opts))
             (if-let [reduced (or (try-reduce-recursor env head' args nil nil nil opts)
                                  (try-reduce-quot env head' args
                                                   (or (:proj-whnf-fn opts) (fn [env y] (whnf env y lctx opts)))))]
               (do (check-fuel!) (recur env reduced lctx opts))
               (if (and (nat-const? head' kn/nat-succ) (= 1 (count args)))
                 (let [arg (first args)]
                   (if (e/lit-nat? arg)
                     (nat-succ-lit arg)
                     (let [arg' (whnf-core env arg lctx opts)]
                       (cond (e/lit-nat? arg') (nat-succ-lit arg')
                             (= head head') x
                             :else (reduce e/app head' args)))))
                 (if (= head head') x (reduce e/app head' args))))))))

(defn whnf-no-delta
  "x in weak head normal form without unfolding constants: beta, let,
  let-bound fvars, projections, iota, Nat.succ folding, Nat.zero to 0."
  ([env x] (whnf-no-delta env x nil))
  ([env x lctx] (whnf-no-delta env x lctx nil))
  ([env x lctx opts] (whnf-core env x lctx opts)))

(defn unfold-head-once
  "One step of Lean's lazyDeltaReduction: whnf-core, unfold the head
  constant once (or the constant head of a stuck projection's structure),
  whnf-core again.  nil when there is nothing to unfold."
  ([env x] (unfold-head-once env x nil nil))
  ([env x lctx opts]
   (let [x' (whnf-core env x lctx opts)
         [head args] (e/get-app-fn-args x')]
     (cond
       (e/const? head)
       (when-let [body (try-unfold-def env head)]
         (whnf-core env (reduce e/app body args) lctx opts))
       (e/proj? head)
       (let [[sh sargs] (e/get-app-fn-args (e/proj-struct head))]
         (when (e/const? sh)
           (when-let [body (try-unfold-def env sh)]
             (let [struct' (whnf-core env (reduce e/app body sargs) lctx opts)]
               (whnf-core env (reduce e/app (e/proj (e/proj-type-name head) (e/proj-idx head) struct') args)
                          lctx opts)))))))))

(defn- reducible-head? [env x]
  (let [head (e/get-app-fn x)]
    (and (e/const? head)
         (when-let [ci (env/lookup env (e/const-name head))]
           (= :abbrev (env/get-reducibility-hints ci))))))

(defn- unfold-accessor-to-proj
  "x's chain of reducible accessor wrappers unfolded down to a
  projection-headed term, or nil."
  [env x lctx opts]
  (loop [x x fuel 32]
    (cond (neg? fuel) nil
          (e/proj? (e/get-app-fn x)) x
          (reducible-head? env x)
          (let [[head args] (e/get-app-fn-args x)]
            (when-let [body (try-unfold-def env head)]
              (recur (whnf-core env (reduce e/app body args) lctx opts) (dec fuel))))
          :else nil)))

(defn whnf-reducible
  "whnf-no-delta, then reducible projection-accessor wrappers unfolded to
  their projection (Ansatz's slice of Lean's reducible transparency, for
  discrimination-tree keys)."
  ([env x] (whnf-reducible env x nil nil))
  ([env x lctx] (whnf-reducible env x lctx nil))
  ([env x lctx opts]
   (let [x' (whnf-core env x lctx opts)]
     (or (when (reducible-head? env x') (unfold-accessor-to-proj env x' lctx opts)) x'))))

(defn- beta-head [x]
  (loop [x x fuel 128]
    (let [[head args] (e/get-app-fn-args x)]
      (if (and (pos? fuel) (e/lam? head) (seq args))
        (recur (beta-rev head args) (dec fuel))
        x))))

(defn accessor->stuck-proj
  "For discrimination-tree keys: x's reducible accessor chain unfolded by
  beta only (the structure is not reduced) down to a projection-headed
  term, or nil."
  [env x]
  (loop [x x fuel 32]
    (cond (neg? fuel) nil
          (e/proj? (e/get-app-fn x)) x
          (reducible-head? env x)
          (when-let [body (try-unfold-def env (e/get-app-fn x))]
            (recur (beta-head (apply e/app* body (e/get-app-args x))) (dec fuel)))
          :else nil)))

(defn- whnf* [env x lctx opts]
  (let [infer-fn (:infer-fn opts)
        is-def-eq-fn (:is-def-eq-fn opts)
        whnf-fn (fn [env y] (whnf env y lctx opts))]
    (loop [x (whnf-core env x lctx opts)]
      (let [[head args] (e/get-app-fn-args x)
            nat-result (try-reduce-nat head args #(whnf env % lctx opts))]
        (if nat-result
          (recur (whnf-core env nat-result lctx opts))
          ;; (:can-unfold? opts) restricts delta like Lean's withCanUnfoldPred
          (let [can-unfold? (:can-unfold? opts)
                keep? (:keep-folded? opts)
                unfolded (when (and (or (nil? can-unfold?) (and (e/const? head) (can-unfold? (e/const-name head))))
                                    (not (and keep? (keep? x))))
                           (try-unfold-def env head))]
            (if unfolded
              (do (check-fuel!) (recur (whnf-core env (reduce e/app unfolded args) lctx opts)))
              (if-let [iota (try-reduce-recursor env head args whnf-fn infer-fn is-def-eq-fn opts)]
                (do (check-fuel!) (recur (whnf-core env iota lctx opts)))
                (if (and (nat-const? head kn/nat-succ) (= 1 (count args)))
                  (let [arg (whnf env (first args) lctx opts)]
                    (if (e/lit-nat? arg) (nat-succ-lit arg) x))
                  x)))))))))

(defn whnf
  "x in weak head normal form.  opts: :infer-fn and :is-def-eq-fn (for
  K-like reduction and structure eta), :proj-whnf-fn, :can-unfold? (a
  predicate on constant names restricting delta), :keep-folded? (a predicate on the whole
  application: one it holds of is not unfolded, as writ.lean.clj-model.split keeps a decision
  about a free variable), :eta-struct, :cache (a java.util.HashMap the results are kept in,
  for a caller whose env, locals and opts stay the same: none of the locals may have a value
  that changes)."
  ([env x] (whnf env x nil))
  ([env x lctx] (whnf env x lctx nil))
  ([env x lctx opts]
   (config/check-deadline!)
   (if-let [depth *whnf-depth*]
     (let [d @depth]
       (when (>= d config/*max-whnf-depth*)
         (throw (ex-info "WHNF depth limit exceeded" {:cause :depth-exceeded})))
       (vreset! depth (inc d))
       (try (if-let [^java.util.Map cache (:cache opts)]
              ;; Lean's whnf cache (Meta.Basic whnfCache): a term reduced once in this
              ;; reduction is not reduced again
              (or (.get cache x)
                  (let [r (whnf* env x lctx opts)] (.put cache x r) r))
              (whnf* env x lctx opts))
            (finally (vreset! depth d))))
     (binding [*whnf-depth* (volatile! 0)]
       (whnf env x lctx opts)))))
