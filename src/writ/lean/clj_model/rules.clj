(ns writ.lean.clj-model.rules
  "writ's rewrite rules (writ.prove.rewrite.rules/pattern-rules) as kernel theorems about the
   Clojure model (writ.lean.clj-model).

   A rule `[name lhs rhs]` says: whenever lhs returns a value, rhs returns an `=` value. Its
   theorem says the same of the model: for every instance of its pattern variables,

     ∀ v, ⟦lhs⟧ = some v → Option.map CljMR.norm ⟦rhs⟧ = some (CljMR.norm v)

   `⟦t⟧ : Option CljM.V` is the model of term t: a call is the model op the kernel route's
   translator calls for it (writ.lean.clj-model.translate/core-op-term), so a rule is a
   theorem about the same model source is translated into. `CljMR.norm` forgets the kind of an
   ordered sequential (list, seq, vector all become a list of the same items): `=` does not
   tell them apart, and the rewriter's [:sq E] does not either. Where the model answers
   `none` (no claim) on the left the theorem says nothing, as the model's adequacy is
   one-directional: a rule is proved for every input on which the model answers its left side.

   Pattern variables: ?E ?A ?B ?C are element chains (`CljMR.chain E = true`), ?f a function
   of the model's function sort `CljM.V → Option CljM.V`, any other ?x a value `CljM.V`.
   A left side's [:sq E] matches a sequential of any kind, so the rule is one theorem per kind
   at each such place: a list, an ordered seq, a vector ([:sq E :vector] a vector only,
   [:sq E :seq] a list or a seq). A right side's [:sq E] is an ordered seq (what writ's
   evaluator builds), [:sq E :vector] a vector. [:elems v] is v's elements in a known order
   (`CljM.oelems`).

   A rule the model cannot state is `:unmodelled`, with the reason: a fn value used as a value
   (the model has none), `[:bottom]` (the model's `none` claims nothing, so it cannot say that
   a term throws), or a core fn the model does not cover (`apply`, `abs`). A rule whose every
   theorem the kernel checks is `:proved`; one it does not is `:refused`. Each theorem is
   proved once per session, off the clock (`check-rule!`), and is a kernel theorem: no axiom,
   no sorry, no native_decide. The scripts are found by writ.lean.clj-model.rule-proofs,
   which is not trusted: the kernel checks each proof against the statement made here."
  (:require [clojure.string :as str]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.surface.ingest :as ingest]
            [writ.lean.clj-model :as m :refer [c vm defm]]
            [writ.lean.clj-model.colls]
            [writ.lean.clj-model.rule-proofs :as rp]
            [writ.lean.clj-model.translate :as tr]))

;; ── The statement's definitions ─────────────────────────────────────────────────────────

(def support-forms
  "`CljMR.norm`: an ordered sequential as the list of its items, anything else itself.
   `CljMR.chain`: is a value an element chain (cells ending in vnil)?"
  [(defm 'CljMR.norm '[[v CljM.V]] 'CljM.V
     (vm 'v 'CljM.V 'v {'vlist [['it] (c 'vlist 'it)]
                        'vlseq [['o 'it] (list 'if 'o (c 'vlist 'it) (c 'vlseq 'o 'it))]
                        'vvec [['it] (c 'vlist 'it)]}))
   (defm 'CljMR.chain '[[e CljM.V]] 'Bool
     (vm 'e 'Bool false {'vnil [[] true] 'vcons [['h 't] '(CljMR.chain t)]}))])

(defn- present? [n] (some? (env/lookup (a/env) (name/from-string (str n)))))

(defonce ^:private session-env
  ;; the env the rules are checked in: the session's, when it has the model, else Init's,
  ;; with the model and `support-forms` installed. Private: nothing here is added to the session.
  (atom nil))

(defn in-session
  "f's value, run in the rules' private env (made on first use), off the clock."
  [f]
  (config/off-the-clock
   (fn []
     (locking session-env
       (let [base (or @session-env
                      (let [g @state/lean-env]
                        (if (and g (env/lookup g (name/from-string "CljM.decSym"))) g ::init)))
             e (atom (when-not (= ::init base) base))
             structs (atom @ingest/structure-registry)]
         (binding [state/lean-env e a/ansatz-env e
                   ingest/structure-registry structs a/structure-registry structs
                   a/*verbose* false]
           (when (= ::init base) (a/init!))
           (when-not (present? 'CljMR.chain)
             (m/install-model!)
             (rp/install-simp-set!)
             (m/eval-forms! support-forms)
             (rp/install!))
           (reset! session-env @e)
           ;; what f made (the scripts' lemmas) is kept for the next call
           (let [v (f)] (reset! session-env @e) v)))))))

;; ── Terms → the model ───────────────────────────────────────────────────────────────────

(defn- unmodelled! [why t] (throw (ex-info why {::unmodelled why :term t})))

(defn pvar? [x] (and (symbol? x) (str/starts-with? (name x) "?")))

(defn- elem-var? [v] (contains? #{"?E" "?A" "?B" "?C"} (name v)))
(defn- fn-var? [v] (= "?f" (name v)))

(defn- kname
  "The kernel binder of pattern variable or local `v`."
  [v]
  (symbol (str "r_" (str/replace (name v) #"[^A-Za-z0-9]" "_"))))

(def ^:private ^:dynamic *tr*
  "{:counter atom, :side :lhs|:rhs, :kinds [kind …] for the left side's [:sq E], :at atom}."
  nil)

(defn- fresh [] (symbol (str "rv_" (swap! (:counter *tr*) inc))))

(defn- some-of [x] (list 'Option.some x))
(defn- atom? [t] (and (seq? t) (= 'Option.some (first t)) (or (symbol? (second t)) (not (seq? (second t))))))
(defn- bind [t k]
  (if (atom? t)
    (k (second t))
    (let [x (fresh)] (list 'Option.bind t (list 'fn [x :- 'CljM.V] (k x))))))

(defn- binds [ts k]
  (if (empty? ts) (k [])
      (bind (first ts) (fn [a] (binds (rest ts) (fn [as] (k (cons a as))))))))

(def lhs-kinds
  "A left side's [:sq E] of no stated kind is each of these, [:sq E :seq] the first two."
  [:list :seq :vector])

(defn- sq-ctor [kind e]
  (case kind
    :list (c 'vlist e)
    :seq (c 'vlseq true e)
    :vector (c 'vvec e)))

(declare tr-val)

(defn- tr-elems
  "The model of an element list: `Option CljM.V`, a chain."
  [t env]
  (cond
    (pvar? t) (if (elem-var? t) (some-of (kname t)) (unmodelled! "a value as elements" t))
    :else
    (case (first t)
      :enil (some-of (c 'vnil))
      :econs (bind (tr-val (nth t 1) env) (fn [h] (bind (tr-elems (nth t 2) env) (fn [e] (some-of (c 'vcons h e))))))
      :eapp (bind (tr-elems (nth t 1) env) (fn [x] (bind (tr-elems (nth t 2) env) (fn [y] (some-of (list 'CljM.appendC x y))))))
      :elems (bind (tr-val (nth t 1) env) (fn [v] (list 'CljM.oelems v)))
      (unmodelled! "an element list the model does not read" t))))

(defn- sq-kind-here
  "The kind of the [:sq E k] being translated: on the right side a seq (or a vector), on the
   left the next of the instance's kinds."
  [k]
  (if (= :rhs (:side *tr*))
    (if (= :vector k) :vector :seq)
    (let [i (dec (swap! (:at *tr*) inc))]
      (nth (:kinds *tr*) i))))

(defn- fn-builder
  "A function term as the translator's builder: argument atoms → `Option CljM.V`."
  [f env]
  (cond
    (and (pvar? f) (fn-var? f)) (fn [as] (list* (kname f) as))
    (pvar? f) (unmodelled! "a value called as a function" f)
    :else
    (case (first f)
      :fn (let [[_ ps body] f]
            (when-not (vector? ps) (unmodelled! "a fn literal of unknown params" f))
            (fn [as]
              (when-not (= (count ps) (count as)) (unmodelled! "a fn called with another arity" f))
              (tr-val body (merge env (zipmap ps as)))))
      :cfn (let [g (second f)]
             (fn [as] (or (tr/core-op-term g (mapv (fn [x] {:a x}) as) (:counter *tr*))
                          (unmodelled! (str "a core fn the model does not cover: " g) f))))
      (unmodelled! "a function the model does not read" f))))

(defn- fn-term? [t]
  (or (and (pvar? t) (fn-var? t)) (and (vector? t) (contains? #{:fn :cfn} (first t)))))

(defn- tr-call [g args env]
  (let [spec (get tr/core-ops g)
        _ (when-not spec (unmodelled! (str "a core fn the model does not cover: " g) g))
        fns (set (keys (get-in spec [:hof (count args) :fns])))
        vals (keep-indexed (fn [i x] (when-not (fns i) x)) args)]
    (binds (map #(tr-val % env) vals)
           (fn [atoms]
             (let [atoms (vec atoms)
                   slot (fn [i x] (if (fns i) {:f (fn-builder x env)} nil))
                   ;; atoms in order of the value arguments
                   [ds _] (reduce (fn [[ds j] [i x]]
                                    (if (fns i) [(conj ds (slot i x)) j] [(conj ds {:a (nth atoms j)}) (inc j)]))
                                  [[] 0] (map-indexed vector args))]
               (or (tr/core-op-term g ds (:counter *tr*))
                   (unmodelled! (str "a core fn the model does not cover: " g) g)))))))

(defn- tr-val
  "The model of a value term: `Option CljM.V`."
  [t env]
  (cond
    (pvar? t) (cond (elem-var? t) (unmodelled! "elements as a value" t)
                    (fn-var? t) (unmodelled! "a fn value used as a value (the model has none)" t)
                    :else (some-of (kname t)))
    (symbol? t) (if (contains? env t) (some-of (get env t)) (unmodelled! "an unbound local" t))
    (not (vector? t)) (unmodelled! "not a term" t)
    :else
    (case (first t)
      :nil (some-of (c 'vnil))
      :lit (some-of (tr/literal (second t)))
      :sq (let [[_ e k] t
                kind (sq-kind-here k)]
            (bind (tr-elems e env) (fn [x] (some-of (sq-ctor kind x)))))
      :call (let [[_ g & args] t]
              (when-not (get tr/core-ops g) (unmodelled! (str "a core fn the model does not cover: " g) t))
              (doseq [[i x] (map-indexed vector args)]
                (when (and (fn-term? x) (not (contains? (set (keys (get-in tr/core-ops [g :hof (count args) :fns]))) i)))
                  (unmodelled! "a fn value used as a value (the model has none)" t)))
              (tr-call g (vec args) env))
      :ap (let [[_ f & args] t
                b (fn-builder f env)]
            (binds (map #(tr-val % env) args) (fn [as] (b (vec as)))))
      :if (let [[_ q x y] t]
            (bind (tr-val q env) (fn [r] (list 'if (list 'CljM.truthy r) (tr-val x env) (tr-val y env)))))
      :bottom (unmodelled! "a term that throws: the model's none claims nothing" t)
      (:fn :cfn) (unmodelled! "a fn value used as a value (the model has none)" t)
      (unmodelled! (str "a term the model does not read: " (first t)) t))))

;; ── Statements ──────────────────────────────────────────────────────────────────────────

(defn- pvars [pat] (distinct (filter pvar? (tree-seq vector? seq pat))))

(defn- lhs-sq-kinds
  "The kinds each left-side [:sq …] stands for, in the order tr-val meets them."
  [lhs]
  (let [ks (atom [])]
    (letfn [(walk [t] (when (vector? t)
                        (when (= :sq (first t))
                          (swap! ks conj (case (nth t 2 nil) :vector [:vector] :seq [:list :seq] lhs-kinds)))
                        (doseq [x (rest t)] (walk x))))]
      (walk lhs))
    @ks))

(defn- elems-term? [t]
  (or (and (pvar? t) (elem-var? t)) (and (vector? t) (contains? #{:enil :econs :eapp :elems} (first t)))))

(defn- cartesian [xss]
  (reduce (fn [acc xs] (for [a acc x xs] (conj a x))) [[]] xss))

(defn- binder-type [v]
  (cond (elem-var? v) 'CljM.V
        (fn-var? v) '(=> CljM.V (Option CljM.V))
        :else 'CljM.V))

(defn statements
  "The theorems of rule `[nm lhs rhs]`: [{:name :params :stmt :kinds}], or {:unmodelled why}."
  [[nm lhs rhs]]
  (try
    (let [vs (pvars lhs)
          counter (atom 0)]
      (vec
       (for [kinds (cartesian (lhs-sq-kinds lhs))]
         (let [tr-side (if (elems-term? lhs) tr-elems tr-val)
               l (binding [*tr* {:counter counter :side :lhs :kinds kinds :at (atom 0)}] (tr-side lhs {}))
               r (binding [*tr* {:counter counter :side :rhs}] (tr-side rhs {}))
               params (vec (concat
                            (mapcat (fn [v] [(kname v) :- (binder-type v)]) vs)
                            (mapcat (fn [v] [(symbol (str "h" (kname v))) :- (list '= 'Bool (list 'CljMR.chain (kname v)) 'true)])
                                    (filter elem-var? vs))
                            ['rres :- 'CljM.V 'hl :- (list '= '(Option CljM.V) l '(Option.some rres))]))]
           {:vars (mapv (fn [v] [(kname v) (cond (elem-var? v) :elems (fn-var? v) :fn :else :value)]) vs)
            :name (symbol (str "CljMR." (str/replace (name nm) #"[^A-Za-z0-9]" "_")
                               (when (seq kinds) (str "." (str/join "_" (map name kinds))))))
            :kinds kinds
            :params params
            ;; an element list is a chain: its own cells, no kind to forget
            :stmt (if (elems-term? lhs)
                    (list '= '(Option CljM.V) r '(Option.some rres))
                    (list '= '(Option CljM.V) (list 'Option.map 'CljMR.norm r) '(Option.some (CljMR.norm rres))))}))))
    (catch clojure.lang.ExceptionInfo e
      (if-let [why (::unmodelled (ex-data e))]
        {:unmodelled why}
        (throw e)))))

;; ── Checking a rule ─────────────────────────────────────────────────────────────────────

(def allowed-axioms
  "The axioms a rule's theorem may rest on: Lean's standard three."
  #{"propext" "Quot.sound" "Classical.choice"})

(defn- shared-declaration?
  "Is ci a declaration every rule's check shares (Init, the model, its lemmas), not a rule's
   theorem (CljMR.*)?"
  [ci]
  (not (str/starts-with? (name/->string (:name ci)) "CljMR.")))

(defn- kernel-proves?
  "Does the kernel admit theorem s by tactics `tac`, resting on no axiom but Lean's standard
   three (so no sorry, no native_decide)? Under a counted budget, so the answer is the same on
   every machine. Nothing is added to the session, nor kept in collect-axioms's caches."
  [s tac]
  (try
    ;; collect-axioms keeps none of this check's own declarations process-wide (writ-c7d.164)
    (binding [a/*declaration-scope* (a/declaration-scope shared-declaration?)]
     (let [e (config/with-limits (config/heartbeats-left rp/script-heartbeats) nil
              (a/prove-theorem (:name s) (:params s) (:stmt s) tac {:env (a/env)}))]
      (every? allowed-axioms (a/collect-axioms e (:name s)))))
    (catch Throwable _ false)))

(defonce ^:private checked (atom {}))

(defn- check* [[nm :as rule]]
  (let [ss (statements rule)]
    (cond
      (map? ss) {:status :unmodelled :why (:unmodelled ss)}
      (contains? rp/unproved nm) {:status :unproved :why "no script of writ.lean.clj-model.rule-proofs proves it"}
      :else
      (let [res (in-session
                 #(mapv (fn [s]
                          (rp/prepare! s)
                          [(:name s) (boolean (some (fn [tac] (kernel-proves? s tac)) (rp/scripts-for s)))])
                        ss))
            failed (vec (keep (fn [[n ok]] (when-not ok n)) res))]
        (if (empty? failed)
          {:status :proved :theorems (mapv first res)}
          {:status :refused :theorems (mapv first res) :failed failed})))))

(defn verdict
  "The kernel's verdict on rule, when `check-rule!` has made it this session; nil when not."
  [rule]
  (get @checked rule))

(defn check-rule!
  "The kernel's verdict on rewrite rule `[nm lhs rhs]`, made once per session, off the clock:
   {:status :proved :theorems [..]} when the kernel checked every theorem it is; :refused
   (with :failed) when it did not; :unproved for a writ rule no script is known to prove (not
   tried again); :unmodelled (with :why) when the model cannot state it."
  [rule]
  (or (get @checked rule)
      (let [v (check* rule)]
        (swap! checked assoc rule v)
        v)))
