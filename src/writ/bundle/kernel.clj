(ns writ.bundle.kernel
  "Re-checking a bundle's kernel evidence: the theorems that some of its laws hold of the
  Clojure model, admitted again by writ's kernel.

  A bundle's :kernel section is {:export s :laws [{:law name :theorems [{:name :model
  :codecs [enc …]}]}]}: `s` a lean4export NDJSON export of the theorems and every
  declaration beyond Init they use, and per law the theorems of its cases. verify reads the
  export with writ.kernel.export, admits each item on top of Init with writ.kernel (the
  definitions are type-checked and the proofs checked again; nothing is taken from the
  export unchecked), and then holds each theorem to:

    - its statement is exactly the conformance statement of its model and codecs,
        ∀ (x₁ : T₁) … (xₙ : Tₙ), Option.isSome (Option.bind (model (enc₁ x₁) … (encₙ xₙ))
                                                  CljM.decBool) = true
      with Tᵢ the domain of encᵢ: the model answers `some true` on every input. An encᵢ
      maps into CljM.V, or, for a law over fns, into the model's function sort CljM.V → … →
      Option CljM.V (Tᵢ then a Lean function type: every function of it is covered);
    - the theorem, the model and the codecs are declarations of the export, not of Init;
    - the theorem rests on no axiom but propext, Quot.sound and Classical.choice, and the
      export declares no axiom, no quotient, no unsafe or partial definition.

  What this does not check: that the model definitions in the export are the law and the
  code they were translated from. That rests on writ's translator and the model of Clojure
  being faithful to Jolt (tested, not proved), and is re-established only by checking the
  spec again from its sources."
  (:require [writ.kernel.env :as env]
            [writ.kernel.expr :as e]
            [writ.kernel.export :as export]
            [writ.kernel.inductive :as ind]
            [writ.kernel.init-env :as init-env]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]
            [writ.kernel.tc :as tc]
            [clojure.string :as str])
  (:import [java.io StringReader]
           [java.util IdentityHashMap]))

(def allowed-axioms
  "The axioms a kernel-checked law may rest on."
  #{"propext" "Quot.sound" "Classical.choice"})

(defn- refuse [error detail] {:ok false :error error :detail detail})

(defn- nm [s] (n/from-string s))
(defn- c [s & levels] (e/const (nm s) (vec levels)))
(def ^:private l1 (l/succ l/zero))

(defn- unsafe-item?
  "Is export item it one a checked law may not rest on?"
  [it]
  (case (:kind it)
    (:axiom :quot :mutual-defs) true
    :inductive-group (boolean (some :unsafe? (concat (:types it) (:ctors it) (:recs it))))
    :def (not= :safe (:safety it))
    :opaque (boolean (:unsafe? it))
    false))

(defn- item-names [it]
  (if (= :inductive-group (:kind it))
    (map :name (concat (:types it) (:ctors it) (:recs it)))
    [(:name it)]))

(defn- admit
  "Init with the export's items admitted, and the names the export declared; or a refusal."
  [base text]
  (let [items (vec (export/read-declarations (StringReader. text)))]
    (if-let [bad (first (filter unsafe-item? items))]
      (refuse :kernel-unsafe-declaration {:kind (:kind bad) :names (mapv str (item-names bad))})
      {:ok true
       :env (reduce ind/add-item base items)
       :declared (set (mapcat item-names items))})))

(defn- model-sort?
  "Is t the model's value sort `CljM.V`, or its function sort `CljM.V → … → Option CljM.V`
  (one or more arguments: the codec of a law's fn binder encodes a Lean function as a
  model function)?"
  [t]
  (let [v (c "CljM.V")]
    (or (= v t)
        (loop [t t k 0]
          (if (e/pi? t)
            (and (= v (e/binder-type t)) (recur (e/binder-body t) (inc k)))
            (and (pos? k) (= t (e/app (c "Option" l/zero) v))))))))

(defn- expected-statement
  "The conformance statement of model over codecs encs, or nil when a codec is not a
  function into CljM.V or into the model's function sort."
  [env model encs]
  (let [v (c "CljM.V")
        doms (mapv (fn [enc]
                     (let [t (:type (env/lookup env enc))]
                       (when (and t (e/pi? t) (model-sort? (e/binder-body t)))
                         (e/binder-type t))))
                   encs)]
    (when (every? some? doms)
      (let [k (count encs)
            call (reduce (fn [f [i enc]] (e/app f (e/app (e/const enc []) (e/bvar (- k 1 i)))))
                         (e/const model [])
                         (map-indexed vector encs))
            body (e/app (e/app (e/app (c "Eq" l1) (c "Bool"))
                               (e/app (e/app (c "Option.isSome" l/zero) (c "Bool"))
                                      (-> (c "Option.bind" l/zero l/zero)
                                          (e/app v) (e/app (c "Bool")) (e/app call) (e/app (c "CljM.decBool")))))
                        (c "Bool.true"))]
        {:doms doms :body body}))))

(defn- statement-matches?
  "Is type the statement {:doms :body}: binders of those domains (any names) over body?"
  [type {:keys [doms body]}]
  (loop [t type [d & ds :as all] doms]
    (if (empty? all)
      (= t body)
      (and (e/pi? t) (= d (e/binder-type t)) (recur (e/binder-body t) ds)))))

(defn- axioms-of
  "The axioms constant nm of env rests on."
  [env nm]
  (let [seen (java.util.HashSet.) axioms (java.util.TreeSet.) exprs (IdentityHashMap.)]
    (letfn [(const [x]
              (when (.add seen x)
                (let [ci (env/lookup! env x)]
                  (when (= :axiom (:kind ci)) (.add axioms (str x)))
                  (expr (:type ci))
                  (some-> (:value ci) expr)
                  (doseq [r (:rules ci)] (expr (:rhs r)))
                  (when (= :ctor (:kind ci)) (const (:induct ci)))
                  (when (= :induct (:kind ci)) (doseq [k (:ctors ci)] (const k))))))
            (expr [x]
              (when-not (.containsKey exprs x)
                (.put exprs x true)
                (cond
                  (e/const? x) (const (e/const-name x))
                  (e/app? x) (do (expr (e/app-fn x)) (expr (e/app-arg x)))
                  (or (e/lam? x) (e/pi? x)) (do (expr (e/binder-type x)) (expr (e/binder-body x)))
                  (e/let? x) (do (expr (e/let-type x)) (expr (e/let-value x)) (expr (e/let-body x)))
                  (e/mdata? x) (expr (e/mdata-expr x))
                  (e/proj? x) (expr (e/proj-struct x)))))]
      (const nm)
      (vec axioms))))

(defn- check-theorem
  "nil when theorem entry t is a checked conformance theorem of the export, else a refusal."
  [env declared law {:keys [name model codecs]}]
  (let [thm (when (string? name) (nm name))
        model (when (string? model) (nm model))
        encs (when (and (vector? codecs) (every? string? codecs)) (mapv nm codecs))
        ci (when thm (env/lookup env thm))
        why (fn [s] (refuse :kernel-statement-rejected {:law law :theorem name :why s}))]
    (cond
      (not (and thm model encs)) (why "a theorem entry needs :name, :model and :codecs")
      (not (and ci (= :thm (:kind ci)) (empty? (:level-params ci)))) (why "no such theorem in the export")
      (not (every? declared (into [thm model] encs))) (why "the theorem, its model and codecs must be declared by the export")
      (not (= :def (:kind (env/lookup env model)))) (why "the model is not a definition")
      :else
      (let [st (expected-statement env model encs)]
        (cond
          (nil? st) (why "a codec is not a function into CljM.V or the model's function sort")
          (not (statement-matches? (:type ci) st)) (why "the theorem does not state the model's conformance")
          :else
          (let [bad (remove allowed-axioms (axioms-of env thm))]
            (when (seq bad)
              (refuse :kernel-axioms {:law law :theorem name :axioms (vec bad)}))))))))

;; --- a model check's certificate (writ.lean.reachable) ------------------------------------

(defn- apps [f & args] (reduce e/app f args))

(defn- holds-statement
  "`holds% I` of system G (writ.lean.reachable/holds-form): ∀ th s, reachable G.rts th s →
  G.Theory.I th s.pos s.v s.st."
  [G]
  (let [g #(c (str G "." %))
        at (fn [f s] (e/app (g f) s))]
    (e/pi "th" (g "Theory")
          (e/pi "s" (g "State")
                (e/pi "h" (apps (c "Writ.RTS.reachable") (g "Theory") (g "State") (c "Unit") (g "rts") (e/bvar 1) (e/bvar 0))
                      (apps (g "Theory.I") (e/bvar 2) (at "State.pos" (e/bvar 1)) (at "State.v" (e/bvar 1)) (at "State.st" (e/bvar 1)))
                      :default)
                :default)
          :default)))

(defn- always-statement
  "□[A]_v of action system G (writ.lean.action/always-form): ∀ th, G.assumptions th → ∀ e :
  Nat → G.State, (∀ n, G.Next th (e n) (e (n + 1))) → T (e 0) → (∀ n, J (e n)) →
  □⟨G.Ok th⟩ e 0, T and J of a state's position, value and vars."
  [G]
  (let [g #(c (str G "." %))
        St (g "State")
        on-s (fn [f th] (e/lam "s" St (apps (g f) th (e/app (g "State.pos") (e/bvar 0)) (e/app (g "State.v") (e/bvar 0))
                                            (e/app (g "State.st") (e/bvar 0)))
                               :default))
        succ (fn [n] (apps (c "HAdd.hAdd" l/zero l/zero l/zero) (c "Nat") (c "Nat") (c "Nat")
                           (apps (c "instHAdd" l/zero) (c "Nat") (c "instAddNat")) n (e/nat-lit 1)))
        pi (fn [nm t b] (e/pi nm t b :default))]
    (pi "th" (g "Theory")
        (pi "has" (e/app (g "assumptions") (e/bvar 0))
            (pi "e" (pi "n" (c "Nat") St)
                (pi "hn" (pi "n" (c "Nat") (apps (g "Next") (e/bvar 3) (e/app (e/bvar 1) (e/bvar 0))
                                                 (e/app (e/bvar 1) (succ (e/bvar 0)))))
                    (pi "hT" (e/app (on-s "Theory.T" (e/bvar 4)) (e/app (e/bvar 1) (e/nat-lit 0)))
                        (pi "hJ" (pi "n" (c "Nat") (e/app (on-s "Theory.J" (e/bvar 6)) (e/app (e/bvar 3) (e/bvar 0))))
                            (apps (c "Writ.TL.always") St (apps (c "Writ.TL.act") St (e/app (g "Ok") (e/bvar 5)))
                                  (e/bvar 3) (e/nat-lit 0))))))))))

(defn- and-parts
  "The k right-nested conjuncts of x (writ.lean.reachable's conj-of), or nil when x is not
  k of them."
  [x k]
  (let [and? #(and (e/app? %) (e/app? (e/app-fn %)) (= (c "And") (e/app-fn (e/app-fn %))))]
    (loop [x x k k out []]
      (cond (= 1 k) (conj out x)
            (and? x) (recur (e/app-arg x) (dec k) (conj out (e/app-arg (e/app-fn x))))
            :else nil))))

(def ^:private local-base 7340032)

(defn- under
  "The body of pi or lambda x with its bound variable the local id, and its binder type."
  [x id]
  [(e/binder-type x) (e/instantiate1 (e/binder-body x) (e/fvar id))])

(defn- block-problem
  "Why statement st is not `∀ i < n, P i`, P i of each i < n the statement of theorem thms[i]
  (definitionally: P is the conformance of the transition's template, each block law that of
  its call at its block), or nil."
  [tc env st n thms]
  (let [lt (fn [i] (apps (c "LT.lt" l/zero) (c "Nat") (c "instLTNat") i (e/nat-lit n)))]
    (if-not (and (e/pi? st) (= (c "Nat") (e/binder-type st))
                 (e/pi? (e/binder-body st)) (e/equal? (e/binder-type (e/binder-body st)) (lt (e/bvar 0)) false))
      (str "its blocks' part is not a statement of each block below " n)
      (let [body (e/binder-body (e/binder-body st))
            P (when (and (e/app? body) (= (e/bvar 1) (e/app-arg body))) (e/app-fn body))]
        (cond
          (not (and P (e/lam? P) (zero? (e/loose-range P)) (not (e/has-fvar? P))))
          "its blocks' part is not a predicate of the block"
          (not= n (count thms)) (str "its blocks' part ranges over " n " blocks, its laws over " (count thms))
          :else
          (first (for [[k t] (map-indexed vector thms)
                       :when (not (tc/def-eq? tc (e/instantiate1 (e/binder-body P) (e/nat-lit k))
                                              (:type (env/lookup env t))))]
                   (str "its block " k " is not what the law of block " k " states"))))))))

(defn- pieces
  "What parts, an obligation's, state, in order: each law's theorems one by one, a
  transition's blocks one piece over their laws' theorems (thms-of a law name)."
  [parts thms-of]
  (vec (mapcat (fn [{:keys [laws blocks]}]
                 (if blocks
                   [{:blocks blocks :thms (vec (mapcat thms-of laws))}]
                   (map (fn [t] {:thm t}) (mapcat thms-of laws))))
               parts)))

(defn- piece-problem
  "Why d is not what piece states, or nil."
  [tc env {:keys [thm blocks thms]} d]
  (if thm
    (when-not (e/equal? d (:type (env/lookup env thm)) false)
      (str "it rests on other than what " thm " states"))
    (block-problem tc env d blocks thms)))

(defn- hypothesis-problem
  "Why hypothesis type h is not obligation C (the j-th conjunct of G.assumptions) as parts,
  the laws' theorems, discharge it: C itself when there are none, else D → C with D the
  conjunction of what they state (thms-of a law name: its theorems), or nil."
  [tc env h C parts thms-of]
  (if (empty? parts)
    (when-not (e/equal? h C false) "it is not its obligation")
    (let [ps (pieces parts thms-of)
          [D C'] (when (e/pi? h) (under h (+ local-base 1)))
          Ds (when D (and-parts D (count ps)))]
      (cond
        (not (and D (e/equal? C' C false))) "it is not its obligation from what its laws state"
        (nil? Ds) "it does not rest on its laws, each one"
        :else (some identity (map #(piece-problem tc env %1 %2) ps Ds))))))

(defn- entry-problem
  "Why certificate entry cert does not name a certificate of the export (certificate-problem),
  or nil."
  [env declared law-thms {:keys [system theorem certificate obligations property]}]
  (let [G system
        [suffix statement what] (if property
                                  [".always" always-statement "□[A]_v of"]
                                  [".holds" holds-statement "holds% of"])
        ci #(some->> % (env/lookup env))
        thm (when (string? theorem) (nm theorem))
        asm (when (string? G) (nm (str G ".assumptions")))
        thm? #(and (declared %) (= :thm (:kind (ci %))) (empty? (:level-params (ci %))))]
    (cond
      (not (and (string? G) (= theorem (str G suffix)) (= certificate (str G ".mc"))
                (vector? obligations) (every? vector? obligations)))
      "a certificate entry needs :system G, :theorem G.holds (G.always of a property), :certificate G.mc and :obligations"
      (not (and (thm? thm) (thm? (nm certificate)))) "its theorems are not theorems the export declares"
      (not (and (declared asm) (= :def (:kind (ci asm))) (e/lam? (:value (ci asm)))))
      "its system's assumptions are not a definition the export declares"
      (not (e/equal? (:type (ci thm)) (statement G) false)) (str theorem " does not state " what " " G)
      (not-every? law-thms (mapcat :laws (apply concat obligations))) "it rests on a law the evidence does not check")))

(defn- hypotheses
  "[hyps body] of the type t of G.mc with k hypotheses: ∀ th : G.Theory, H₀ → … → Hₖ₋₁ →
  body, th the local local-base, each Hⱼ instantiated; nil when t is not that."
  [G t k]
  (when (and (e/pi? t) (= (c (str G ".Theory")) (e/binder-type t)))
    (loop [t (second (under t local-base)) i 0 hs []]
      (if (and (< i k) (e/pi? t))
        (recur (e/instantiate1 (e/binder-body t) (e/fvar (+ local-base 2 i))) (inc i) (conj hs (e/binder-type t)))
        [hs t]))))

(defn- certificate-problem
  "Why certificate entry cert ({:invariant :system G :theorem :certificate :obligations}, or
  :property for an action property's) is not a checked model check certificate of the
  export, or nil: G.holds states holds% I of G (an action property's G.always, □[A]_v of
  G); G.mc states ∀ th, H₀ → … → Hₖ → G.assumptions th, one hypothesis per conjunct of
  G.assumptions, each the conjunct discharged by what its laws state (:obligations); both
  rest on the standard axioms alone."
  [env declared law-thms {:keys [system theorem certificate obligations] :as cert}]
  (or (entry-problem env declared law-thms cert)
      (let [G system
            k (count obligations)
            th (e/fvar local-base)
            asm (env/lookup env (nm (str G ".assumptions")))
            Cs (and-parts (e/instantiate1 (e/binder-body (:value asm)) th) k)
            tc (tc/mk-tc env)
            [hyps body] (hypotheses G (:type (env/lookup env (nm certificate))) k)]
        (cond
          (nil? Cs) (str G "'s assumptions are not its " k " obligations")
          (not (and hyps (= k (count hyps)) (e/equal? body (e/app (c (str G ".assumptions")) th) false)))
          (str certificate " does not state " G "'s assumptions from " k " hypotheses")
          :else
          (or (first (keep-indexed (fn [j [h C parts]]
                                     (some->> (hypothesis-problem tc env h C parts law-thms)
                                              (str certificate "'s hypothesis " j ": ")))
                                   (map vector hyps Cs obligations)))
              (let [bad (remove allowed-axioms (distinct (mapcat #(axioms-of env (nm %)) [theorem certificate])))]
                (when (seq bad) (str "it rests on " (str/join ", " bad)))))))))

(defn- check-certificates
  "nil when each certificate of certs is checked (certificate-problem) over the theorems of
  laws, else a refusal."
  [env declared laws certs]
  (let [law-thms (into {} (for [{:keys [law theorems assumes]} laws :when (not assumes)]
                            [law (mapv #(nm (:name %)) theorems)]))]
    (if-not (and (vector? certs) (every? map? certs))
      (refuse :invalid-kernel-section {:certificates certs})
      (first (for [cert certs
                   :let [why (try (certificate-problem env declared law-thms cert)
                                  (catch Exception ex (str "threw: " (ex-message ex))))]
                   :when why]
               (refuse :kernel-certificate-rejected (assoc (select-keys cert [:invariant :property :system]) :why why)))))))

(defn- valid-law-entries? [laws]
  (and (vector? laws)
       (every? #(and (map? %) (symbol? (:law %))
                     (vector? (:theorems %)) (seq (:theorems %)))
               laws)
       (or (empty? laws) (apply distinct? (map :law laws)))))

(defn- admit-export [export]
  (try (admit @init-env/env export)
       (catch Exception ex
         (refuse :kernel-rejected {:message (ex-message ex)
                                   :kernel/error (:kernel/error (ex-data ex))}))))

(defn- assumes-map [laws]
  (into {} (keep (fn [{:keys [law assumes]}] (when (string? assumes) [law assumes]))) laws))

(defn- check-section
  "Admit export on top of Init and check each law entry's theorems (and optional certificates)
  against allowed-laws."
  [{:keys [export laws certificates]} allowed-laws]
  (cond
    (not (and (string? export) (valid-law-entries? laws) (seq laws)))
    (refuse :invalid-kernel-section {})

    (not-every? #(contains? allowed-laws (:law %)) laws)
    (refuse :kernel-unknown-law {:laws (vec (remove allowed-laws (map :law laws)))})

    :else
    (let [admitted (admit-export export)]
      (if-not (:ok admitted)
        admitted
        (or (some (fn [{:keys [law theorems]}]
                    (some #(check-theorem (:env admitted) (:declared admitted) law %) theorems))
                  laws)
            (when (some? certificates)
              (check-certificates (:env admitted) (:declared admitted) laws certificates))
            (cond-> {:ok true :checked (mapv :law laws)}
              (seq certificates) (assoc :certificates (mapv #(select-keys % [:invariant :property :system]) certificates))
              (some :assumes laws) (assoc :assumes (assumes-map laws))))))))

;; --- shell law binding (spec-derived expectations) ----------------------------------------

(defn- expected-param-type
  "Kernel type Expr for a surface parameter type from writ.lean.clj-model.describe/describe-law."
  [ty]
  (cond
    (symbol? ty) (c (str ty))
    (seq? ty) (case (first ty)
                List (some->> (expected-param-type (second ty)) (e/app (c "List" l/zero)))
                Option (some->> (expected-param-type (second ty)) (e/app (c "Option" l/zero)))
                Prod (when-let [a (expected-param-type (nth ty 1))]
                       (when-let [b (expected-param-type (nth ty 2))]
                         (apps (c "Prod" l/zero l/zero) a b)))
                => (when-let [a (expected-param-type (nth ty 1))]
                     (when-let [b (expected-param-type (nth ty 2))]
                       (e/pi "_" a b :default)))
                nil)
    :else nil))

(defn- expr-consts! [x ^IdentityHashMap seen ^java.util.HashSet out]
  (when-not (.containsKey seen x)
    (.put seen x true)
    (cond
      (e/const? x) (.add out (e/const-name x))
      (e/app? x) (do (expr-consts! (e/app-fn x) seen out) (expr-consts! (e/app-arg x) seen out))
      (or (e/lam? x) (e/pi? x)) (do (expr-consts! (e/binder-type x) seen out) (expr-consts! (e/binder-body x) seen out))
      (e/let? x) (do (expr-consts! (e/let-type x) seen out) (expr-consts! (e/let-value x) seen out) (expr-consts! (e/let-body x) seen out))
      (e/mdata? x) (expr-consts! (e/mdata-expr x) seen out)
      (e/proj? x) (expr-consts! (e/proj-struct x) seen out))))

(defn- reachable-value-consts
  "Constant Names reachable from root's definition value, traversing declared :def values."
  [env declared root]
  (let [visited (java.util.HashSet.)
        exprs (IdentityHashMap.)
        found (java.util.HashSet.)]
    (letfn [(walk-def [x]
              (when (.add visited x)
                (when-let [v (:value (env/lookup env x))]
                  (let [direct (java.util.HashSet.)]
                    (expr-consts! v exprs direct)
                    (doseq [d direct]
                      (.add found d)
                      (when (and (contains? declared d) (= :def (:kind (env/lookup env d))))
                        (walk-def d)))))))]
      (walk-def root)
      (set found))))

(defn- callee-type-ok? [env cname arity variadic? throw?]
  (let [ci (env/lookup env cname)
        v (c "CljM.V")
        ret (if throw? (c "CljM.R") (e/app (c "Option" l/zero) v))
        k (if variadic? (inc arity) arity)]
    (and (= :def (:kind ci))
         (empty? (:level-params ci))
         (loop [t (:type ci) i k]
           (if (zero? i)
             (= t ret)
             (and (e/pi? t) (= v (e/binder-type t)) (recur (e/binder-body t) (dec i))))))))

(defn- callee-pattern [base suffix]
  (re-pattern (str "^" (java.util.regex.Pattern/quote base) "(?:_[2-9][0-9]*)?" suffix "$")))

(defn- match-callee [env clj-defs {:keys [base arity variadic?]} throw?]
  (let [tag (if throw? (if variadic? "\\.tv" "\\.t") (if variadic? "\\.v" "\\.a"))
        pat (callee-pattern base (str tag arity))]
    (first (for [cn clj-defs
                 :when (and (re-matches pat (str cn))
                            (callee-type-ok? env cn arity variadic? throw?))]
             cn))))

(defn- functional-for-bases? [s bases throw?]
  (let [tag (if throw? "\\.TF" "\\.F")]
    (boolean (some #(re-matches (callee-pattern % tag) s) bases))))

(defn- mode-matches? [env declared model-nm {:keys [mode callees bases edges]}]
  (let [throw? (= :throw mode)
        reach (reachable-value-consts env declared model-nm)
        clj-defs (filter #(and (contains? declared %) (str/starts-with? (str %) "clj.")) reach)
        matched (into {} (for [c callees] [c (match-callee env clj-defs c throw?)]))
        matched-set (set (vals matched))]
    (and (every? some? (vals matched))
         (or (not throw?) (contains? reach (nm "CljM.R.toOpt")))
         (every? #(or (contains? matched-set %) (functional-for-bases? (str %) bases throw?)) clj-defs)
         (every? (fn [[a b]]
                   (contains? (reachable-value-consts env declared (matched a)) (matched b)))
                 edges))))

(defn- shell-names-match? [prefix i {:keys [name model]}]
  (let [pat (re-pattern (str "^(" (java.util.regex.Pattern/quote prefix) i "_[1-9][0-9]*)\\.clj$"))]
    (when-let [[_ base] (and (string? model) (string? name) (re-matches pat model))]
      (= name (str base ".conforms")))))

(defn- shell-domains-match? [env model codecs param-types]
  (let [st (expected-statement env (nm model) (mapv nm codecs))
        want (mapv expected-param-type param-types)]
    (and st (= (count want) (count (:doms st)))
         (every? some? want)
         (every? true? (map #(e/equal? %1 %2 false) (:doms st) want)))))

(defn- check-shell-case [env declared law prefix i t {:keys [codecs param-types modes]}]
  (let [why (fn [s] (refuse :kernel-statement-rejected {:law law :theorem (:name t) :why s}))]
    (or (check-theorem env declared law t)
        (cond
          (not (shell-names-match? prefix i t))
          (why "the theorem or model name does not match the shell law")

          (not= codecs (:codecs t))
          (why "the theorem's codecs do not match the shell law")

          (not (shell-domains-match? env (:model t) (:codecs t) param-types))
          (why "the theorem's parameter domains do not match the shell law")

          (not-any? #(mode-matches? env declared (nm (:model t)) %) modes)
          (why "the model's callees do not match the shell law with its fakes")))))

(defn- check-shell-law [env declared {:keys [checkable why prefix cases assumes-allowed]} {:keys [law theorems assumes]}]
  (cond
    (not checkable)
    (refuse :kernel-statement-rejected {:law law :why (str "shell law is not kernel-checkable: " why)})

    (not (contains? assumes-allowed assumes))
    (refuse :kernel-statement-rejected {:law law :why "shell law assumptions do not match the spec"})

    (not= (count theorems) (count cases))
    (refuse :kernel-statement-rejected {:law law :why (str "expected " (count cases) " theorem case(s), had " (count theorems))})

    :else
    (some identity (map-indexed (fn [i [t c]] (check-shell-case env declared law prefix i t c))
                                (map vector theorems cases)))))

(defn- normalize-shell-specs [shell-laws]
  (cond
    (map? shell-laws) shell-laws
    (and (set? shell-laws) (empty? shell-laws)) {}
    :else nil))

(defn- valid-shell-spec? [s]
  (and (map? s) (boolean? (:checkable s))
       (or (not (:checkable s))
           (and (string? (:prefix s)) (vector? (:cases s)) (seq (:cases s)) (set? (:assumes-allowed s))))))

(defn- check-shell-section
  "Check an optional :shell section ({:export s :laws [...]}) on top of Init, binding each
  shell law entry to its spec-derived expectation in shell-laws ({law-name spec})."
  [shell shell-laws]
  (if (nil? shell)
    {:ok true}
    (let [specs (normalize-shell-specs shell-laws)
          {:keys [export laws certificates]} (when (map? shell) shell)]
      (cond
        (or (not (map? shell)) (some? certificates) (nil? specs)
            (not (and (string? export) (valid-law-entries? laws) (seq laws))))
        (refuse :invalid-kernel-section {})

        (not-every? #(contains? specs (:law %)) laws)
        (refuse :kernel-unknown-law {:laws (vec (remove #(contains? specs %) (map :law laws)))})

        (not-every? #(valid-shell-spec? (get specs (:law %))) laws)
        (refuse :invalid-kernel-section {})

        :else
        (let [admitted (admit-export export)]
          (if-not (:ok admitted)
            admitted
            (or (some #(check-shell-law (:env admitted) (:declared admitted) (get specs (:law %)) %) laws)
                (cond-> {:ok true :checked (mapv :law laws)}
                  (some :assumes laws) (assoc :assumes (assumes-map laws))))))))))

(defn- combine-sections
  "Combine verified regular and shell sections into verify's result map."
  [main sh]
  (cond-> {:ok true :kernel-checked (:checked main)}
    (:certificates main) (assoc :kernel-certificates (:certificates main))
    (:assumes main) (assoc :kernel-assumes (:assumes main))
    (:checked sh) (assoc :kernel-shell-checked (:checked sh))
    (:assumes sh) (assoc :kernel-shell-assumes (:assumes sh))))

(defn- verify-sections
  [{:keys [export laws certificates shell]} bundle-laws shell-laws]
  (let [main (if (seq laws)
               (check-section {:export export :laws laws :certificates certificates} bundle-laws)
               {:ok true :checked []})]
    (if-not (:ok main)
      main
      (let [sh (check-shell-section shell shell-laws)]
        (if (:ok sh) (combine-sections main sh) sh)))))

(defn verify
  "Check a bundle's :kernel section on top of Init. {:ok true :kernel-checked [law …]} or
  {:ok false :error k :detail d}. bundle-laws is the set of the bundle's law names, and
  shell-laws (default {}) the spec-derived expectations map {law-name spec} when the section
  carries :shell evidence ({:export s :laws [...]}). A law whose entry says what its check
  assumed (:assumes, a string: writ.lean.clj-model.laws checks a law over an open record's
  other entries taken plain) is in :kernel-assumes {law text} (or :kernel-shell-assumes for
  shell laws): its model states the assumption as a hypothesis, which, like the rest of the
  model, this does not check against the law."
  ([section bundle-laws] (verify section bundle-laws {}))
  ([{:keys [export laws certificates shell] :as section} bundle-laws shell-laws]
   (if (or (not (valid-law-entries? laws))
           (and (empty? laws) (or (nil? shell) (some? export) (some? certificates))))
     (refuse :invalid-kernel-section {})
     (verify-sections section bundle-laws shell-laws))))
