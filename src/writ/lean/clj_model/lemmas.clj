(ns writ.lean.clj-model.lemmas
  "A spec's kernel-checked lemmas, used by the laws checked after them (writ-x9d.4).

  A lemma of a proof namespace is checked by the kernel as a law is
  (writ.lean.clj-model.laws/check-laws, which takes the lemmas first). Its theorem
  `L.conforms`, `∀ p…, Option.isSome (Option.bind (L.clj (enc p)…) decBool) = true`, says what
  the lemma says of the fns it calls, but of their models' answers, values of `CljM.V`, which
  a later law's script cannot argue from: it would have to case every answer on the
  constructors of `CljM.V`. So the fns a lemma speaks of are lifted to their declared types
  first (`lift!`):

  - f, of `(ann f [A… -> R])` with R a scalar (Int, Nat, Bool, String), is defined at those
    types by the boundary, `F a… := (fn [a…] (f a…))` (boundary/define-modelled!), and its
    conformance proved by the default script: F.spec, `bind (F.clj (enc a)…) decR = some (F
    a…)`;
  - from F.spec and the decoder's inversion (`CljM.dec_inv_*`, `bind o decR = some r → o =
    some (encR r)`) the kernel checks F.eq, `f.model (enc a)… = some (encR (F a…))`, stated in
    simp's normal form of the encodings (as a law's goal has them once simped).

  A law whose model calls a lifted fn is then tried first by a script that has each lemma
  over the fn (`script`): the lemma's theorem instantiated at the law's parameters of its
  binders' types (`have`), both it and the goal simped with F.eq in place of the fn's model,
  so the fn's answers are `F a`, opaque Ints or Bools; the decisions the lemmas leave about
  them split (`clj_model_hyp_split`) so each is a fact omega reads; then the default script's
  splits and omega. A law the script does not prove is tried by the default route after it.

  Nothing here is trusted. Every theorem it makes or cites is checked by the kernel (no
  axiom, no sorry, no native_decide), a lemma's only once it was kernel-checked itself: one
  that failed, was only tested, or was checked under an assumption is never handed here."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.evidence :as evidence]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.reduce :as red]
            [writ.lean.tactic.basic :as basic]
            [writ.lean.tactic.proof :as tp]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.proof :as proof]))

(defn- nm [s] (name/from-string (str s)))
(defn- present? [s] (some? (env/lookup (a/env) (nm s))))
(defn- const-str [x] (when (e/const? x) (name/->string (e/const-name x))))

;; ── The decoders' inversions ────────────────────────────────────────────────────────────

(def ^:private inversions
  "decoder → [theorem, the decoded type, the value it decodes from, as of `n`, the tactics]."
  {"CljM.decInt" ['CljM.dec_inv_int 'Int '(CljM.V.vlong n)
                  '[(cases o) (simp [Option.bind] at h) (rename_i v) (cases v)
                    (all_goals (simp [Option.bind CljM.decInt] at h)) (all_goals (simp [h]))]]
   "CljM.decBool" ['CljM.dec_inv_bool 'Bool '(CljM.V.vbool n)
                   '[(cases o) (simp [Option.bind] at h) (rename_i v) (cases v)
                     (all_goals (simp [Option.bind CljM.decBool] at h)) (all_goals (simp [h]))]]
   "CljM.decString" ['CljM.dec_inv_string 'String '(CljM.V.vstr n)
                     '[(cases o) (simp [Option.bind] at h) (rename_i v) (cases v)
                       (all_goals (simp [Option.bind CljM.decString] at h)) (all_goals (simp [h]))]]
   "CljM.decNat" ['CljM.dec_inv_nat 'Nat '(CljM.V.vlong (Int.ofNat n))
                  '[(cases o) (simp [Option.bind] at h) (rename_i v) (cases v)
                    (all_goals (simp [Option.bind CljM.decNat] at h)) (all_goals (try (simp [h])))
                    (all_goals (try (omega)))]]})

(defn- ensure-inversion!
  "The inversion theorem of decoder `dec`, proved into the session if it is not there yet, off
  the clock (a lemma of the model, the same for every law); nil for a decoder with none."
  [dec]
  (when-let [[thm ty v tactics] (get inversions dec)]
    (when-not (present? thm)
      (config/off-the-clock
       #(binding [a/*verbose* false]
          (a/prove-theorem thm (list 'o :- '(Option CljM.V) 'n :- ty
                                     'h :- (list '= (list 'Option ty) (list 'Option.bind 'o (symbol dec)) '(Option.some n)))
                           (list '= '(Option CljM.V) 'o (list 'Option.some v))
                           tactics))))
    thm))

;; ── Lifting a fn to its declared types ──────────────────────────────────────────────────

(defn- mangle [s] (str/replace (str s) #"[^A-Za-z0-9_]" "_"))

(defn model-prefix
  "The prefix of the model constants of the fn named by qualified symbol f
  (writ.lean.clj-model.callees names them `clj.<ns>.<name>.…`)."
  [f]
  (str "clj." (mangle (namespace f)) "." (mangle (name f)) "."))

(defn- reaches?
  "Does declaration `decl`'s model reach a constant of fn f's model?"
  [decl f]
  (let [p (model-prefix f)]
    (boolean (some #(str/starts-with? (str %) p) (proof/user-model-defs (a/env) decl)))))

(defn- callee-of
  "The model constant the lift `F.clj`, `fun v… => c v…`, applies, or nil."
  [model-name arity]
  (let [v (:value (env/lookup (a/env) (nm model-name)))
        body (loop [x v k 0] (if (and x (e/lam? x)) (recur (e/lam-body x) (inc k)) (when (= k arity) x)))
        [h args] (some-> body e/get-app-fn-args)]
    (when (and (const-str h) (= arity (count args))
               (= (map #(e/bvar (- arity 1 %)) (range arity)) args))
      (const-str h))))

(defn- param-fvars
  "The locals of the current goal of ps named by `names`, in order."
  [ps names]
  (let [lctx (:lctx (tp/current-goal ps))]
    (mapv #(red/find-from-user-name? lctx (str %)) names)))

(defn- simped-type
  "The type of `(thm p…)` after simp with `clj_model`, as a statement over pairs (∀ p…), or nil
  when simp does not change it."
  [thm pairs]
  (let [goal (:type-ansatz (a/elab-signature (a/env) pairs 'False))
        [ps _] (tp/start-proof (a/env) goal)
        ps (basic/intros ps (mapv (comp str first) pairs))
        ps (a/run-tactic ps (list 'have 'h := (list* thm (map first pairs))))
        ps (try (a/run-tactic ps (list 'simp [(symbol proof/simp-set)] 'at 'h)) (catch Exception _ nil))]
    (when ps
      (let [h (red/find-from-user-name? (:lctx (tp/current-goal ps)) "h")]
        (reduce (fn [body d] (e/forall' (:name d) (:type d) (e/abstract1 body (:id d)) :default))
                (:type h) (rseq (param-fvars ps (map first pairs))))))))

(defn- lift!*
  "Lift fn f (a qualified symbol) of signature {:params [A…] :ret R} to its types, under the
  base name `base`: {:fn F :callee c :eq F.eq}, or nil when it cannot be (its result type has
  no inversion, a type has no codec, or its conformance does not prove)."
  [f {:keys [params ret]} spec-ns base]
  (try
    (let [rc (b/codec ret)
          inv (ensure-inversion! (:dec rc))
          [_ _ v] (get inversions (:dec rc))
          ps (vec (map-indexed (fn [i _] (symbol (str "a" i))) params))
          pairs (mapv (fn [p t] [p t :default]) ps params)
          sig (vec (mapcat (fn [p t] [p :- t]) ps params))]
      (when inv
        (b/define-modelled! base sig ret (list 'fn ps (list* f ps)) spec-ns)
        (when-let [c (callee-of (str base ".clj") (count ps))]
          (b/prove-conforms! base [])
          (let [codecs (:codecs (b/info base))
                lhs (list* (symbol c) (map (fn [p cd] (list (symbol (:enc cd)) p)) ps codecs))
                app (list* (symbol base) ps)
                raw (symbol (str base ".eqraw"))
                eqn (symbol (str base ".eq"))]
            (a/prove-theorem raw sig
                             (list '= '(Option CljM.V) lhs (list 'Option.some (walk/postwalk-replace {'n app} v)))
                             [(list 'exact (list inv lhs app (list* (symbol (str base ".spec")) ps)))])
            (if-let [st (simped-type raw pairs)]
              (a/prove-theorem eqn ps st [(list 'have 'h := (list* raw ps))
                                          (list 'simp [(symbol proof/simp-set)] 'at 'h)
                                          '(exact h)])
              (a/prove-theorem eqn sig (list '= '(Option CljM.V) lhs (list 'Option.some (walk/postwalk-replace {'n app} v)))
                               [(list 'exact (list* raw ps))]))
            {:fn base :callee c :eq (str eqn) :f f}))))
    (catch Throwable t
      (when (config/budget-error? t) (throw t))
      nil)))

;; ── A check's lemmas ────────────────────────────────────────────────────────────────────

(def ^:dynamic *context*
  "nil, or a check's lemma context (`context`): its kernel-checked lemmas, the fns they speak
  of and their lifts."
  nil)

(defn context
  "A check's lemma context: `anns` {qualified-fn {:params [T…] :ret T}} the spec's signatures,
  `spec-ns` its namespace."
  [anns spec-ns]
  {:lemmas (atom []) :lifts (atom {}) :anns anns :spec-ns spec-ns :counter (atom 0)})

(defn- mentions-sym? [form s] (boolean (some #{s} (tree-seq coll? seq form))))

(defn admit!
  "Make the kernel-checked lemma `law` (its name), of qualified proposition `prop`, usable by the
  checks after it: its theorems `thms` ([{:name :model :codecs}]), each over the boundary
  parameters its model was defined at."
  [law prop thms]
  (when-let [c *context*]
    (swap! (:lemmas c) conj {:law law :prop prop :theorems thms})))

(defn lemmas [] (some-> *context* :lemmas deref))

(defn- lift!
  "The lift of fn f in the context, made once a check, again if a check that made it was not
  committed (its declarations went with it)."
  [c f]
  (let [l (get @(:lifts c) f)]
    (if (and l (or (= ::none l) (present? (:eq l))))
      (when-not (= ::none l) l)
      (let [base (str "lemma.lift." (mangle f) "_" (swap! (:counter c) inc))
            l (lift!* f (get (:anns c) f) (:spec-ns c) base)]
        (swap! (:lifts c) assoc f (or l ::none))
        l))))

(defn- model-name [thm] (subs thm 0 (- (count thm) (count ".conforms"))))

(defn- instantiations
  "Each way of applying lemma theorem `thm` to the law's parameters `pairs`: one parameter of
  the same type and codec for each of its binders, no parameter twice."
  [thm pairs codecs]
  (let [{lp :pairs lc :codecs} (b/info (model-name thm))
        law (map vector pairs codecs)]
    (loop [[[[_ t] c] & more] (map vector lp lc) acc [[]]]
      (if-not t
        (map #(mapv first %) acc)
        (recur more (for [xs acc
                          [[q qt] qc] law
                          :when (and (= t qt) (= (:enc c) (:enc qc)) (not (some #{q} (map first xs))))]
                      (conj xs [q qt])))))))

(def max-instances
  "The most lemma instances a law's script has: each adds a hypothesis to every branch."
  8)

(defn- uses
  "The lifts and lemma instances law model `n` (`n.clj`) is tried with: [lifts [[thm args]
  …]], or nil when no usable lemma speaks of a fn its model calls."
  [n]
  (when-let [c *context*]
    (let [ls @(:lemmas c)
          fs (distinct (for [l ls f (keys (:anns c)) :when (mentions-sym? (:prop l) f)] f))
          fs (filter #(reaches? (str n ".clj") %) fs)
          lifts (vec (keep #(lift! c %) fs))]
      (when (seq lifts)
        (let [{:keys [pairs codecs]} (b/info n)
              pairs (mapv (fn [[p t]] [p t]) pairs)
              ;; lemma by lemma, in the order they were admitted, while they fit
              insts (reduce (fn [acc l]
                              (let [is (for [{thm :name} (:theorems l)
                                             args (instantiations thm pairs codecs)]
                                         [thm args])]
                                (if (<= (+ (count acc) (count is)) max-instances) (into acc is) acc)))
                            []
                            (filter (fn [l] (some #(mentions-sym? (:prop l) (:f %)) lifts)) ls))]
          (when (seq insts)
            [lifts insts]))))))

;; ── The tactic clj_model_hyp_split ──────────────────────────────────────────────────────

(defn- decide-atoms
  "The closed `Decidable.decide p inst` terms in x, outermost first."
  [x]
  (let [out (volatile! []) seen (java.util.IdentityHashMap.)]
    (letfn [(walk [x]
              (when-not (.containsKey seen x)
                (.put seen x true)
                (case (e/tag x)
                  :app (let [[h args] (e/get-app-fn-args x)]
                         (if (and (= "Decidable.decide" (const-str h)) (= 2 (count args)) (not (e/has-loose-bvars? x)))
                           (vswap! out conj x)
                           (do (walk (e/app-fn x)) (walk (e/app-arg x)))))
                  :lam (do (walk (e/lam-type x)) (walk (e/lam-body x)))
                  :forall (do (walk (e/forall-type x)) (walk (e/forall-body x)))
                  nil)))]
      (walk x)
      @out)))

(def ^:private hyp-prefix "h_lem")

(defn- run-on
  "ps with tactic `tac` run on goal gid alone, the other goals kept after the ones it leaves."
  [ps gid tac]
  (let [others (vec (remove #{gid} (:goals ps)))
        ps' (a/run-tactic (assoc ps :goals [gid]) tac)]
    (assoc ps' :goals (into (vec (:goals ps')) (remove #(tp/mvar-assigned? ps' %) others)))))

(defn- hyp-split-tactic
  "`clj_model_hyp_split`: the first decision a lemma's hypothesis (h_lem<i>) still holds split
  (by_cases on the Bool), and in each branch the hypothesis simped with it: a branch where the
  lemma's answer is no longer true closes, the other keeps the decision as a fact omega reads.
  Fails when no lemma's hypothesis holds a decision."
  [ps _]
  (let [g (tp/current-goal ps)
        _ (when-not g (throw (ex-info "Tactic error: clj_model_hyp_split: no goals" {:kind :tactic-error})))
        [hn atom] (first (for [[_ d] (:lctx g)
                               :when (and (:type d) (str/starts-with? (str (:name d)) hyp-prefix))
                               x (decide-atoms (:type d))]
                           [(str (:name d)) x]))]
    (if-not atom
      (throw (ex-info "Tactic error: clj_model_hyp_split: no decision left" {:kind :tactic-error}))
      (let [hd (symbol (str "hd_" (count (:lctx g))))
            ps (basic/by-cases ps atom (str hd))
            [g1 g2] (:goals ps)
            step (list 'and_then (list 'try (list 'simp [hd (symbol proof/simp-set)] 'at (symbol hn)))
                       (list 'try (list 'simp [(symbol proof/simp-set)] 'at hd)))]
        (-> ps (run-on g1 step) (run-on g2 step))))))

(a/register-tactic! 'clj_model_hyp_split hyp-split-tactic)

;; ── The script ──────────────────────────────────────────────────────────────────────────

(defn- unfold-without
  "The model definitions a proof about `decl` unfolds, but the lifted fns' and what they reach."
  [decl lifts]
  (let [env (a/env)
        drop (set (mapcat (fn [{:keys [callee]}] (cons callee (map str (proof/user-model-defs env callee)))) lifts))]
    (vec (cons (symbol (str decl)) (map symbol (remove drop (map str (proof/user-model-defs env decl))))))))

(defn script
  "The tactics that prove law model `n`'s conformance with the context's lemmas, or nil when
  none speaks of a fn its model calls (`uses`)."
  [n]
  (when-let [[lifts insts] (uses n)]
    (doseq [m (cons (str n) (distinct (map (comp model-name first) insts)))
            :let [{:keys [codecs ret-codec]} (b/info m)]]
      (proof/prepare! (str m ".clj") codecs ret-codec))
    (let [s (symbol proof/simp-set)
          eqs (mapv (comp symbol :eq) lifts)
          pairs (mapv (fn [[p t]] [p t]) (:pairs (b/info n)))
          unfold (into (unfold-without (str n ".clj") lifts) eqs)
          hyps (map-indexed (fn [i [thm args]] [(symbol (str hyp-prefix i)) thm args]) insts)
          tail (proof/compute-script pairs unfold)
          main (list 'all_goals (list 'simp (conj unfold s)))]
      (vec (concat
            (for [[h thm args] hyps] (list 'have h := (list* (symbol thm) args)))
            (for [[h thm _] hyps]
              (list 'try (list 'simp (conj (into (unfold-without (str (model-name thm) ".clj") lifts) eqs) s) 'at h)))
            (mapcat (fn [t] (if (= t main) [t '(repeat (clj_model_hyp_split))] [t])) tail))))))

;; ── The check's lemmas ──────────────────────────────────────────────────────────────────

(defn prove!
  "Law model `n` proved by the context's lemmas, when one speaks of a fn its model calls:
  :proved, or nil when none does or the script fails (the law is then tried as if there were
  none). Not for throw mode's models, which the lemmas' theorems do not speak of."
  [n]
  (try (when-let [s (script n)] (b/prove-conforms! n s))
       (catch Throwable t
         (when (config/budget-error? t) (throw t))
         nil)))

(defn usable?
  "May lemma result r, of outcome o, be cited by the laws after it? Only when the kernel checked
  it, with no assumption (:assumes) and not in throw mode, and writ did not refute it: a lemma
  that failed, or was only tested, is no theorem."
  [r o]
  (boolean (and (evidence/lemma? r) (= :checked (:kernel o)) (not (:assumes o)) (not (:mode o))
                (not= :failed (:status r)))))

(def ^:private retried
  "The reasons a lemma not checked is tried again once another lemma is admitted."
  #{:script-failed :budget :timeout :open-record})

(defn outcomes
  "{index outcome} of the lemmas among results, f the outcome of one, each admitted for the
  checks after it once the kernel checks it (`admit!`). A lemma may cite another, in any
  order: the ones not checked are tried again while another is admitted, so the outcome does
  not depend on the order the proof namespace states them in."
  [f results]
  (loop [pending (filterv #(evidence/lemma? (nth results %)) (range (count results))) done {}]
    (let [[done' left admitted]
          (reduce (fn [[d p n] i]
                    (let [r (nth results i)
                          o (f r)]
                      (if (usable? r o)
                        (do (admit! (:law r) (:prop r) (:theorems o)) [(assoc d i o) p (inc n)])
                        [(assoc d i o) (cond-> p (retried (:reason o)) (conj i)) n])))
                  [done [] 0] pending)]
      (if (or (empty? left) (zero? admitted))
        done'
        (recur left done')))))

(defn context-for
  "The lemma context of spec `spec-ns`'s check of results, with the fns' signatures anns
  ({qualified-fn {:params [T…] :ret T}}, else read from the spec, qualified by its target);
  nil when results have no lemma."
  [spec-ns results anns]
  (when (some evidence/lemma? results)
    (context (or anns
                 (try (let [e ((requiring-resolve 'writ.spec.instrument/entry) spec-ns nil)]
                        (into {} (for [[f sig] (:anns e)] [(symbol (str (:target e)) (name f)) sig])))
                      (catch Throwable _ {})))
             spec-ns)))
