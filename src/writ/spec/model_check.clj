(ns writ.spec.model-check
  "Model checking a behaviour spec's invariants: the search (writ.spec.model-search) runs in
  Jolt, untrusted, as proof search does, and its verdicts are certified.

  `(model-check {...})` in a behaviour spec asks for it.  Each `invariant` of the spec is
  checked in every state the runs reach from the initial states:

    :violated      a state breaks it: the shortest run to it, an EDN writ.trace replayed
                   against the spec (each event by its `on`, each step by its code, run
                   again) before it is reported
    :proved        the search saw every state and the reachable set R is a certificate:
    :tested        writ's laws, `g#model:inv:...`, say the first step's inputs meet the
                   invariant, and every transition of the graph from a state of R reaches a
                   state of R that meets it.  They are #104's obligations
                   (writ.spec.behaviour-induction) for the invariant strengthened by
                   membership of R, so writ's kernel checks that they make it hold of every
                   reachable state (writ.lean.reachable, `holds%`), over the same transition
                   system.  Its verdict rests on the routing laws as #104's does.
    :inconclusive  a bound cut the search (:max-steps, :max-states, a state constraint that
                   left out a successor): the invariant holds of the states seen
    :unproved      what the certificate cannot state (a fork whose branches update the vars,
                   a nested spec in a spec with vars or whose :out shape is no finite type, a
                   step with no type for the first step's law), a law of it that failed, a
                   search the spec gave nothing to start from, or a state that breaks it
                   reached only through a nested spec's interface; with the reason

  The certificate, as Veil's model checker would have it (Apache-2.0, Veil/Core/Tools/
  ModelChecker/TransitionSystem.lean, Synthesizer/Soundness.lean: invariant_of_inductive),
  is the reachable set as an inductive invariant: Init ⊆ R, R closed under Next, Inv on R.
  The first step's position is all of its carrier (so Init ⊆ R is the first step's law over
  its type, as #104 states it); every other position's R is the finite set the search
  found, one value per position held by a var (writ.spec.model-states) that the model makes
  a single kernel constant every law reads, and membership is Clojure's `=` (with its fast
  path for the same term).  R is a vector of blocks of :chunk states; a transition's
  obligation is one fn of [nb i] (writ.spec.model-states/obligation), that R has nb blocks
  and the obligation holds of every state of block i, and its law for block i is a call of
  it.  With the kernel, the certificate G.mc (writ.lean.reachable/certificate!, built over
  the laws' theorems: `kernel-certificates`) discharges each obligation of the system by
  its own laws, a transition's as `forall i < nb`, so the kernel checks that every block
  has its law; without it `coverage-problems` does.  Membership up
  to `=` takes a state the code builds otherwise (a list for a vector) as the one R holds;
  the search keys states so that it never merges two such, so each one it reached is in R.

  Steps at once (writ-c7d.28).  The search runs every interleaving of an `all`'s branches
  (writ.spec.model-search), a state there being the branch that moved last, at its step
  with its value, and where the others are.  R at a position holds each value (and vars)
  once, whichever branches' positions it came with.  The certificate states the
  induction's transitions: the fork's, from the step that forks to each branch's first
  step; each branch's edges; and the join's, from the step that forks to the step after
  the join, the branches run in turn (writ.spec.behaviour/join-hops), its hints the states
  the search reached out of the fork.  Where the branches are pure and leave the vars
  alone (else unstated, as the induction has it), each state of an interleaving is a
  branch's own state, so these are the transitions of every state a run is in.  An `any`
  goes on from each of its steps as the winner.  A nested spec moves as its interface
  allows: every value of the shape its :out gives an outcome, a finite type, so its law
  is over those values (`:binder-values`), and rests on the nested spec's check
  (:relies).  A state that breaks an invariant reached that way is :violated only when
  each nested move on its run is one the nested spec's own runs make (`interface-only`)."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.evidence :as evidence]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-env :as benv]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-induction :as ind]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.check-scope :as scope]
            [writ.spec.liveness-par :as par]
            [writ.spec.model-search :as ms]
            [writ.spec.model-states :as ss]
            [writ.trace :as trace]))

;; --- what the spec asks ----------------------------------------------------------------------

(defn options
  "The spec's `model-check` options, or nil when it declares none."
  [e]
  (last (:behaviour-model-checks e)))

(defn declared?
  "Does behaviour spec e ask for model checking?"
  [e]
  (boolean (seq (:behaviour-model-checks e))))

(def default-chunk
  "The states of R one certificate law ranges over."
  64)

(defn- arity [p] (when (and (seq? p) (= 'fn (first p)) (vector? (second p))) (count (second p))))

(defn- sym-vars [vs] (into {} (for [[k v] vs] [(symbol (name k)) v])))

(defn- constraint-fn
  "The spec's state constraint as (fn [step value vars]).  Its form is a predicate, (fn [s]
  ..) or (fn [s v] ..), v the vars by name, of every state; or a map {step predicate} that
  constrains the states at the steps it names, the rest free.  A predicate that throws on
  a state is an error of the spec's, reported, not a state left out."
  [spec-ns form]
  (when form
    (let [one (fn [p] (let [f (brun/pred-fn (symbol spec-ns) p)]
                        (fn [x vs]
                          (try (if (= 2 (arity p)) (f x (sym-vars vs)) (f x))
                               (catch Throwable t
                                 (throw (ex-info (str "the state constraint " (pr-str p) " throws on " (pr-str x)
                                                      ": " (ex-message t))
                                                 {::ms/refused true} t)))))))]
      (if (map? form)
        (let [fs (into {} (for [[step p] form] [step (one p)]))]
          (fn [step x vs] (if-let [f (get fs step)] (f x vs) true)))
        (let [f (one form)] (fn [_ x vs] (f x vs)))))))

;; --- the invariants at a state ---------------------------------------------------------------

(defn breach
  "The first position of state {:step :value :vars :par} where an invariant of e breaks, as
  {:step :value :vars :broken [name ..]}, or nil.  Inside a fork the state is where every
  branch is: each branch at a step is held to the invariants there, with the vars as they
  are now, which another branch's step may have changed; a branch waiting at the join is
  at no step of its own (an invariant names no join, and one of every step skips joins)."
  [spec-ns e {:keys [step value vars par]}]
  (let [at (if par
             (for [{b :step v :v} (:bs par) :when b] [b v])
             [[step value]])]
    (first (for [[s x] at
                 :when (not (bgraph/join-step? s))
                 :let [bad (vec (for [inv (ind/invariants e)
                                      :when (seq (ind/preds-at inv s))
                                      :when (not (try (ind/meets? spec-ns inv s x (sym-vars vars)) (catch Throwable _ false)))]
                                  (:name inv)))]
                 :when (seq bad)]
             {:step s :value x :vars vars :broken bad}))))

(defn broken
  "The invariants of e that state {:step :value :vars :par} breaks, by name (breach)."
  [spec-ns e st]
  (vec (:broken (breach spec-ns e st))))

;; --- the search, once per spec --------------------------------------------------------------

(def ^:private searched
  ;; outside a check; a check keeps its searches in its own scope (writ.spec.check-scope)
  (atom {}))

(defn- searches [] (or (scope/cache ::searched {}) searched))

(defn search
  "The search of spec-ns's spec e for its model check: the state graph, stopped at the first
  state that breaks an invariant; or {:refused why}.  Kept per spec and options, as the
  laws and the summary both read it, and while the target's code is the same: a fn
  redefined, or one the check wraps, is searched again."
  [spec-ns e]
  (let [o (options e)
        k [(symbol spec-ns) o (ind/invariants e) (:behaviour-graph e) (:behaviour-ons e)]
        code (ms/code-of (:target e))
        cache (searches)
        [code' g] (get @cache k)]
    (if (and g (= code code'))
      g
      (let [r (try (ms/explore spec-ns (assoc (select-keys o [:inputs :max-steps :max-states :max-heartbeats :timeout-ms])
                                              :constraint (constraint-fn spec-ns (:constraint o))
                                              :goal #(seq (broken spec-ns e %))))
                   (catch clojure.lang.ExceptionInfo x
                     (if (::ms/refused (ex-data x)) {:refused (ex-message x)} (throw x))))
            ;; the model check's budget is the spec's to raise, not the check's :search
            r (cond-> r
                (= :heartbeats (get-in r [:termination :limit]))
                (update-in [:termination :why] str/replace "(:search {:max-heartbeats n} raises it)"
                           "(`model-check` {:max-heartbeats n} raises it)")
                (= :wall-clock (get-in r [:termination :limit]))
                (update-in [:termination :why] str/replace "(:search {:timeout-ms n} raises it)"
                           "(`model-check` {:timeout-ms n} raises it)"))]
        ;; one search per spec: the last code's
        (swap! cache assoc k [code r])
        r))))

(defn bound
  "Why graph g does not hold every reachable state, or nil when it does."
  [g]
  (let [{:keys [kind depth max why]} (:termination g)]
    (cond (= :reached-depth-bound kind) {:kind kind :why (str "the search stopped at --max-steps " depth)}
          (= :max-states kind) {:kind kind :why (str "the search stopped at " max " states")}
          (= :open kind) {:kind kind :why why}
          (pos? (:constrained g)) {:kind :state-constraint
                                   :why (str "the state constraint left out " (:constrained g) " successors")})))

;; --- the certificate ------------------------------------------------------------------------

(defn- as-r
  "State st as a membership predicate compares it: its value, or [value vars]."
  [e st]
  (if (seq (bvars/declared e)) [(:value st) (:vars st)] (:value st)))

(def ^:private reach-sets
  ;; [g k R] of the R built lately: one value per search, position and chunk, so its var
  ;; (writ.spec.model-states/shared) is interned once however often the certificate is stated
  (atom ()))

(defn- reach-cache [] (or (scope/cache ::reach-sets ()) reach-sets))

(defn r-at
  "R at position p of g: the states there in blocks of `chunk` (model-states), without, when
  drop?, those whose vars are as they start (vs0; J at the first step takes them in by the
  vars alone).  {:R sym :nb blocks :states [st ..] :index {state-id [block k]}}."
  [e g p chunk drop? vs0]
  (let [k [p chunk drop? vs0]]
    (or (some (fn [[g' k' r]] (when (and (identical? g g') (= k k')) r)) @(reach-cache))
        (let [all (filterv #(and (= p (:step %)) (not (and drop? (= vs0 (:vars %))))) (:states g))
              ;; the states at p of a fork's branch come once per position of the other
              ;; branches: R holds each value (and vars) once, the first state with it
              ;; standing for the rest
              rk #(ms/state-key (as-r e %))
              sts (vec (vals (reduce (fn [m st] (if (contains? m (rk st)) m (assoc m (rk st) st)))
                                     (array-map) all)))
              sts (vec (sort-by :id sts))
              at (into {} (map-indexed (fn [i st] [(rk st) [(quot i chunk) (rem i chunk)]]) sts))
              rv (ss/blocks chunk (map #(as-r e %) sts))
              r {:R (ss/shared rv) :nb (count rv) :states sts
                 :index (into {} (for [st all] [(:id st) (at (rk st))]))}]
          (swap! (reach-cache) #(take 32 (cons [g k r] %)))
          r))))

(defn member-pred
  "Membership of R (its var `R`) at position p, as a predicate (fn [s] ..), or (fn [s v] ..)
  with vars, v the vars by name: :scan R's blocks, :witness the [block index] pairs a
  law binds to js__m (writ.spec.model-states), or :witness-set the set of their states the
  law binds to ws__m.  At the first step there is none without
  vars (any value is a state there); with vars, a state there has the vars as they start
  (vs0), or is one of R's."
  [e R first? vs0 how]
  (let [vars? (seq (bvars/declared e))
        x (if vars? '[s__m v__m] 's__m)
        in-r (cond first? (ss/scan R x)
                   (= :witness how) (ss/witness R x)
                   (= :witness-set how) (ss/witness-in-set x)
                   :else (ss/scan R x))]
    (cond (and first? (not vars?)) nil
          first? (list 'fn '[s__m v__m] (list 'clojure.core/or (list 'clojure.core/= 'v__m (list 'quote vs0)) in-r))
          vars? (list 'fn '[s__m v__m] in-r)
          :else (list 'fn '[s__m] in-r))))

(defn- joined-ids
  "The ids of the states graph g reaches from state id through the states of a fork's
  branches (:par), to the first state out of them: where a join's transition from the
  fork's step goes."
  [g succs id]
  (loop [q [id] seen #{id} out []]
    (if-let [i (first q)]
      (let [ws (remove seen (map :to (get succs i)))
            par? #(:par (nth (:states g) %))]
        (recur (into (subvec q 1) (filter par? ws)) (into seen ws) (into out (remove par? ws))))
      out)))

(defn- hints
  "Per state of source set src, the [block index] in target set dst of its successors by
  transition tr: a join's, the states out of the fork its step starts."
  [g src dst tr]
  (let [succs (group-by :from (:edges g))
        next-of (if (= :join (:kind tr))
                  #(joined-ids g succs %)
                  #(map :to (get succs %)))]
    (mapv (fn [st] (vec (distinct (keep (:index dst) (next-of (:id st)))))) (:states src))))

(defn unstated
  "Why the model checker cannot state transition tr's law, or nil."
  [{:keys [e] :as ctx} first-step tr]
  (cond
    (ind/interleaving-unstated ctx tr) (ind/interleaving-unstated ctx tr)
    (and (= :nested (:kind tr)) (nil? (ms/nested-values (:from tr) (:o tr))))
    (str "`" (:from tr) "` is a nested spec whose :out gives " (:o tr) " a shape that is no finite type, "
         "so R cannot hold every value its interface allows")
    (and (= first-step (:from tr)) (not (:inputs (options e))) (nil? (ind/carrier-of ctx first-step)))
    (str "the first step `" first-step "` has no type its inputs range over (give it an ann of one parameter)")
    ;; a domain's obligation binds no parameter: one from Int or Nat stays unstated here
    (and (= :env (:kind tr)) (some (fn [[_ f]] (contains? '#{Int Nat} f)) (:with tr)))
    (benv/transition-unstated e tr)
    (= :par-env (:kind tr)) (benv/transition-unstated e (:env tr))))

(defn- resolved-sets [{:keys [spec-ns]} tr]
  (if (= :par-env (:kind tr))
    (update tr :env #(benv/resolved-sets spec-ns %))
    (benv/resolved-sets spec-ns tr)))

;; --- a fork whose branches update the vars: its interleavings (writ-c7d.14) -----------------

(defn par-forks
  "The `all` forks of ctx's spec the certificate states as their interleavings: those whose
  branches update the vars (or may), so that a branch's state changes as another moves,
  and those with an event from outside at a branch's step.
  Their positions are where every branch is (writ.spec.liveness-par), as the ranks have
  them; the other forks keep the branches' own positions."
  [{:keys [e] :as ctx}]
  (let [env-steps (set (map :from (benv/transitions e)))]
    (filterv #(or (and (seq (bvars/declared e)) (ind/fork-updates? ctx (:from %) (:o %)))
                  ;; an event at a branch's step moves the branch as the others wait
                  (some env-steps (apply concat (:regions %))))
             (par/forks e))))

(defn- par-position
  "The fork position (writ.spec.liveness-par) of search state par, a fork of fs; nil for
  one of another fork."
  [fs {:keys [join bs at]}]
  (when-let [f (first (filter #(= join (:j %)) fs))]
    (par/position f (mapv #(if (:member %) [(:member %) (:o %)] (:step %)) bs) at)))

(def ^:private lifts (atom ()))

(defn lifted
  "Graph g with each state inside a fork of fs at the fork's position, its value the vector
  of its branches' values: the states of the certificate's R there.  g when fs is empty."
  [g fs]
  (if (empty? fs)
    g
    (or (some (fn [[g' fs' l]] (when (and (identical? g g') (= fs fs')) l)) @lifts)
        (let [l (update g :states
                        (fn [sts] (mapv (fn [st] (if-let [p (some->> (:par st) (par-position fs))]
                                                   (assoc st :step p :value (mapv :v (get-in st [:par :bs])))
                                                   st))
                                        sts)))]
          (swap! lifts #(take 8 (cons [g fs l] %)))
          l))))

(defn- par-preds
  "The invariant inv at fork position p, as predicates of the vector of the branches'
  values (and the vars): its predicates at each branch's step, of that branch's value."
  [inv p]
  (let [ts (for [[i s] (map-indexed vector (:cs p)) :when (symbol? s)
                 pr (ind/preds-at inv s)]
             (bh/apply-pred pr [(list 'clojure.core/nth 's__par i) 'v__par] 1))]
    (when (seq ts) [(list 'fn '[s__par v__par] (if (next ts) (cons 'and ts) (first ts)))])))

(defn- preds-at
  "Invariant inv's predicates at position p, a step, an outcome or a fork's position."
  [inv p]
  (if (par/par? p) (par-preds inv p) (ind/preds-at inv p)))

(defn transitions-of
  "The transitions the certificate states: the induction's, those of each fork of fs given
  as its interleavings instead (writ.spec.liveness-par: its entry, and each branch's step
  or event from each position)."
  [{:keys [e] :as ctx} fs]
  (if (empty? fs)
    (ind/transitions ctx)
    (let [joins (set (map :j fs))
          enters (set (map (juxt :from :o) fs))
          on-branch (set (mapcat #(apply concat (:regions %)) fs))]
      (vec (concat
             (keep (fn [tr]
                     (cond (and (= :join (:kind tr)) (contains? joins (:join tr))) nil
                           (and (= :fork (:kind tr)) (contains? enters [(:from tr) (:o tr)])) nil
                           ;; an agent's action inside a branch is no move the fork's positions have
                           (contains? on-branch (:from tr))
                           (when (= :agent (:kind tr))
                             (assoc tr :unstated (str "agent `" (:agent tr) "` may run its actions inside the fork's branches, which its"
                                    " interleavings do not state yet")))
                           :else tr))
                   (ind/transitions ctx))
             (filter #(contains? joins (:j (:fork %))) (par/transitions e)))))))

(defn positions-of
  "The positions invariant inv's certificate claims: the induction's, a step of a fork of fs
  replaced by the fork's positions."
  [e inv fs]
  (let [on-branch (set (mapcat #(apply concat (:regions %)) fs))]
    (vec (concat (remove on-branch (ind/claimed-positions e inv)) (mapcat par/positions-of fs)))))

(defn- law-name [ctx inv & parts] (symbol (apply str (:gname ctx) "#model:" (:name inv) parts)))

(defn- cert-law [ctx inv suffix prop explain]
  {:name (law-name ctx inv suffix) :kind :certificate
   :oid (str "behaviour.model." (:gname ctx) "." (:name inv) (str/replace suffix ":" "."))
   :prop prop :explain explain :certificate true :invariant (:name inv)})

(defn block-laws
  "The laws of transition tr over each block of R at its start src ({:R :nb}): R has nb
  blocks, and the obligation holds of each state of block i.  The obligation is one fn of
  [nb i] for the transition (writ.spec.model-states/obligation), each law a call of it, so
  the kernel translates it once; the law carries it as :defs {sym form}, which the check
  defines.  In a spec with vars the law is the fn's body at nb and i (the kernel reads the
  vars' state in a law's own body, writ.lean.clj-model.state).  Each law carries
  :template, the fn of [n__m i__m] whose body at nb and i it is, for the kernel's
  certificate (kernel-certificates).  An empty R: the law that it is."
  [{:keys [ctx chunk g target law where Jw-of kws]} tr src suffix]
  (let [{:keys [R nb]} src
        hs (hints g src (target (:to tr)) tr)
        H (ss/shared-by-value (mapv vec (partition-all chunk hs)))
        ;; a state with many successors looks them up in a set of its hinted states
        wide? (< ss/wide (reduce max 0 (map count hs)))
        Jw (Jw-of (if wide? :witness-set :witness))
        tr' (resolved-sets ctx tr)
        ys (when (= :nested (:kind tr)) {:binder-values (ms/nested-values (:from tr) (:o tr))})]
    (if (zero? nb)
      [(assoc (law tr suffix (ss/count-form R 0) (where tr)) :blocks 0)]
      (let [{:keys [sym form]} (ss/obligation (:spec-ns ctx) R
                                              (ind/obligation-prop ctx Jw tr' (merge {:domain-form (ss/block-form R 'i__m kws H)
                                                                                      :extra '[js__m]}
                                                                                     (when wide? {:bind (ss/witness-binding (:R (target (:to tr))))})
                                                                                     ys)))
            inline? (seq (bvars/declared (:e ctx)))
            template (if inline? form (list 'fn '[n__m i__m] (list sym 'n__m 'i__m)))]
        (vec (for [i (range nb)]
               (cond-> (assoc (law tr (str suffix (when (< 1 nb) (str "." (inc i))))
                                   (walk/postwalk-replace {'n__m nb 'i__m i} (nth template 2))
                                   (where tr))
                              :block i :blocks nb :template template)
                 (not inline?) (assoc :defs {sym form}))))))))

(defn first-step-laws
  "The laws of tr from the first step without :inputs: over its carrier, and with initial
  vars vs0, over each block of R there again."
  [{:keys [ctx inv J at law vs0] :as k} tr]
  (let [src (at (:from tr) true)]
    {:tr tr
     :nb (when vs0 (:nb src))
     :laws (cond-> [(law tr "" (if vs0
                                 (ind/obligation-prop ctx J (resolved-sets ctx tr) {:vars vs0})
                                 (ind/obligation-prop ctx J (resolved-sets ctx tr)))
                         (str "from any input of the first step `" (:from tr) "` that meets invariant `" (:name inv)
                              "`, the transition " (:id tr) " must reach a state the search reached, that meets it"))]
             vs0 (into (block-laws k tr src ".again")))}))

(defn certificate
  "The laws of invariant inv's certificate from graph g: {:init law :transitions [{:tr :nb
  :laws [..]} | {:tr :unstated why}]}; a law over a block of R carries :block."
  [{:keys [e] :as ctx} inv g0]
  (let [first-step (ffirst (:behaviour-graph e))
        vs0 (ms/initial-vars e)
        chunk (or (:chunk (options e)) default-chunk)
        fs (par-forks ctx)
        g (lifted g0 fs)
        ps (positions-of e inv fs)
        claimed (set ps)
        at (fn [p drop?] (r-at e g p chunk drop? vs0))
        target (fn [p] (at p (= p first-step)))
        J-of (fn [how] (let [A (into {} (for [p claimed] [p (member-pred e (:R (target p)) (= p first-step) vs0 how)]))]
                         (fn [p] (vec (concat (preds-at inv p) (when-let [a (get A p)] [a]))))))
        J (J-of :scan)
        k {:ctx ctx :inv inv :g g :chunk chunk :vs0 vs0 :at at :target target :J J :Jw-of J-of
           :kws (map (comp keyword str first) (bvars/declared e))
           :law (fn [tr suffix prop explain]
                  (cond-> (cert-law ctx inv (str ":" (:id tr) suffix) prop explain)
                    ;; a nested spec's transition is about its interface: it holds as that
                    ;; spec's own check does, which a check of this one runs
                    (= :nested (:kind tr)) (assoc :relies #{(:from tr)})))
           :where (fn [tr] (str "from each state the search reached at `" (:from tr) "`, the transition " (:id tr)
                                " must reach one at " (pr-str (:to tr)) " that it reached too, and that meets invariant `"
                                (:name inv) "`"))}]
    {:positions ps
     :init (when (seq (J first-step))
             (cert-law ctx inv ":init" (ind/init-prop ctx J)
                       (str "the first step's inputs, with the vars as the target's source gives them, must meet invariant `"
                            (:name inv) "`")))
     :transitions
     (vec (for [tr (transitions-of ctx fs)
                :when (claimed (:to tr))
                :let [why (unstated ctx first-step tr)]]
            (cond
              why {:tr tr :unstated why}
              (and (= first-step (:from tr)) (not (:inputs (options e)))) (first-step-laws k tr)
              :else (let [src (at (:from tr) false)]
                      {:tr tr :nb (:nb src) :laws (block-laws k tr src "")}))))}))

(defn coverage-problems
  "Why the laws of certificate c do not range over all of R at each transition's start:
  a block without its law, or one with two."
  [{:keys [transitions]}]
  (for [{:keys [tr nb laws]} transitions
        :when (and nb (not (ss/covers? laws nb)))]
    (str "the laws of transition " (:id tr) " do not range over each of the " nb " blocks of R at `" (:from tr) "` once")))

;; --- the laws a check runs ------------------------------------------------------------------

(defn- ctx-of [spec-ns e] (assoc (bh/law-ctx e) :spec-ns spec-ns))

(defn- complete? [g] (not (or (:refused g) (bound g) (= :found (get-in g [:termination :kind])))))

(defn- system-name-of [e inv] (str (:target e) "." (:name inv)))

(defn- discharge
  "What discharges a transition's obligation, from its certificate entry {:tr :laws}: its
  blocks' laws, each its :template at n and i, as {:blocks {:template t :n n :laws [name
  ..]}} in the blocks' order, and any other law of it as {:laws [name]}."
  [{:keys [laws]}]
  (let [{bs true others false} (group-by #(contains? % :block) laws)]
    (cond-> (vec (for [l others] {:laws [(:name l)]}))
      (seq bs) (conj {:blocks {:template (:template (first bs)) :n (:blocks (first bs))
                               :laws (mapv :name (sort-by :block bs))}}))))

(defn define-law-fns!
  "Define the fns laws call that the certificate makes for them (a law's :defs {sym form}:
  a transition's obligation), each form qualified as the check reads a law (qualify) and
  run as it runs one (run)."
  [laws spec-ns qualify run]
  (doseq [[sym form] (distinct (mapcat :defs laws))]
    (let [qf (qualify form)]
      (ss/define! sym qf spec-ns #(run qf)))))

(defn- qualified-templates
  "Discharge parts ps with each blocks' :template qualified (qualify)."
  [qualify ps]
  (mapv #(cond-> % (:blocks %) (update-in [:blocks :template] qualify)) ps))

(defn discharges
  "What discharges each transition's obligation of certificate transitions ts (discharge),
  its blocks' :template as templates gives it."
  [templates ts]
  (mapv (comp templates discharge) ts))

(defn templates-of
  "A certificate's parts with each blocks' :template qualified (qualify)."
  [qualify]
  #(qualified-templates qualify %))

(defn- certificates-of
  "Per invariant of spec-ns's e whose search saw every state and whose transitions are all
  stated, its certificate as the kernel builds it: {:key name :G system :ps :ts :hyps},
  hyps per obligation of the system (the first step's, then each transition's) what
  discharges it, a transition's blocks with their template as templates gives them."
  [spec-ns e templates]
  (when (and (declared? e) (seq (ind/invariants e)))
    (let [g (search spec-ns e)
          ctx (ctx-of spec-ns e)]
      (when (complete? g)
        (vec (for [inv (ind/invariants e)
                   :let [{:keys [init transitions positions]} (certificate ctx inv g)
                         ts (mapv #(select-keys (:tr %) [:from :to]) transitions)]
                   :when (not-any? :unstated transitions)]
               {:key (:name inv)
                :G ((requiring-resolve 'writ.lean.reachable/system-name) (system-name-of e inv) [positions ts])
                :ps positions :ts ts
                :hyps (into [(if init [{:laws [(:name init)]}] [])]
                            (map (comp templates discharge) transitions))}))))))

(defn kernel-certificates
  "The certificates of spec-ns's e's invariants the kernel builds over the laws' theorems
  (writ.lean.reachable/certificate!), for the invariants whose search saw every state and
  whose transitions are all stated: [{:key name :G system :ps :ts :hyps}], hyps per
  obligation of the system (the first step's, then each transition's) what discharges it,
  a transition's blocks by their template, read as the check reads a law (qualify)."
  [spec-ns e qualify]
  (certificates-of spec-ns e (templates-of qualify)))

(defn obligation-parts
  "A certificate's hyps (kernel-certificates) as its kernel evidence records them: per
  obligation, its parts, {:laws [name ..]} or {:blocks n :laws [name ..]}."
  [hyps]
  (mapv (fn [parts] (mapv #(if-let [b (:blocks %)] {:blocks (:n b) :laws (:laws b)} {:laws (:laws %)}) parts))
        hyps))

(defn certificate-shapes
  "What a check of spec-ns's e certifies by the kernel, as a bundle's kernel evidence must
  record it: [{:invariant name :system G :obligations parts}] (obligation-parts)."
  [spec-ns e]
  (vec (for [{:keys [key G hyps]} (certificates-of spec-ns e identity)]
         {:invariant key :system G :obligations (obligation-parts hyps)})))

(defn spec-laws
  "The laws of spec-ns's e's model check: per invariant the search saw every state for, its
  certificate's laws; [] for a spec that asks for none."
  [spec-ns e _opts]
  (if-not (and (declared? e) (seq (ind/invariants e)))
    []
    (let [g (search spec-ns e)
          ctx (ctx-of spec-ns e)]
      (if-not (complete? g)
        []
        (vec (for [inv (ind/invariants e)
                   :let [{:keys [init transitions]} (certificate ctx inv g)]
                   law (concat (when init [init]) (mapcat :laws transitions))]
               law))))))

;; --- a violation's trace, replayed ----------------------------------------------------------

(defn- key-of [{s :step x :value vs :vars par :par}]
  (cond-> [s (ms/state-key x) (ms/state-key vs)] par (conj (ms/state-key par))))

(defn replay-problem
  "Why the run of graph g to state id does not replay: each move, taken again from the state
  before it (an event by the spec's `on`, a step by its code, run again), must give the state
  after it; nil when every move does."
  [spec-ns g id]
  (let [{:keys [m refs]} (ms/machine spec-ns)
        st #(nth (:states g) %)]
    (first (for [[a b] (partition 2 1 ((:chain g) id))
                 :let [{s :step x :value vs :vars par :par} (st a)
                       ms (ms/moves-of m refs brun/default-depth s [x vs par])
                       to (when (vector? ms) (set (for [{[s' [x' vs' par']] :to} ms]
                                                    (key-of {:step s' :value x' :vars vs' :par par'}))))]
                 :when (not (contains? to (key-of (st b))))]
             (str "the move from state " a " at `" s "` to state " b " is not one the spec takes again")))))

(defn interface-only
  "Why the run of graph g to state id is not shown to be a run of the code: a move of a
  nested spec in it that the search took by its interface, which the nested spec's own runs
  from that value do not make; nil when each such move is one they make."
  [spec-ns g id]
  (let [{:keys [m]} (ms/machine spec-ns)
        st #(nth (:states g) %)]
    (first (for [[a b] (partition 2 1 ((:chain g) id))
                 :let [{s :step x :value vs :vars par :par} (st a)]
                 :when (and (nil? par) (symbol? s) (bgraph/nested? s))
                 :let [to (set (for [{[s' [x' vs' par']] :to} (ms/run-moves m s x brun/default-depth vs)]
                                 (key-of {:step s' :value x' :vars vs' :par par'})))]
                 :when (not (contains? to (key-of (st b))))]
             (str "the state is reached through `" s "` as its interface allows, from " (pr-str x)
                  ", which its own runs from that value do not give")))))

(defn violation-trace
  "The shortest run of g to state id, as a writ.trace of kind :violation."
  [spec-ns g id meta]
  (trace/trace (merge {:source :model-check :kind :violation :spec (symbol spec-ns) :reachable true
                       :states (count (:states g))}
                      meta)
               (trace/states-of ((:path g) id))
               {:vars (:vars g)}))

;; --- the verdicts ---------------------------------------------------------------------------

(defn- status-of [r] (:status r))

(defn- decided? [r] (contains? #{:proved :evaluated :tested} (status-of r)))

(defn- proved?
  "Is law result r proved: by writ (or decided by evaluation), or by the kernel though writ
  only tested it?"
  [r]
  (or (contains? #{:proved :evaluated} (status-of r)) (evidence/kernel-checked? r)))

(defn- search-summary
  "The verdict of invariant inv the search alone decides: a violation, a bound, a refusal;
  nil when the certificate decides it."
  [spec-ns e g inv]
  (let [found (when (= :found (get-in g [:termination :kind])) (get-in g [:termination :id]))
        at (when found (nth (:states g) found))]
    (cond
      (:refused g) {:verdict :unproved :why (:refused g)}
      (and at (some #{(:name inv)} (broken spec-ns e at)))
      (if-let [why (replay-problem spec-ns g found)]
        {:verdict :unproved :why (str "the search found a state that breaks it, but its run does not replay: " why)}
        (if-let [why (interface-only spec-ns g found)]
          {:verdict :unproved :why (str "the search found a state that breaks it, but not on a run of the code: " why)}
        {:verdict :violated :trace (violation-trace spec-ns g found {:invariant (:name inv) :replayed true
                                                                     :breaks (select-keys (breach spec-ns e at) [:step :value :vars])})}))
      at {:verdict :inconclusive :why (str "the search stopped at a state that breaks "
                                           (str/join ", " (map #(str "`" % "`") (broken spec-ns e at))))}
      (bound g) {:verdict :inconclusive :why (:why (bound g)) :bound (:kind (bound g))})))

(defn- threw
  "What law result r threw, \"threw: ..\", or nil: a law that threw (out of memory, say) is
  no evidence R is not closed."
  [r]
  (or (some->> (:error r) (str "threw: "))
      (some (fn [[_ d]] (when (and (string? d) (str/starts-with? d "threw:")) d)) (:detail r))))

(defn- law-problems
  "Why the certificate's law results rs do not prove it, one reason each."
  [rs]
  (let [failed? #(= :failed (status-of %))]
    (concat
      (for [r rs :when (and (failed? r) (not (threw r)))]
        (str (:law r) " fails: R, the states the search reached, is not closed"
             " under the transition, or a state of it breaks the invariant"))
      (for [r rs :when (and (failed? r) (threw r))]
        (str (:law r) " is not decided: it " (str/replace-first (threw r) #"^threw:" "throws:")))
      (for [r rs :when (not (or (decided? r) (failed? r)))]
        (str (:law r) " is not decided")))))

(defn- kernel-verdict
  "The kernel's check of invariant inv's certificate: its holds% and its certificate G.mc,
  which the kernel built over the laws' theorems in their session (opts'
  ::kernel, by invariant: writ.lean.clj-model.laws/check-laws), and every routing law it
  rests on kernel-checked; or why not.  Which law discharges which obligation, and that a
  transition's blocks each have their law, the kernel checks in G.mc."
  [inv basis blocked opts]
  (let [c (get (::kernel opts) (:name inv))
        unchecked (remove #(= :kernel-checked (:kernel %)) (:laws basis))]
    (cond (seq blocked) {:status :not-checked :reason (first blocked)}
          (nil? c) {:status :not-checked :reason "the kernel built no certificate"}
          (not= :kernel-checked (:status c)) c
          (seq unchecked)
          (assoc c :status :not-checked
                 :reason (str "the kernel checks the certificate (" (:certificate c) ") and holds% (" (:theorem c)
                              "), but not every routing law it rests on: " (str/join ", " (map :law unchecked))))
          :else c)))

(defn- certificate-summary
  "The verdict of invariant inv from its certificate's law results (by name) and the routing
  basis, and the kernel's, when opts ask for it."
  [ctx inv g by-name basis opts]
  (let [{:keys [init transitions] :as c} (certificate ctx inv g)
        laws (concat (when init [init]) (mapcat :laws transitions))
        rs (map #(get by-name (:name %)) laws)
        ;; from the :inputs given, R is closed, but the runs from the first step's other
        ;; inputs are not searched: what holds is of these runs, not of the spec's
        from-inputs (when (:inputs (options (:e ctx)))
                      [(str "the search started from the :inputs given, not from every input of the first step `"
                            (ffirst (:behaviour-graph (:e ctx))) "`")])
        why (-> (vec (keep :unstated transitions)) (into (coverage-problems c)) (into (law-problems rs))
                (into (:unproved basis)))
        capped (into (vec (:capped basis)) from-inputs)
        verdict (cond (seq why) :unproved
                      (and (every? proved? rs) (empty? capped)) :proved
                      :else :tested)
        kernel (when (:kernel opts) (kernel-verdict inv basis (concat why from-inputs) opts))]
    (cond-> {:verdict verdict
             :laws (vec (for [[l r] (map vector laws rs)]
                          {:law (:name l) :status (status-of r) :kernel (get-in r [:kernel :status])}))
             :routing (select-keys basis [:laws :capped :about])
             :capped capped}
      (seq why) (assoc :why (str/join "; " why))
      kernel (assoc :kernel kernel))))

(defn- verdict-text
  [{:keys [invariant verdict why laws kernel capped trace states routing]}]
  (str "  invariant `" invariant "`: "
       (case verdict
         :proved (str "holds in each of the " states " states the runs reach; the " (count laws)
                      " laws of its certificate proved")
         :tested (str "holds in each of the " states " states the runs reach; the " (count laws)
                      " laws of its certificate hold")
         :violated (str "broken by a run of " (count (filter #(= :step (:kind %)) (:states trace)))
                        " states: " (trace/show trace))
         :inconclusive (str "inconclusive: " why)
         :unproved (str "unproved: " why))
       (when (and (= :tested verdict) (seq capped))
         (str "\n    at most tested: " (str/join "; " capped)))
       (when (and (= :proved verdict) (:about routing))
         (str "\n    proved " (:about routing)))
       (when kernel
         (str "\n    kernel: " (if (= :kernel-checked (:status kernel))
                                 (str "holds% checked (" (:theorem kernel) "), its obligations discharged by the"
                                      " certificate's laws (" (:certificate kernel) ")")
                                 (str "not checked, " (ind/kernel-reason kernel)))))))

(defn results-with
  "The model check of spec-ns's e from the check's results: {:summaries [per invariant]
  :states n :stats .. :termination .. :deadlocks [trace ..]}, each summary with its :text."
  [spec-ns e results opts]
  (let [ctx (ctx-of spec-ns e)
        g (search spec-ns e)
        by-name (into {} (map (juxt :law identity) results))
        basis (ind/routing-basis ctx results)
        sums (vec (for [inv (ind/invariants e)
                        :let [s (merge {:invariant (:name inv) :states (count (:states g))}
                                       (or (search-summary spec-ns e g inv)
                                           (certificate-summary ctx inv g by-name basis opts)))]]
                    (assoc s :text (verdict-text s))))]
    (cond-> {:summaries sums}
      (not (:refused g))
      (assoc :states (count (:states g)) :termination (:termination g)
             :stats (:stats g) :constrained (:constrained g)
             :deadlocks (vec (for [id (:deadlocks g)]
                               (violation-trace spec-ns g id {:kind :deadlock :deadlock (:step (nth (:states g) id))})))))))
