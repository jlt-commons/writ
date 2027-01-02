(ns writ.spec
  "A spec namespace: the contract for another namespace, kept entirely
  outside it.

    (ns my.app.spec
      (:require [writ.spec :refer [spec data ann law calls]]))

    (spec my.app)                                ; the namespace it constrains
    (ann isort [(List Nat) -> (List Nat)])       ; a public fn's signature
    (law sorted (forall [xs (List Nat)] (ascending? (isort xs))))

  A spec is the problem statement: the laws say what the code means, in
  the spec's own terms, not how it works.  The implementation is plain
  Clojure and never mentions writ.  `check` reads its source and runs
  writ's static rules over it with the types the spec gives, then checks
  the spec itself and each law:

  * vacuous    -- the law holds whatever the code does (writ.norm proves it
                  without the code, or it calls no target fn): it fails,
                  because it says nothing about the code
  * evaluated  -- a closed law, decided by running the code once
  * tested     -- a universal law, run by test.check against inputs generated
                  from the binders' types; a failure is shrunk to the
                  smallest input that still breaks it, and its seed replays it
  * witnessed  -- an existential, with the generated value that satisfies it

  Tested is not proved: the report says which one each law got.

  When every law holds, `check` asks whether the laws pin the code down:
  each signed public fn is swapped for well-typed impostors (a constant,
  an argument passed through, the real result perturbed, and one that
  differs off the literals every law fixes an argument to), and an
  impostor that still satisfies every law is a gap in the spec.  A passing
  report counts the impostors each fn's laws rejected.

  `(calls f [g ...])` states the exact set of fns `f` calls, read from its
  source; `call-graph` and `mermaid` show a namespace's graph.

  `instrument` wraps the target's fns with the signatures' runtime checks,
  and `scan` says which of a namespace's fns writ could check at all.

  The code is in the namespaces under writ.spec: the spec surface's state
  in writ.spec.surface, propositions and runtime types in writ.spec.prop,
  generators in writ.spec.gen and writ.spec.fit, evaluating laws in
  writ.spec.laws, the target's source in writ.spec.static, adequacy in
  writ.spec.adequacy, call graphs and machines in writ.spec.calls, state
  graphs in writ.spec.graph and writ.spec.plan, behaviour specs in
  writ.spec.behaviour (their plan and diagram in
  writ.spec.behaviour-plan), instrument in
  writ.spec.instrument, the report in writ.spec.report, proofs in
  writ.spec.prove, obligations and records in writ.spec.obligations, more
  trials and vet in writ.spec.trials, test probes in writ.spec.probe, and
  check in writ.spec.check.  This namespace holds the macros a spec is
  written in, and names the public vars of the others."
  (:refer-clojure :exclude [indexed? when])
  (:require [clojure.walk :as walk]
            [clojure.string :as str]
            [clojure.test]
            [writ.arity :as arity]
            [writ.data :as dt]
            [writ.family :as fam]
            [writ.kind :as kind]
            [writ.lower :as l]
            [writ.measure :as measure]
            [writ.record :as record]
            [writ.spec.surface :as surface :refer [check-level! contract-fn! fail! hint-opts! law-opts!
             parse-sig resolve-callee simple-sym?]]
            [writ.spec.prop :as prop]
            [writ.spec.gen :as gen :refer [*parallel*]]
            [writ.spec.laws :as laws :refer [*in-code*]]
            [writ.spec.static :as static]
            [writ.spec.adequacy :as adequacy :refer [*stand-ins* *target-originals*]]
            [writ.spec.calls :as calls]
            [writ.spec.graph :as graph]
            [writ.spec.plan :as plan]
            [writ.spec.fit :as fit]
            [writ.spec.instrument :as instrument]
            [writ.spec.report :as report]
            [writ.spec.obligations :as obligations]
            [writ.spec.probe :as probe :refer [*flip-ties*]]
            [writ.spec.check :as check]
            [writ.spec.effects :as effects-ns]
            [writ.spec.fakes :as fakes]
            [writ.spec.recorded :as recorded-ns]
            [writ.spec.values :as values]
            [writ.spec.behaviour :as behaviour]
            [writ.spec.behaviour-split :as split]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-plan :as behaviour-plan]
            [writ.spec.temporal :as temporal]
            [writ.spec.liveness-forms :as live-forms]))

;; --- when: a step law in a behaviour spec, clojure.core/when anywhere else ------

(declare step-law-form type-step-form type-step-name?)

(defn- names-type-step?
  "Does (when test ...) in spec e, at the top level, name a step of its
  graph of types: [State fn], a fn some ann gives, or a name nothing
  resolves (an ann still to come)?"
  [e test env]
  (and (empty? env) e (not (bgraph/behaviour? e)) (type-step-name? test)
       (or (vector? test)
           (some #(= test (or (first (arity/split-name %)) %)) (keys (:clauses e)))
           (nil? (resolve test)))))

(defmacro when
  "In a behaviour spec, at its top level, a guard on a step's edges: the
  step may give an outcome, and so take its edge, only when the guard
  holds of the step's input, (fn [s] test), or of its input and result,
  (fn [s s'] test).

    (when validate-session {:authorized (fn [s] (seq (:token s)))})

  A law, `g:step:outcome:when`, over the inputs that reach the step: one
  that gives the outcome while the guard is false is a counterexample.

  In a spec whose graph's states are types, the guard of a step: the
  step is taken only where it holds of the fn's arguments, (fn [state
  arg ...] test) in the fn's order, and elsewhere it is refused and
  keeps the state, or lands in the :else state.  A map of the step's
  targets to guards makes a step of cases.  The step is named by its fn,
  or [State fn] for the ann that steps from State:

    (when withdraw (fn [a amt] (<= amt (second a))))
    (when [Green stop] (fn [l n] (pos? n)) :else Yellow)
    (when withdraw {Open covered?, Overdrawn short?})

  Anywhere else, inside a fn or outside a spec's top level, it is
  clojure.core/when, so a spec that refers it loses nothing."
  [test & body]
  (let [e (get @surface/registry (ns-name *ns*))
        step? (and (empty? &env) (= 1 (count body)) (simple-sym? test) (bgraph/behaviour? e)
                   (or (and (map? (first body)) (seq (first body)) (every? keyword? (keys (first body))))
                       (some #(= test (first %)) (:behaviour-graph e))))
        type-step? (and (names-type-step? e test &env)
                        (or (= 1 (count body)) (and (= 3 (count body)) (= :else (second body)))))]
    (cond
      step? (step-law-form :when test (first body))
      type-step? (type-step-form :when test (first body) (apply hash-map (rest body)))
      :else `(clojure.core/when ~test ~@body))))

;; --- the public vars of the namespaces this one is split into ----------------

;; The dynamic vars are referred above, not defined here: a def would make
;; another var, which binding it would not rebind.  Bind them where they are
;; defined.

(def registry surface/registry)
(def parse-ann surface/parse-ann)
(def proofs surface/proofs)
(def -register-proof! surface/-register-proof!)
(def -register! surface/-register!)
(def levels surface/levels)
(def same surface/same)
(def desugar prop/desugar)
(def unique-by? prop/unique-by?)
(def indexed? prop/indexed?)
(def closed? prop/closed?)
(def conforms? prop/conforms?)
(def type->gen gen/type->gen)
(def holds laws/holds)
(def scan static/scan)
(def impostors adequacy/impostors)
(def flow-facts calls/flow-facts)
(def call-graph calls/call-graph)
(def effects-of effects-ns/effects-of)
(def without graph/without)
(defn split
  "Where behaviour spec spec-ns's graph can be cut in two, for a graph
  grown past what a reader can hold: each part with one entry, of
  :min-steps steps or more (2), as a proposal (writ.spec.behaviour-split/
  proposal) of the nested spec it would be, named for the entry step
  under the target's namespace, and the outer graph with the part as one
  step.  Nothing is written: moving the steps' code is the taker's."
  ([spec-ns] (split spec-ns {}))
  ([spec-ns {:keys [min-steps] :or {min-steps 2}}]
   (require spec-ns)
   (let [e (get @registry spec-ns)
         _ (when-not (:behaviour-graph e)
             (fail! "`" spec-ns "` has no behaviour graph to split"))
         shapes (try (:in (behaviour/edge-shapes (behaviour/law-ctx e))) (catch Throwable _ nil))]
     (vec (for [r (split/regions e) :when (<= min-steps (count (:steps r)))]
            (split/proposal e r (symbol (str (:target e) "." (:entry r))) (get shapes (:entry r))))))))

(defn mermaid
  "A mermaid diagram (writ.spec.graph/mermaid).  A behaviour spec's graph,
  given its namespace alone or with {:graph g}, g its graph's name, is
  drawn as a stateDiagram-v2 (writ.spec.behaviour-plan/diagram)."
  ([ns-sym] (mermaid ns-sym {}))
  ([ns-sym opts]
   (require ns-sym)
   (let [e (get @registry ns-sym)]
     (if (and (:behaviour-graph e) (not (:target opts))
              (or (nil? (:graph opts)) (= (:graph opts) (bgraph/graph-name e))))
       (behaviour-plan/diagram e)
       (graph/mermaid ns-sym opts)))))
(def elicit plan/elicit)
(def plan plan/plan)
(def sample fit/sample)
(def type-env fit/type-env)
(def instrument instrument/instrument)
(def unstrument instrument/unstrument)
(def quantifier-profile-text report/quantifier-profile-text)
(def format-report report/format-report)
(def obligations obligations/obligations)
(def -cov probe/-cov)
(def -combo probe/-combo)
(def -sort-by probe/-sort-by)
(def -pick-by probe/-pick-by)
(def attest check/attest)
(def check check/check)
(def check! check/check!)

(defn- carry-docs!
  "Give each var here that names a var of from-nss that var's doc and
  arglists."
  [from-nss]
  (doseq [[nm here] (ns-interns 'writ.spec)
          :when (not (:doc (meta here)))
          there (keep #(get (ns-interns %) nm) from-nss)
          :when (identical? @here @there)]
    (alter-meta! here merge (select-keys (meta there) [:doc :arglists]))))

(carry-docs! (map #(symbol (str "writ.spec." %)) '[surface prop gen laws static adequacy calls graph plan fit instrument report prove obligations trials probe check]))

(defn- default-target
  "The namespace a spec namespace constrains when it names none: its own
  name without -spec."
  []
  (let [n (name (ns-name *ns*))]
    (if (str/ends-with? n "-spec")
      (symbol (subs n 0 (- (count n) 5)))
      (fail! "`(spec)` in `" n "`: a spec namespace not named for its target must name "
             "the namespace it constrains, (spec my.ns)"))))

(defn- spec-opts!
  "Fail unless opts are options `spec` takes, for target."
  [target opts]
  (when-not (simple-sym? target)
    (fail! "`spec` names a namespace symbol, had: `" (pr-str target) "`"))
  (when-not (map? opts)
    (fail! "`spec " target "` takes an options map after the namespace, had: " (pr-str opts)))
  (when-let [bad (seq (remove #{:require :uses :test :baseline :in :out :depth :entry :step} (keys opts)))]
    (fail! "`spec " target "` has unknown options: " (pr-str bad)
           "; it takes :require, :uses, :test, :baseline, :in, :out, :depth, :entry and :step"))
  (when (and (contains? opts :baseline) (not (string? (:baseline opts))))
    (fail! "`spec " target "` :baseline is the path of a record the check compares the spec with, had: "
           (pr-str (:baseline opts))))
  (when (contains? opts :require) (check-level! (str "`spec " target "`") (:require opts)))
  (when (and (contains? opts :uses) (not (and (vector? (:uses opts)) (every? simple-sym? (:uses opts)))))
    (fail! "`spec " target "` :uses takes a vector of spec namespaces, had: " (pr-str (:uses opts))))
  (bgraph/interface! (str "`spec " target "`") opts)
  (let [t (get opts :test true)]
    (when-not (or (boolean? t) (map? t))
      (fail! "`spec " target "` :test takes true, false or a map of `check` options, had: " (pr-str t)))))

(defn- spec*
  "What (spec target doc opts) expands to."
  [target doc opts]
  (spec-opts! target opts)
  (let [t (get opts :test true)
        spec-ns (ns-name *ns*)]
    `(do (-register! '~spec-ns :target '~[target (cond-> (dissoc (bgraph/header-out opts) :test) doc (assoc :doc doc))])
         ~(when t
            `(clojure.test/deftest ~'writ-check
               (let [r# (check '~spec-ns ~(if (map? t) t {}))]
                 (clojure.test/is (:ok r#) (:message r#))))))))

(defmacro spec
  "Name the namespace this spec constrains.  Comes first.

    (spec my.sort)                     ; laws may be proved or only tested
    (spec my.sort {:require :proved})  ; every law must be proved

  Under {:require :proved} a law that is only tested fails the check,
  unless the law itself says why it cannot be proved yet.

    (spec my.app {:uses [my.sort-spec]})

  checks my.sort-spec first, and its laws that are proved are lemmas here:
  a proof may cite them.  Like a proof namespace's lemmas they are not
  laws of this spec, and judge no stand-in.  One that is only tested is
  not imported, and the report says so.

  It also defines `writ-check`, a clojure.test test in the spec namespace
  that runs `check` on it, so a test runner that loads the spec checks it.
  {:test {:seed 42 :trials 200}} passes options to that check, and
  {:test false} leaves the test out.

  With no namespace, (spec) or (spec {:require :proved}), the target is
  the spec namespace's own name without its -spec: my.sort-spec checks
  my.sort.

  A doc string may follow the namespace.  :in and :out give the spec's
  interface, and make it a behaviour spec, whose `graph` is a graph of
  steps (see writ.spec.behaviour):

    (spec app.onboarding \"Sign a user up.\"
      {:in {:request Request} :out {:done {:profile Profile} :error {:error Keyword}}})

  :depth caps the steps a run of its graph walks, 10000 unless given; a
  check's own :depth wins over it.  :entry names the target's fn that
  routes the graph, when it is not called run, handle or for the graph
  (see writ.spec.routing).  :step names the fn that takes the program's
  state one step on, for steps named by a state (see `step`)."
  ([] `(spec ~(default-target) {}))
  ([target] (cond (map? target) `(spec ~(default-target) ~target)
                  (string? target) `(spec ~(default-target) ~target {})
                  :else `(spec ~target {})))
  ([target opts] (cond (string? target) `(spec ~(default-target) ~target ~opts)
                       (string? opts) `(spec ~target ~opts {})
                       :else (spec* target nil opts)))
  ([target doc opts]
   (when-not (string? doc)
     (fail! "`spec " target "` takes a doc string between the namespace and its options, had: " (pr-str doc)))
   (spec* target doc opts)))

(defmacro data
  "Declare a datatype the target's values use, as writ.defn/data.

  Each constructor of a type with no parameters is a type too, and so a
  state: (data Door (Opened Nat) (Shut Nat)) makes Opened the Doors built
  with Opened, so (ann close [Opened -> Shut]) is a step with no
  refinement written.  A refinement of the spec's own of that name, or a
  constructor named for its type, is left as it is."
  [& args]
  (let [f (cons 'data args)
        own (ns-name *ns*)]
    `(do (-register! '~own :data '~f)
         ~@(for [[c pred] (prop/ctor-refines f #{})
                 :let [pred-name (symbol (str c "?"))]]
             `(do (when-not (ns-resolve '~own '~pred-name)
                    (intern '~own '~pred-name (fn [~'x] ~pred)))
                  (-register! '~own :refine '~{:name c :var 'x :base (second f) :pred pred
                                               :pred-name pred-name :ctor true}))))))

(def migration-doc
  "Where the forms writ no longer takes are mapped to the ones that replace them."
  "docs/migrating-to-behaviour-graphs.md")

(defn- retired!
  "Fail on form, one of the forms the behaviour-graph DSL replaced; what
  says what it was and what replaces it."
  [form what]
  (fail! "`" (let [s (pr-str form)] (if (< 80 (count s)) (str (subs s 0 77) "...") s)) "`: " what
         ". See " migration-doc "; `jolt bin/migrate_behaviour.clj path/to/x_spec.clj` rewrites a spec"))

(def ^:private contract-keys #{:requires :ensures :decreases})

(def ^:private step-keys #{:when :else :changes :by :cases :tested})

(defn- named-guard
  "A :when that names a spec fn of one expression taking the step's n
  arguments, as :when may-borrow?, as that fn's own (fn [params] body), so
  the step and the laws share one guard and its clauses are each seen."
  [where w n]
  (if-not (symbol? w)
    w
    (let [[ps body] (get (surface/one-line-helpers (ns-name *ns*)) w)]
      (cond
        (and ps (= n (count ps))) (list 'fn ps body)
        ps (fail! where ": :when " w " takes " (count ps) " argument(s); the fn takes " n)
        :else w))))

(defmacro ann
  "Give a target fn its signature: (ann f [A B -> R]).  An options map may
  say more than the types:

    (ann clamp [Int Int Int -> Int]
      {:requires (fn [lo hi x] (<= lo hi))
       :ensures  (fn [lo hi x r] (<= lo r hi))})

  An ann is also a step of the spec's state graph: from the state its
  state parameter takes -- the first parameter of a declared type, a
  refinement, brand or data type, else the first -- to the states its
  result may be in, (Or A B) for more than one.  A fn that steps from
  several states has an ann for each:

    (ann withdraw [Open Nat -> Open])
    (ann close [Open -> Closed])
    (ann close [Frozen -> Closed])

  Each step is checked and proved like a law: the fn takes every value of
  its state, with any arguments of the other types, into one of the
  states its result names, and never throws.  What a step does beyond
  its types is said by the step forms, `when` (a guard, or cases),
  `changes` (a frame) and `by` (who may take it), which name the step by
  its fn, or [State fn]; :tested goes in the graph.  An ann's old step
  options fail, naming the migration doc.

  :decreases is a nonempty vector of expressions giving a recursive fn its
  lexicographic termination measure, for when structural descent and the
  measures writ reads off the fn's guards do not do. Every self-call must
  decrease it. A measure outside the linear integer fragment becomes laws
  `f:decreases:N`, one per call, that always require ordinary proof.

  A conditional measure gives a different one by the arguments:

    (ann bounce [Nat Nat -> Nat]
      {:decreases (cond (< i n) [(- n i)] :else [(- i n)])})

  The measure is the vector of the first clause whose test holds, its
  last clause :else; vectors of different lengths are padded with 0. It
  is still one measure of the arguments: at each self-call, the measure
  of the call's arguments, by whichever clause holds of them, must be
  below the caller's, so a call that moves from one clause to another
  is held to both. A counterexample names the clause at each end.

  :ensures is a law, `clamp:ensures`: on arguments of the parameter types
  that meet :requires, the result meets it.  It is tested, proved and
  cited like any law.  While the laws run, a call whose arguments break
  :requires fails at the call, and a result that breaks :ensures where it
  returns.  A fn's :requires, :ensures and :decreases go on one of its
  anns."
  ([nm sig] `(ann ~nm ~sig {}))
  ([nm sig opts]
   (let [s (parse-ann nm sig)
         where (str "`ann " nm "`")
         n (count (:params s))]
     (when-not (map? opts)
       (fail! where " takes an options map after the signature, had " (pr-str opts)))
     (when-let [st (seq (filter step-keys (keys opts)))]
       (retired! (list 'ann nm sig opts)
                 (str "an ann's step options " (str/join ", " (map str (sort-by str st)))
                      " are now step forms of their own: (when f guard), (when f {Target guard} ...) for"
                      " :cases, (changes f [:k]), (by f #{:role}), and :tested in the graph,"
                      " (graph {:tested {[State f] \"why\"}})")))
     (when-let [bad (seq (remove contract-keys (keys opts)))]
       (fail! where " has unknown options " (pr-str bad) "; it takes "
              (str/join ", " (map str (sort contract-keys)))))
     (when-let [why (and (contains? opts :decreases) (measure/shape-error (:decreases opts)))]
       (fail! where " :decreases must be a nonempty vector of integer expressions, or a conditional"
              " measure, (cond test [m ...] ... :else [m ...]); " why ", had "
              (pr-str (:decreases opts))))
     (when (contains? opts :requires)
       (contract-fn! where :requires (:requires opts) n (str "the fn's " n " argument(s)")))
     (when (contains? opts :ensures)
       (contract-fn! where :ensures (:ensures opts) (inc n)
                     (str "the fn's " n " argument(s) and its result, " (inc n) " in all")))
     (let [contract (select-keys opts contract-keys)]
       `(-register! '~(ns-name *ns*) :clause '~[nm s {} contract])))))

(defn- flow-form
  "What (calls f [param ...] chain ...) expands to: the paths data takes
  through f, once their shape is checked."
  [f params chains]
  (let [where (str "`calls " f "`")]
    (when-not (and (symbol? f) (vector? params) (every? simple-sym? params))
      (fail! where " with chains is (calls f [param ...] [link link ...] ...), had: "
             (pr-str (list* 'calls f params chains))))
    (doseq [c chains]
      (when-not (and (vector? c) (<= 2 (count c)))
        (fail! where ": a chain needs at least two links, had " (pr-str c)))
      (doseq [l c]
        (when-not (or (symbol? l) (= :result l))
          (fail! where ": a link is a parameter, a fn or :result, had " (pr-str l))))
      (when (some #{:result} (butlast c))
        (fail! where ": `:result` can only end a chain, had " (pr-str c))))
    `(-register! '~(ns-name *ns*) :flow
                 '~[(resolve-callee f) params (mapv (fn [c] (mapv #(if (symbol? %) (resolve-callee %) %) c)) chains)])))

(defmacro calls
  "State how `f` calls:

    (calls f [g str/join])                 ; exactly these, directly
    (calls f {:through [g h] :not [io/x]}) ; reaches g and h, never io/x

  A simple name is a fn of the target; a qualified one is a fn of another
  namespace, through the spec's own aliases.  clojure.core and host
  members are not part of the call graph, and neither is `f` calling
  itself.  The map form is read on the transitive graph: `f` reaches `g`
  through any chain of the namespace's own fns.  `f` itself may be
  qualified, a fn of another namespace such as an effect shell; its
  simple names are then that namespace's own fns.

  With f's parameters and chains after them, it states what the calls
  are given, the path data takes through f:

    (calls handle [req]
      [req normalize respond :result]
      [normalize :result])

  The vector names f's parameters, by position, for the chains.  Each
  chain is a path the data takes: every link reaches the next.  A link
  is a parameter, a fn (what it returns), or, last, `:result`, what `f`
  returns.  `a` reaches fn `b` when some call `f` makes to `b` is passed
  a value that comes from `a`, directly or through other calls; it
  reaches `:result` when what `f` returns comes from it.  A branch's
  test counts: a value that decides the answer reaches it."
  ([f gs]
   (when-not (symbol? f)
     (fail! "`calls` needs a fn name, had: `" (pr-str f) "`"))
   (let [names? #(and (vector? %) (every? symbol? %))]
     (when-not (or (names? gs)
                   (and (map? gs) (seq gs) (every? #{:through :not} (keys gs)) (every? names? (vals gs))))
       (fail! "`calls " f "` needs a vector of fn names, or {:through [fn ...] :not [fn ...]}, had: "
              (pr-str gs)))
     `(-register! '~(ns-name *ns*) :calls
                  '~[(resolve-callee f)
                     (if (map? gs) (update-vals gs #(mapv resolve-callee %)) (mapv resolve-callee gs))])))
  ([f params & chains] (flow-form f params chains)))

(defmacro flow
  "Retired: the path data takes through a fn is (calls f [param ...] chain ...)."
  [& args]
  (retired! (cons 'flow args) "`flow` is now `calls` with the fn's parameters and the chains after them, (calls f [param ...] [link ...] ...); between the steps of a behaviour graph the data chain checks it"))

(defmacro assume
  "Take as given what code writ does not check does: a library, another
  namespace, an effect shell.

    (assume str/trim [String -> String])
    (assume trim-is-idempotent
      (forall [s String] (= (str/trim (str/trim s)) (str/trim s))))

  A qualified fn and a signature: calls to it are typed by the signature
  in the static check, it is wrapped while the laws run so a value of
  the wrong type fails where it returns, and the prover takes its result
  to be of that type.  A name and a proposition: a law about such fns,
  never the target's, tested against the real fns on every check and
  cited by the prover as given.  An assumption counts toward no law and
  judges no stand-in, and every report names it: it is what the spec's
  proofs rest on."
  [nm x]
  (cond
    (and (symbol? nm) (l/host-member? nm) (l/effect-member? (resolve-callee nm)))
    (fail! "`assume " nm "`: `" nm "` is effect code (the clock, the environment, threads or "
           "randomness), which no signature makes pure; keep it in the effect shell")

    (and (symbol? nm) (namespace nm) (vector? x))
    `(-register! '~(ns-name *ns*) :assume-fn '~[(resolve-callee nm) (parse-sig (str "`assume " nm "`") x)])

    (and (simple-sym? nm) (vector? x))
    (fail! "`assume` names a fn by its qualified name, as str/trim, had `" nm
           "`; a simple name goes with a law: (assume name (forall ...))")

    (and (simple-sym? nm) (some? x))
    `(-register! '~(ns-name *ns*) :assume-law '~{:name nm :prop x})

    :else
    (fail! "`assume` takes (assume ns/f [A -> R]) or (assume name proposition), had: "
           (pr-str (list 'assume nm x)))))

(defmacro machine
  "Retired: a transition table is a `graph` whose states are values,
  (graph {:step f} state {event state} ...)."
  [& args]
  (retired! (cons 'machine args) "`machine` is now a `graph` whose states are values, (graph {:step f :final [...]} start {event state} ...), with `never` and `before` for :never and :before"))

(declare refine*)

(defmacro refine
  "A type whose values are a base type's values that satisfy a predicate:

    (refine Row [y Int] (<= 0 y top))
    (refine Green [l (Tuple Keyword Nat)] (= :Green (first l)))

  A refinement can go wherever a type goes: in `ann`, in `forall`, as a
  graph's state.  Its values are generated to satisfy the predicate, the
  prover takes the predicate as a hypothesis, and the static check sees
  the base type.  It also defines the predicate as a fn, `Row?`.

  A value a random one of the base type rarely meets -- a receipt whose
  total is the sum of its items -- is built rather than filtered for:
  (refine Receipt [r ...] pred {:build settle}) generates base values and
  hands each to the spec's fn `settle`, which makes it one that meets pred.

  A record type is open; (refine Stages (Closed {:a Int, :b Int})) is the
  record with no other keys, its predicate (writ.spec/closed? x #{:a :b})."
  [nm binder & [pred opts]]
  (if-not (vector? binder)
    ;; (refine Name Base) or (refine Name Base {:build f}): every value of Base
    `(refine ~nm [~'x ~binder] true ~@(when pred [pred]))
    (refine* nm binder pred opts)))

(defn- closed-base
  "The record of base `(Closed {:k T ...})`, a record with no keys but its
  own, or nil when base is no such form."
  [nm base]
  (when (and (seq? base) (= 'Closed (first base)))
    (when-not (and (= 2 (count base)) (map? (second base)) (seq (second base)))
      (fail! "`refine " nm "`: (Closed {:k T ...}) closes a record type, a map of its keys' types, had: "
             (pr-str base)))
    (second base)))

(defn- refine*
  [nm binder pred opts]
  (when-not (and (simple-sym? nm) (vector? binder) (= 2 (count binder)) (simple-sym? (first binder)))
    (fail! "`refine` is (refine Name [x BaseType] predicate), had: "
           (pr-str (list 'refine nm binder '...))))
  (when (and (some? opts) (not (and (map? opts) (= #{:build} (set (keys opts))) (symbol? (:build opts)))))
    (fail! "`refine " nm "` takes one option, {:build f}: f names the spec's fn that makes a base"
           " value one of the refinement, had: " (pr-str opts)))
  (when (or (contains? kind/base-types nm) (contains? kind/builtin-ctors (name nm)))
    (fail! "`refine " nm "`: " nm " is a built-in type; give the refinement a name of its own"))
  (let [[v base] binder
        pred-name (symbol (str nm "?"))
        _ (closed-base nm base)
        ;; an Index's keys and unique fields are part of what a value of it
        ;; is, so a landing in a refinement of one must keep them; a Closed
        ;; record's, that it has no other keys (prop/refine-pred, which the
        ;; prover's reading of the refinement shares)
        [base pred] (prop/refine-pred v base pred)]
    `(do (defn ~pred-name ~(str "Is `" v "` a " nm "?") [~v] ~pred)
         (-register! '~(ns-name *ns*) :refine '~(cond-> {:name nm :var v :base base :pred pred
                                                         :pred-name pred-name}
                                                  opts (assoc :build (:build opts)))))))

(defn record-of?
  "Is v a record of the defrecord named r, of whichever namespace?"
  [v r]
  (and (record? v) (str/ends-with? (str (type v)) (str "." r))))

(defmacro record-type
  "Give a defrecord of the target its field types, in its field order:

    (record-type Point [x Int, y Int])

  `Point` is then a type: a Point record whose :x and :y hold Ints.  Its
  values are built with the record's own map->Point, a fn signed to
  return one must return a Point (a map with the same keys is not one),
  and ->Point and map->Point are signed from the fields.  The static check
  and the prover read it as the map record type {:x Int, :y Int}."
  [nm fields]
  (when-not (and (simple-sym? nm) (vector? fields) (seq fields) (even? (count fields))
                 (every? simple-sym? (take-nth 2 fields)))
    (fail! "`record-type " nm "` gives each field a name and type: [x T, y T], had: " (pr-str fields)))
  (let [pairs (partition 2 fields)
        base (into (array-map) (for [[f t] pairs] [(keyword f) t]))
        [ctor from-map] (record/constructor-names nm)]
    `(do (refine ~nm [~'r ~base] (writ.spec/record-of? ~'r ~(str nm)))
         (-register! '~(ns-name *ns*) :record '~[nm (mapv first pairs)])
         (ann ~ctor [~@(map second pairs) ~'-> ~nm])
         (ann ~from-map [~base ~'-> ~nm]))))

(defmacro brand
  "A nominal type: the values of a base type, which no other brand stands
  in for, as Effect's Brand.

    (brand Cents Nat)
    (brand Qty Nat)
    (brand Percent [p Nat] (<= p 100))   ; a brand with a predicate

  Generation and the laws see a refinement.  The static check also
  follows each branded value -- a parameter, a local, a signed fn's
  result, a record's field -- and fails where one of another brand goes:
  a Qty passed where a Cents is expected, or returned as one.  A value of
  no brand, a literal or a sum, may go anywhere."
  ([nm base] `(brand ~nm [~'x ~base] true))
  ([nm binder pred]
   (when-not (simple-sym? nm)
     (fail! "`brand` names a type with a simple symbol, had " (pr-str nm)))
   `(do (refine ~nm ~binder ~pred)
        (-register! '~(ns-name *ns*) :brand '~nm))))

(declare step-pred)

(defn- invariant-form
  "The registration of a behaviour spec's `invariant`, once its parts are checked."
  [[nm pred & opts :as args]]
  (let [where (str "`invariant " nm "`")
        one (fn [p] (or (step-pred p #{1 2})
                        (fail! where " takes a predicate of the value at a state, (fn [s] test), or of it "
                               "and the spec's vars, (fn [s v] test), had " (pr-str p))))
        _ (when-not (even? (count opts))
            (fail! where " takes its predicate, then :by [..], had " (pr-str (drop 2 args))))
        {:keys [by] :as o} (apply hash-map opts)
        _ (when-let [bad (seq (remove #{:by} (keys o)))]
            (fail! where " has unknown options " (pr-str bad) "; it takes :by"))
        _ (when (and (contains? o :by) (not (and (vector? by) (seq by))))
            (fail! where " takes :by as a vector of invariants of the spec, or predicates, had " (pr-str by)))
        preds (if (map? pred)
                (do (when (empty? pred) (fail! where " takes a map of steps and outcomes to predicates, had {}"))
                    (into {} (for [[k p] pred] [k (one p)])))
                {:all (one pred)})]
    `(-register! '~(ns-name *ns*) :invariant-decl
                 '~{:name nm :preds preds
                    ;; a predicate at every step, or a map of steps and outcomes to predicates
                    :by (mapv #(cond (symbol? %) %
                                     (map? %) (do (when (empty? %) (fail! where " takes a :by map of steps and outcomes to predicates, had {}"))
                                                  (into {} (for [[k p] %] [k (one p)])))
                                     :else (one %))
                              by)})))

(defmacro invariant
  "In a behaviour spec, what holds in every state a run reaches, proved by
  induction: (invariant name pred), pred of the value entering each step,
  (fn [s] test), or of it and the spec's vars, (fn [s v] test); or
  (invariant name {step pred, :outcome pred, ...}) per step and per outcome
  in :out.  The first step's inputs, with the vars as the target's source
  gives them, must meet it, and every transition of the graph keep it: a
  law per transition, `g#invariant:name:step:outcome`, and `g#invariant:name`
  over the runs.  When it is not inductive on its own, (invariant name pred
  :by [other ...]) proves it over its conjunction with other invariants of
  the spec, or predicates, each at every step or, as a map {step pred ..},
  where the map says (writ.spec.updr's strengthenings are such maps).  Outside a behaviour spec, retired: what holds of
  a state's values is (at State (fn [v] test))."
  [& args]
  (if (and (bgraph/behaviour? (get @registry (ns-name *ns*))) (simple-sym? (first args)) (<= 2 (count args)))
    (invariant-form args)
    (retired! (cons 'invariant args) "`invariant` is now `at` of the state's type, (at State (fn [v] test))")))

(defn- model-check-form
  "The registration of a behaviour spec's `model-check`, once its options are checked."
  [opts]
  (let [where "`model-check`"
        known #{:inputs :constraint :max-steps :max-states :chunk :max-values :max-heartbeats :timeout-ms}
        nat? #(and (integer? %) (pos? %))]
    (when-not (map? opts)
      (fail! where " takes a map of options, had " (pr-str opts)))
    (when-let [bad (seq (remove known (keys opts)))]
      (fail! where " has unknown options " (pr-str bad) "; it takes " (str/join ", " (sort known))))
    (doseq [k [:max-steps :max-states :chunk :max-values :max-heartbeats :timeout-ms] :when (contains? opts k)]
      (when-not (nat? (get opts k))
        (fail! where " takes " k " as a positive integer, had " (pr-str (get opts k)))))
    (when (and (contains? opts :inputs) (not (and (vector? (:inputs opts)) (seq (:inputs opts)))))
      (fail! where " takes :inputs as a vector of the values the first step is entered on, had "
             (pr-str (:inputs opts))))
    (when (contains? opts :constraint)
      (let [c (:constraint opts)]
        (when-not (if (map? c)
                    (and (seq c) (every? symbol? (keys c)) (every? #(step-pred % #{1 2}) (vals c)))
                    (step-pred c #{1 2}))
          (fail! where " takes :constraint as a predicate of the value at a state, (fn [s] test), or of it"
                 " and the vars, (fn [s v] test), or a map of them by step, had " (pr-str c)))))
    `(-register! '~(ns-name *ns*) :model-check '~opts)))

(defmacro model-check
  "In a behaviour spec, check its invariants in every state its runs reach, by an
  explicit-state search (writ.spec.model-check), in place of induction:

    (model-check {})
    (model-check {:inputs [{:n 3}] :max-steps 20 :constraint (fn [s] (< (:n s) 5))})

  The search starts from the first step entered on each of :inputs (by default every value
  of :in, when :in is a finite type), with the vars as the target's source gives them, and
  takes every action enabled at each state: the step's code, or an event of an `on` with
  every value of its parameters.  :constraint is quint's state constraint: a state it is
  false of is not explored; a map {step predicate} constrains the states at those steps.  :max-steps bounds the moves from a start and :max-states the
  states.  An event's parameter is drawn from a set of at most :max-values items (default
  100, quint's retry threshold), each taken; a larger set leaves the search open.
  :max-heartbeats is the search's work budget (writ.spec.state-search/max-heartbeats by
  default, shared with the law it runs for), and :timeout-ms its wall-clock stop
  (writ.spec.state-search/timeout-ms); past either the search is open.  An invariant a reachable state breaks is :violated, with the shortest run to it;
  one the search saw every state of is proved by a certificate, the reachable set as an
  inductive invariant, whose laws (:chunk states each, default 64) writ checks and, with
  :kernel, the Lean kernel; a bound that cut the search leaves it :inconclusive."
  ([] (model-check-form {}))
  ([opts] (model-check-form opts)))

(defn- question*
  "The registration of a `question`, once its parts are checked."
  [id text opts]
  (when-not (simple-sym? id)
    (fail! "a `question` is named by a simple symbol, had: " (pr-str id)))
  (when-not (and (string? text) (not (str/blank? text)))
    (fail! "`question " id "` needs the question, as a string"))
  (when-not (and (map? opts) (every? #{:blocking} (keys opts)))
    (fail! "`question " id "` takes {:blocking true|false}, had: " (pr-str opts)))
  `(-register! '~(ns-name *ns*) :question '~{:id id :text text
                                              :blocking (boolean (:blocking opts))}))

(defmacro question
  "Record a question the spec does not answer yet:

    (question refund-reopens \"does a refund reopen a closed order?\")
    (question refund-reopens \"...\" {:blocking true})

  Every report lists the open questions, since a spec with one is not
  finished.  A blocking question, one the next piece of work depends on,
  fails the check until it is answered and removed."
  ([id text] (question* id text {}))
  ([id text opts] (question* id text opts)))

(defmacro recommends
  "State which inputs make a spec helper's result meaningful. Checked on calls
  reached while writ evaluates the spec, not as a proof precondition."
  [f binders test]
  (when-not (simple-sym? f)
    (fail! "`recommends` needs a simple helper name, had: `" (pr-str f) "`"))
  (when-not (and (vector? binders) (every? simple-sym? binders) (apply distinct? binders))
    (fail! "`recommends " f "` needs a binding vector of distinct simple symbols, had: "
           (pr-str binders)))
  `(-register! '~(ns-name *ns*) :recommends '~[f {:params binders :test test}]))

(defmacro loop-spec
  "Specify the single tail loop in a target fn: positional loop bindings,
  and an options map with an :invariant and a lexicographic :decreases
  measure. Either may be left out: the invariant is then `true`, and the
  measure is read off the loop's guard, kept only when its certificate
  checks. A loop that needs neither -- one whose guard already gives its
  measure -- needs no loop-spec at all."
  [f bindings opts]
  (let [where (str "`loop-spec " f "`")]
    (when-not (simple-sym? f)
      (fail! where " needs a simple fn name, had: `" (pr-str f) "`"))
    (when-not (and (vector? bindings) (every? simple-sym? bindings) (apply distinct? bindings))
      (fail! where " needs distinct simple loop binding names, had: " (pr-str bindings)))
    (when-not (map? opts)
      (fail! where " takes an options map with :invariant and/or :decreases"))
    (when-let [bad (seq (remove #{:invariant :decreases} (keys opts)))]
      (fail! where " has unknown options " (pr-str bad) "; it takes :invariant and :decreases"))
    (when (empty? opts)
      (fail! where " gives neither :invariant nor :decreases; a loop whose guard gives its"
             " measure needs no loop-spec"))
    (when (and (contains? opts :invariant)
               (not (and (seq? (:invariant opts)) (= 'fn (first (:invariant opts)))
                         (= 3 (count (:invariant opts)))
                         (vector? (second (:invariant opts)))
                         (= (count bindings) (count (second (:invariant opts)))))))
      (fail! where " needs :invariant as (fn [" (str/join " " bindings) "] test)"))
    (when (and (contains? opts :decreases)
               (not (and (vector? (:decreases opts)) (seq (:decreases opts)))))
      (fail! where " :decreases must be a nonempty vector of integer expressions"))
    `(-register! '~(ns-name *ns*) :loop-spec '~{:fn f :bindings bindings :opts opts})))

(declare state-graph)

(defmacro graph
  "A spec's graph.  In a behaviour spec, one whose `spec` gives :in or
  :out, the graph is its steps, each mapping its outcomes to the next
  step or to an outcome in :out; the first step is the entry:

    (graph
      parse-request    {:ok validate-session, :bad :error}
      validate-session {:authorized fetch-profile, :unauthorized :error}
      fetch-profile    {:found :done, :not-found :error})

  In a spec without :in or :out, the graph's states are values or types,
  and it opens with a map.

  States that are values, stepped by one fn: each row is a state and the
  state each event takes it to.  The first row's state is the start.

    (graph {:step next-screen :final [[:Title]]}
      [:Logo]  {[:Timeout] [:Title]}
      [:Title] {[:Confirm] [:Gameplay], [:Configure] [:Options]}
      ...)

  The table is exact: the step fn is run on every state and event (from
  its `ann` when those are data with field-less constructors, or
  :states and :events), and must give the table's state, or keep the
  state where the table lists nothing.  Every state must be reachable
  from the start, and from each a :final state.  :name names the graph
  (its step fn otherwise).

  States that are types, refinements most often: its steps are the
  `ann`s of the target's fns, each from the state its state parameter
  takes to the states its result may be in, and the graph form holds
  what the steps don't say:

    (ann tick [Green -> (Or Green Yellow)])
    (graph {:start [Green [:Green 0]] :final [Red]})

  :start is a state, or [state value]; :final the states a run may stop
  in; :tested {State \"why\"} or {[State f] \"why\"} lets steps off
  proof; :witnesses {[From To] [value arg ...]} gives a step an example;
  :actors {:type User :role :role} names the argument that acts, for an
  ann's :by; :model {:view f :steps {step model-step}} a simpler model of
  the states; :runs and :depth walk runs from a [state value] start;
  :name names the graph in its laws (the target's last part otherwise).

  For either, (never a b) says no path leads from a to b, (before a b)
  that every path from the start to b passes a, and (at State (fn [v]
  test)) what holds of a type state's values wherever they come from."
  [& args]
  (let [e (get @registry (ns-name *ns*))]
    (cond
      (and (map? (first args)) (not (bgraph/behaviour? e)))
      (state-graph e (first args) (rest args))

      (bgraph/behaviour? e)
      (let [[pairs joins] (bgraph/parse args)]
        `(do (-register! '~(ns-name *ns*) :behaviour-graph '~pairs)
             ~@(when (seq joins) [`(-register! '~(ns-name *ns*) :behaviour-joins '~joins)])))

      :else
      (retired! (cons 'graph args)
                (str "a graph named by a symbol with a map of rules is the old form; a spec without :in or :out opens"
                     " its graph with a map, (graph {:start .. :final ..}) for states that are types, its rules"
                     " :never and :before now `never` and `before`")))))

;; --- outcome predicates ----------------------------------------------------------

(defmacro outcomes
  "In a behaviour spec, say which outcome a step's result is when its code
  returns plain values rather than tagged ones: each outcome of the step
  in the graph maps to a predicate of the result, a fn form or the name
  of a spec fn, as :when takes.

    (outcomes find-account {:found (fn [r] (contains? r :account)), :unknown failed?})

  The step's outcome is the one whose predicate holds, and the edge
  passes the result itself.  Laws check that one predicate holds of
  every result and no two at once, and that each holds of some."
  [step preds]
  (let [where (str "`outcomes " step "`")]
    (when-not (simple-sym? step)
      (fail! "`outcomes` names a step of the graph, had " (pr-str step)))
    (when-not (and (map? preds) (seq preds) (every? keyword? (keys preds)))
      (fail! where " takes a map of outcome keywords to predicates of the step's result, "
             "{:found (fn [r] ...)}, had " (pr-str preds)))
    `(-register! '~(ns-name *ns*) :outcomes
                 '~[step (into {} (for [[o p] preds] [o (named-guard where p 1)]))])))

;; --- the state the steps share -------------------------------------------------------

(defmacro vars
  "In a behaviour spec, the state its steps share: the target's atoms, refs
  and volatiles, each with the shape of the value it holds.

    (vars {cash Int, sales Nat})

  A graph's state is then where a run is, the value it passes on and these
  vars.  writ reads which vars each step reads and updates, through the fns
  it calls; the step laws may say how a step changes them (`ensures` of
  (fn [s s' v v'] ...), `at` of (fn [s v] ...), a var's name in `changes`);
  every law ranges over every value of each var's shape; and a step that
  updates a var must leave it in its shape, a law `g:step:vars`."
  [m]
  (let [e (get @registry (ns-name *ns*))]
    (when-not (bgraph/behaviour? e)
      (fail! "`vars` declares the state a behaviour spec's steps share; give the spec :in or :out first"))
    (when-not (and (map? m) (seq m) (every? simple-sym? (keys m)))
      (fail! "`vars` takes a map of the target's vars to the shapes of their values, {cash Int}, had "
             (pr-str m)))
    ;; an agent's state, its value and the actions pending at it, is a closed record
    ;; type of its own, named for the var (writ.spec.behaviour-vars/agent-type)
    (let [agent? (requiring-resolve 'writ.spec.behaviour-vars/agent-shape?)
          ty (requiring-resolve 'writ.spec.behaviour-vars/agent-type)
          state (requiring-resolve 'writ.spec.behaviour-vars/agent-state-shape)]
      (when (some (fn [[_ t]] (agent? t)) m) (try (require (:target e)) (catch Throwable _ nil)))
      `(do ~@(for [[sym t] m :when (agent? t)]
               `(refine ~(ty sym) (~'Closed ~(state e t))))
           (-register! '~(ns-name *ns*) :behaviour-vars '~(vec m))))))

;; --- what an edge passes on ---------------------------------------------------------

(defmacro passes
  "In a behaviour spec, what an edge passes on when it is not the step's
  value as it is: per outcome of the step, a fn of the value it passes
  on, (fn [v] ...), or a one-line spec fn of one argument.

    (passes reserve {:held (fn [v] (assoc v :fee 2))})

  The step after the edge is given (f v), and so are its laws, the
  walks, writ.run and the shapes the data chain reads.  A driver that
  routes the edge must pass on what f makes, and nothing else: a law,
  `g:step:o#passes`, that on every path of the driver that takes the
  edge what it passes is (f v).  Where the steps call each other, a
  step passes on what its call does, so no `passes` applies there."
  [step fs]
  (let [where (str "`passes " step "`")]
    (when-not (simple-sym? step)
      (fail! "`passes` names a step of the graph, had " (pr-str step)))
    (when-not (and (map? fs) (seq fs) (every? keyword? (keys fs)))
      (fail! where " takes a map of outcomes to fns of the value the edge passes on, "
             "{:held (fn [v] ...)}, had " (pr-str fs)))
    `(-register! '~(ns-name *ns*) :passes
                 '~[step (into {} (for [[o f] fs]
                                    [o (let [g (named-guard where f 1)]
                                         (if (and (seq? g) (= 'fn (first g)) (vector? (second g))
                                                  (= 1 (count (second g))) (= 3 (count g)))
                                           g
                                           (fail! where ": " o " takes a fn of one argument, (fn [v] ...), "
                                                  "or a one-line spec fn of one, had " (pr-str f))))]))])))

;; --- the environment: events from outside --------------------------------------------

(defn- env-fn
  "Guard or effect f of event e of an `on`, as a fn of the value at the
  step and the event's parameters, (fn [v p] ...): a (fn [v] ...) is
  given the parameters too, a spec fn's name is called with both."
  [where e k f]
  (cond
    (and (seq? f) (= 'fn (first f)) (vector? (second f)) (= 3 (count f)) (#{1 2} (count (second f))))
    (if (= 1 (count (second f))) (list 'fn (conj (second f) '_params) (nth f 2)) f)
    (symbol? f) (list 'fn '[v params] (list f 'v 'params))
    :else (fail! where ": " e "'s " k " is a fn of the value and the event's parameters,"
                 " (fn [v] ...) or (fn [v params] ...), had " (pr-str f))))

(defn- env-with
  "The :with of an `on` or its event: parameter name -> the set it is drawn from."
  [where w]
  (when-not (and (map? w) (seq w) (every? simple-sym? (keys w)))
    (fail! where ": :with takes a map of parameter names to the sets they are drawn from,"
           " {p #{:a :b}}, had " (pr-str w)))
  (vec (for [[p s] w]
         [(keyword p) (if (and (seq? s) (= 'fn (first s)))
                        (env-fn where p :with s)
                        s)])))

(defn- on-shape!
  "Fail unless an `on` (at where) names its steps, takes its events, and
  opens, if at all, with {:with ..}."
  [where from args opts evs]
  (when-not (or (= :any from) (simple-sym? from)
                (and (vector? from) (seq from) (every? simple-sym? from)))
    (fail! where ": names a step, a vector of steps or :any, had " (pr-str from)))
  (when-not (contains? #{1 2} (count args))
    (fail! where " takes its events, and may open with {:with {p set}}: (on step {:event target})"))
  (when (and opts (not (and (map? opts) (= [:with] (keys opts)))))
    (fail! where ": the map before its events takes only :with, the parameters its events share, had "
           (pr-str opts)))
  (when-not (and (map? evs) (seq evs) (every? keyword? (keys evs)))
    (fail! where " takes a map of event keywords to targets or {:to .. :with .. :when .. :by ..}, had "
           (pr-str evs))))

(defn- env-event
  "Event e of an `on` (at where), given v, a target or a map, as
  registered: {:to :with :when :by}."
  [where e v]
  (cond
    (or (keyword? v) (simple-sym? v)) {:to v}
    (map? v)
    (do (when-let [bad (seq (remove #{:to :with :when :by :fair} (keys v)))]
          (fail! where ": " e " takes :to, :with, :when, :by and :fair, had " (pr-str bad)))
        (when (and (contains? v :fair) (not (contains? live-forms/kinds (:fair v))))
          (fail! where ": " e "'s :fair is :weak or :strong, had " (pr-str (:fair v))))
        (when (and (contains? v :to) (not (or (keyword? (:to v)) (simple-sym? (:to v)))))
          (fail! where ": " e "'s :to is a step or an outcome keyword, had " (pr-str (:to v))))
        (cond-> (select-keys v [:to :fair])
          (:with v) (assoc :with (env-with where (:with v)))
          (:when v) (assoc :when (env-fn where e :when (:when v)))
          (:by v) (assoc :by (env-fn where e :by (:by v)))))
    :else (fail! where ": " e " maps to its target or to {:to .. :with .. :when .. :by ..}, had " (pr-str v))))

(defmacro on
  "In a behaviour spec, events the environment may bring at a step: a
  request, a timeout, a failure, anything the code does not choose.
  `from` is a step, a vector of steps, or :any for every step (the
  root-level transitions of a statechart).  Each event maps to its
  target, or to a map:

    (on await {:paid    {:with {amount (interval 1 100)}
                         :by   (fn [v {:keys [amount]}] (assoc v :paid amount))}
               :timeout {:when (fn [v] (:deadline v))}})
    (on :any  {:cancel :cancelled})

  :to is where the event leads, a step or an outcome in :out; an event
  the step's own row in the graph names leads where the row says.  A step
  whose every outcome is an event is a wait step: it has no code, and the
  environment alone moves the run on from it.  :with draws parameters,
  each from a set (a collection, (interval lo hi), (cross s ..),
  (powerset s), (maps-of d r), Int or Nat), as quint's `nondet p =
  S.oneOf()`; :when is the guard, a fn of the value at the step and the
  parameters, which says when the event may happen; :by is its effect,
  the value it passes on (the value as it was, without one).  An `on`
  may open with a map of shared parameters, {:with {p procs}}, drawn
  once for all its events, as quint's `nondet p = procs.oneOf() any {
  a(p), b(p) }`.

  A run at a step does any action enabled there: the step itself, when
  it has code, or one of its events whose guard holds for some
  parameters.  A run at a wait step where none is enabled is deadlocked,
  which the check reports."
  [from & args]
  (let [where (str "`on " (pr-str from) "`")
        [opts evs] (if (= 2 (count args)) args [nil (first args)])]
    (on-shape! where from args opts evs)
    (let [shared (when opts (env-with where (:with opts)))
          events (vec (for [[e v] evs] [e (env-event where e v)]))]
      `(-register! '~(ns-name *ns*) :on
                   '~(cond-> {:from from :events events} shared (assoc :with shared))))))

;; --- liveness: fairness and temporal properties ----------------------------------------

(defn- live-form!
  "f's value, or a failure with its message when it throws (writ.spec.liveness-forms)."
  [f]
  (when-not (bgraph/behaviour? (get @registry (ns-name *ns*)))
    (fail! "`fair` and `temporal` belong to a behaviour spec, after its `graph`"))
  (try (f) (catch clojure.lang.ExceptionInfo x (fail! (ex-message x)))))

(defmacro fair
  "In a behaviour spec, TLA+'s fairness of an action: (fair :weak a), WF, a fair
  behaviour does not leave a continuously enabled a untaken forever; (fair :strong a),
  SF, nor one enabled infinitely often.  a is a step (its code), an :event (wherever it
  arrives), [step :event], or (or a ..), one action.  Only a step of a that changes the
  state counts as taking it.  Without fairness a behaviour may stutter at any state, so
  a `temporal` property that needs progress fails with a lasso that stutters.  An `on`'s
  event may say {:fair :weak} itself."
  [kind a]
  (let [f (live-form! #(live-forms/parse-fair kind a))]
    `(-register! '~(ns-name *ns*) :fair-decl '~f)))

(defmacro temporal
  "In a behaviour spec, a property of its behaviours under its fairness, as a TLA+ or
  quint `temporal`: (eventually p), (leads-to p q), (infinitely-often p) or (always p);
  p a step, an outcome in :out, (fn [v] ..) of the value, (e pred), (or ..), (and ..),
  (not ..) or (enabled a).  Or an action property, TLA+'s [][A]_v, quint's
  always(A.orKeep(v)): (always-action (fn [s s'] ..) :keep [:k ..]), every step either
  meets A, of its state before and after, or leaves the view, the value's entries under
  those keys (or (fn [s] ..) of it; the whole state without :keep), as it was; and
  (=> (eventually (always-action ..)) (eventually p)) or (.. (infinitely-often p))
  (writ.spec.action).  Searched over every state from each input: a fair lasso that
  breaks it is a failure, shown as the lasso, or for an action property the run to the
  step that breaks it; none within the bounds is tested.  An action property is proved
  by induction over the transitions, or by a model check's reachable set, with :invariant
  its region as a rank's.  Options: :fair [[:weak a] ..], fairness this property alone assumes; :rank, a
  ranking, (fn [v] nat) or {step (fn [v] nat)}, that every step keeps or lowers and a
  fair step lowers until q, its obligations laws and its composition checked by the
  kernel (writ.lean.temporal); :within, the region the rank stays in; :via, the fair
  action that makes progress when the spec declares several; :enable-rank, for a strongly
  fair :via, SF1's second rank, which the steps of :enable-via (or the one other fairness)
  lower until :via is enabled.  A first wait step :via does not leave needs no rank: the
  run gets past it under the fairness that leaves it."
  [nm formula & opts]
  (let [t (live-form! #(live-forms/parse-temporal nm formula opts))]
    `(-register! '~(ns-name *ns*) :temporal-decl '~t)))

;; --- step laws: ensures, when, changes, at ------------------------------------------

(defn- params-of-pred
  "The number of parameters predicate p takes: a (fn [..] test) form's, a
  one-line spec fn's, or nil for another fn's name."
  [p]
  (cond (and (seq? p) (= 'fn (first p)) (= 3 (count p)) (vector? (second p))
             (every? simple-sym? (second p)))
        (count (second p))
        (symbol? p) (some-> (get (surface/one-line-helpers (ns-name *ns*)) p) first count)))

(defn- step-pred
  "Predicate p of a step law, checked to take one of the counts ns of
  parameters (a fn of another namespace is taken at its word), and a
  one-line spec fn inlined as its (fn [..] body); nil when it is neither.
  A destructuring parameter is bound in the body (surface/plain-params)."
  [p ns]
  (when-let [p (when (or (and (seq? p) (= 'fn (first p))) (symbol? p)) (surface/plain-params p))]
    (let [k (params-of-pred p)]
      (cond (and k (contains? ns k)) (if (symbol? p) (named-guard "" p k) p)
            (and (nil? k) (symbol? p)) p))))

(defn- frame-keys?
  "Is ks what a frame names: a vector of keys and paths to keys?"
  [ks]
  (and (vector? ks)
       (every? #(or (keyword? %) (simple-sym? %) (and (vector? %) (seq %) (every? keyword? %))) ks)))

(defn- step-law-form
  "What a step law of kind k on step expands to: its registration, after
  checking its shape.  v is a step's predicate, or a map of its outcomes
  to them."
  [k step v]
  (let [where (str "`" (name k) " " step "`")
        one (fn [x] (case k
                      :ensures (step-pred x #{2 4})
                      :when (step-pred x #{1 2 3 4})
                      :changes (when (frame-keys? x) x)
                      :at (step-pred x #{1 2})))
        what (case k
               :ensures " takes a relation of the step's input and result, (fn [s s'] test), or with the spec's vars before and after it, (fn [s s' v v'] test), or a map of outcomes to them, {:found (fn [s s'] ...)}"
               :when " takes a map of outcomes to guards, each of the step's input, (fn [s] test), or of its input and result, (fn [s s'] test), or with the spec's vars as the step is entered, (fn [s s' v] test), and as it leaves them, (fn [s s' v v'] test): {:authorized (fn [s] ...)}"
               :changes " takes the keys the step may change, [:profile :error], and the vars it may update, or a map of outcomes to them, {:found [:profile]}"
               :at " takes a predicate of the value entering the step, (fn [s] test), or of it and the spec's vars, (fn [s v] test)")
        bad! #(fail! where what ", had " (pr-str v))]
    (when-not (or (simple-sym? step) (= :all step))
      (fail! "`" (name k) "` names a step of the graph, had " (pr-str step)))
    (let [law (cond
                (and (map? v) (contains? #{:ensures :when :changes} k))
                (do (when-not (and (seq v) (every? keyword? (keys v))) (bad!))
                    {:by (into {} (for [[o x] v] [o (or (one x) (bad!))]))})
                (= :when k) (bad!)
                :else {:all (or (one v) (bad!))})]
      `(-register! '~(ns-name *ns*) :step-law '~(assoc law :kind k :step step)))))

;; --- the step forms of a graph of types --------------------------------------------

(defn- type-step-name?
  "Is x how a step of a graph of types is named: its fn, or [State fn]?"
  [x]
  (or (simple-sym? x) (and (vector? x) (= 2 (count x)) (every? simple-sym? x))))

(defn- inline-guard
  "Guard g, a fn form, or the name of a one-line spec fn as its own
  (fn [params] body), so the step and its laws share one guard and each
  clause of it is seen; any other name as it is."
  [g]
  (if-let [[ps body] (when (symbol? g) (get (surface/one-line-helpers (ns-name *ns*)) g))]
    (list 'fn ps body)
    g))

(defn- map-vals-in-order
  "Map m with f applied to each value, its keys in the order written."
  [f m]
  (reduce (fn [acc [k v]] (assoc acc k (f v))) m m))

(defn- type-step-form
  "What a step form of kind k (:when, :changes, :by) of a graph of types
  expands to: its registration, once its shape is checked.  v is its
  value for the step, or a map of the step's targets to values; opts
  carry a guard's :else."
  [k step v opts]
  (let [where (surface/step-label k step)
        target-map? (and (map? v) (seq v) (every? simple-sym? (keys v)))
        bad! (fn [what] (fail! where " takes " what ", had " (pr-str v)))]
    (when-not (type-step-name? step)
      (fail! "`" (name k) "` names a step of the graph by its fn, or [State fn] for the ann that"
             " steps from State, had " (pr-str step)))
    (when-let [bad (seq (remove #{:else} (keys opts)))]
      (fail! where " has unknown options " (pr-str bad) "; a guard takes :else"))
    (when (and (contains? opts :else) (map? v))
      (fail! where ": :else goes with one guard; where no case of a step of cases holds, the state is kept"))
    (let [v (case k
              :when (cond target-map? (map-vals-in-order inline-guard v)
                          (or (symbol? v) (and (seq? v) (= 'fn (first v)))) (inline-guard v)
                          :else (bad! "a guard, (fn [state arg ...] test) or the name of a fn of the spec, or a map of the step's targets to guards"))
              :changes (if (or (vector? v) target-map?)
                         v
                         (bad! "the keys of a record state the step may change, or paths into it, [:k [:k (arg 1)]], or a map of the step's targets to them"))
              :by (if (or (set? v) (and target-map? (every? set? (vals v))))
                    v
                    (bad! "the set of roles that may take the step, #{:owner}, or a map of the step's targets to them")))]
      `(-register! '~(ns-name *ns*) :type-step '~[k step v opts]))))

(defmacro by
  "In a spec whose graph's states are types, who may take a step: the set
  of roles, with the graph's :actors naming the argument that acts and
  the key of it that holds its role.  Anyone else is refused, and the
  state kept, as by a guard; with the step's own `when`, both must hold.

    (by close #{:owner})
    (graph {:actors {:type User :role :role}})"
  [step roles]
  (when (bgraph/behaviour? (get @registry (ns-name *ns*)))
    (fail! "`by " step "`: who may take a step is said of a graph of types; a behaviour spec's steps"
           " are not taken by anyone"))
  (type-step-form :by step roles {}))

;; --- which code does a step ---------------------------------------------------------

(declare step-map-form)

(defmacro step
  "In a behaviour spec, the code that does a step the target has no fn of
  that name for: another fn, or several, each given the one before's
  result, the first the step's input.  A name is a fn of the target, or
  of another namespace through the spec's aliases.

    (step hold reserve)
    (step charge [price settle])        ; the step is (settle (price s))

  The step is then read, routed and checked as a fn step would be: its
  outcomes from the code of (settle (price s)), a call of them nested so
  as a call of the step, and its laws over that call.

  For code with no fn per step, one fn that takes the program's state one
  step on (the header's :step), a step may be a state instead, a
  predicate of that state:

    (spec app.door {:in {:door Door} :out {:gone Any} :step turn})
    (step locked (fn [s] (= :locked (:phase s))))

  The step is then the header's fn on a value in that state, and its
  outcomes are the states its edges lead to: an edge to a step that is a
  state is taken when the result is in that state, and an edge to an
  outcome in :out when it is in none of the graph's states (with more
  than one such edge, `outcomes` says which is which).  Every value that
  reaches it must be in the state, a law `g:step:at`."
  [nm fns]
  (let [where (str "`step " nm "`")
        fs (if (vector? fns) fns [fns])
        e (get @registry (ns-name *ns*))]
    (when (and (seq? fns) (= 'fn (first fns)))
      (when-not (and (bgraph/behaviour? e) (simple-sym? (:step e)))
        (fail! where ": a step named by a state, a predicate of the program's state, is a step of the"
               " fn the spec's header names with :step, the one that takes the state one step on;"
               " give it, (spec target {:in .. :out .. :step f})"))
      (when-not (and (= 3 (count fns)) (vector? (second fns)) (= 1 (count (second fns))))
        (fail! where " takes a predicate of the state, (fn [s] test), had " (pr-str fns))))
    (if (and (seq? fns) (= 'fn (first fns)))
      `(-register! '~(ns-name *ns*) :step-state '~[nm fns])
      (step-map-form where e nm fs fns))))

(defn- step-map-form
  "What (step nm f) or (step nm [f ...]) expands to, once checked."
  [where e nm fs fns]
  (do
    (when-not (bgraph/behaviour? e)
      (fail! where ": a step form maps a step of a behaviour spec's graph, one whose header gives :in or :out,"
             " to the code that does it"))
    (when-not (simple-sym? nm)
      (fail! "`step` names a step of the graph, had " (pr-str nm)))
    (when-not (and (seq fs) (every? symbol? fs))
      (fail! where " takes the fn that does the step, or a vector of fns each given the one before's"
             " result, had " (pr-str fns)))
    (when (some #{nm} fs)
      (fail! where " maps the step to itself"))
    `(-register! '~(ns-name *ns*) :step-map '~[nm (mapv surface/resolve-callee fs)])))

(defmacro ensures
  "In a behaviour spec, what a step guarantees: a relation of the input it
  is given, s, and what it passes on along its edge, s', for every
  outcome or per outcome.

    (ensures fetch-profile {:found (fn [s s'] (= (:user-id s) (-> s' :profile :id)))})
    (ensures fetch-profile (fn [s s'] (map? s')))

  A law, `g:step:outcome:ensures` (`g:step:ensures` for every outcome),
  that every input that reaches the step and gives the outcome meets it.
  On a nested spec it is checked against that spec's :in and :out alone:
  the interface must promise it."
  [step v]
  (step-law-form :ensures step v))

(defmacro changes
  "In a behaviour spec, the frame of a step: the keys, or paths to keys, of
  the map it is given that it may change, for every outcome or per
  outcome; every other key it passes on as it was.

    (changes fetch-profile {:found [:profile]})

  A law, `g:step:outcome:changes` (`g:step:changes`).

  In a spec whose graph's states are types, the frame of a step from a
  record state: the keys it may change, or paths into the state whose
  parts may be the step's arguments, (arg 1) the first after the state;
  a map of targets to them gives each case of a step of cases its own.
  The step is named as `when` names it.  Law `g:state:f:frame`.

    (changes award [:points])
    (changes lend [[:copies (arg 2)] [:members (arg 1)]])"
  [step v]
  (let [e (get @registry (ns-name *ns*))]
    (if (and e (not (bgraph/behaviour? e)))
      (type-step-form :changes step v {})
      (step-law-form :changes step v))))

(defn- state-at-form
  "What (at State pred) expands to in a spec without :in or :out: what
  holds of every value of state State of the graph of types, wherever it
  comes from."
  [t pred]
  (let [where (str "`at " t "`")
        p (when (simple-sym? t) (step-pred pred #{1}))]
    (when-not (simple-sym? t)
      (fail! "`at` names a state of the graph by its type, had " (pr-str t)))
    (when-not (and (seq? p) (= 'fn (first p)))
      (fail! where " takes a predicate of the state's value, (fn [v] test), or a one-line spec fn of one"
             " argument, had " (pr-str pred)))
    `(-register! '~(ns-name *ns*) :state-at '~[t (second p) (nth p 2)])))

(defmacro at
  "In a behaviour spec, what holds of every value that reaches a step, or,
  with no step, every step.

    (at fetch-profile (fn [s] (pos? (:user-id s))))

  A law, `g:step:at`, over the inputs that reach the step."
  ([pred] (step-law-form :at :all pred))
  ([step pred]
   (if (bgraph/behaviour? (get @registry (ns-name *ns*)))
     (step-law-form :at step pred)
     (state-at-form step pred))))

;; --- temporal patterns: properties over whole runs ------------------------------------

(defn- inline-preds
  "Pattern form f with each predicate that names a one-line spec fn of
  one argument given as that fn's (fn [v] body)."
  [where f]
  (let [pred? (fn [x] (and (seq? x) (= 2 (count x)) (symbol? (second x)) (not= 'or (first x))))]
    (walk/prewalk #(if (pred? %) (list (first %) (named-guard where (second %) 1)) %) f)))

(defn- state-rule-form
  "What a pattern expands to in a spec without :in or :out: (never a b)
  or (before a b) over the states of its graph, two types or two
  values."
  [[k & args :as form]]
  (let [[a b] args
        value? #(not (or (symbol? %) (seq? %)))]
    (when-not (and (contains? #{'never 'before} k) (= 2 (count args))
                   (or (and (simple-sym? a) (simple-sym? b)) (and (value? a) (value? b))))
      (fail! "`" (pr-str form) "`: in a spec without :in or :out, a pattern is (never a b) or (before a b)"
             " over its graph's states, two types or two values; the other patterns range over the runs of a"
             " behaviour graph, in a spec whose header gives :in or :out"))
    `(-register! '~(ns-name *ns*) :state-rule '~[(keyword k) a b])))

(defn- pattern-form
  "What a temporal pattern form expands to: its registration, once its
  shape is checked (writ.spec.temporal/parse)."
  [form]
  (if-not (bgraph/behaviour? (get @registry (ns-name *ns*)))
    (state-rule-form form)
    (let [form (inline-preds (str "`" (first form) "`") form)]
    (try (temporal/parse form)
         (catch clojure.lang.ExceptionInfo x (fail! (ex-message x))))
    `(-register! '~(ns-name *ns*) :pattern '~form))))

(defmacro never
  "In a behaviour spec, an event no run meets: (never :error), or within a
  scope, (never :error (after :fetch-profile/found)).  (never a b) is b
  never after a.  An event is a step (entering it), :step/outcome, an
  outcome in :out (the run ending there), (or e ...), (e pred) or
  (fn [v] ...), a predicate of the value at any point.  A scope is
  (globally), (before r), (after q), (between q r) or (after q :until r).
  Decided over the graph where it can be; else a law, `g#never`, over
  the runs."
  [& args]
  (pattern-form (cons 'never args)))

(defmacro always
  "In a behaviour spec, an event every step a run enters meets, in its
  scope: (always (fn [s] (some? (:user-id s))) (after validate-session)).
  See `never` for events and scopes.  Law `g#always`."
  [& args]
  (pattern-form (cons 'always args)))

(defmacro once
  "In a behaviour spec, an event every run meets, in its scope:
  (once validate-session).  See `never`.  Law `g#once`."
  [& args]
  (pattern-form (cons 'once args)))

(defmacro before
  "In a behaviour spec, a comes before b: no run meets b, in its scope,
  without having met a first.  (before validate-session fetch-profile).
  See `never`.  Law `g#before`."
  [& args]
  (pattern-form (cons 'before args)))

(defmacro after
  "In a behaviour spec, b comes after a: every a, in its scope, is
  followed by a b on every run that finishes.  (after :pay/paid issue).
  See `never`.  Law `g#after`."
  [& args]
  (pattern-form (cons 'after args)))

(defmacro leads-to
  "In a behaviour spec, every run that meets a goes on to meet b: as
  `after`, and a loop that may avoid b forever breaks it, so it needs
  the runs to finish.  (leads-to parse-request (or :done :error)).  See
  `never`.  Law `g#leads-to`."
  [& args]
  (pattern-form (cons 'leads-to args)))

(def ^:private value-graph-keys #{:name :step :final :states :events})

(defn- value-rows!
  "Fail unless rows are the rows of graph `where`: a value and the map of
  each event, a value, to the state it leads to.  The rows, paired."
  [where rows]
  (when-not (and (seq rows) (even? (count rows)))
    (fail! where " takes its rows after the map: a state and the state each event takes it to, "
           "[:Logo] {[:Timeout] [:Title]} ..."))
  (let [pairs (partition 2 rows)]
    (doseq [[st es] pairs]
      (when (symbol? st)
        (fail! where ": a row's state is a value, had the symbol " st
               "; a graph whose states are types takes its steps from the anns"))
      (when-not (and (map? es) (not-any? symbol? (keys es)) (not-any? symbol? (vals es)))
        (fail! where ": the row of " (pr-str st) " maps each event, a value, to the state it leads to, had "
               (pr-str es))))
    (when-not (apply distinct? (map first pairs))
      (fail! where " has two rows for one state"))
    pairs))

(defn- value-graph
  "What (graph {:step f ..} row ...) expands to: a graph whose states are
  values, a machine."
  [opts rows]
  (let [nm (or (:name opts) (:step opts))
        where (str "`graph " nm "`")]
    (when-not (simple-sym? (:step opts))
      (fail! where " :step names the target fn that steps its states, had " (pr-str (:step opts))))
    (when-let [bad (seq (remove value-graph-keys (keys opts)))]
      (fail! where " has unknown options " (pr-str bad) "; a graph of values takes "
             (str/join ", " (map str (sort value-graph-keys)))
             (when (some #{:never :before} bad) ", with `never` and `before` for paths")))
    (doseq [k [:final :states :events]]
      (when (and (contains? opts k) (not (vector? (get opts k))))
        (fail! where " " k " is a vector of values, had " (pr-str (get opts k)))))
    (let [pairs (value-rows! where rows)]
      `(-register! '~(ns-name *ns*) :value-graph
                   '~[nm (merge {:step (:step opts) :start (ffirst pairs)
                                 :transitions (into {} (map vec pairs))}
                                (select-keys opts [:final :states :events]))]))))

(defn- type-graph
  "What (graph {rules}) expands to in spec e: the rules of the graph of
  types the anns make."
  [e opts rows]
  (let [nm (or (:name opts) (surface/default-graph-name e))
        where (str "`graph " nm "`")
        ks (conj (disj surface/rule-keys :never :before) :name)]
    (when (seq rows)
      (fail! where ": a graph whose states are types takes its steps from the anns, so it has no rows;"
             " rows of values, state {event state}, need :step, the fn that steps them"))
    (when-let [bad (seq (remove ks (keys opts)))]
      (fail! where " has unknown options " (pr-str bad) "; it takes " (str/join ", " (map str (sort ks)))
             (when (some #{:never :before} bad) "; :never and :before are now (never A B) and (before A B)")))
    `(-register! '~(ns-name *ns*) :graph-rules '~[nm (dissoc opts :name)])))

(defn- state-graph
  "What (graph opts row ...) expands to in a spec e with no :in or :out:
  a graph of values when opts names its :step, else the rules of the
  graph of types the anns make."
  [e opts rows]
  (when-not (or (nil? (:name opts)) (simple-sym? (:name opts)))
    (fail! "`graph` :name is a simple symbol, had " (pr-str (:name opts))))
  (if (contains? opts :step)
    (value-graph opts rows)
    (type-graph e opts rows)))

(defmacro proof-of
  "Name the spec this namespace proves.  A proof namespace holds what the
  prover needs and the spec should not say: lemmas and hints.  The agent
  writes it; the spec stays the contract.  writ finds it by name, my.sort-proof
  for my.sort-spec, or by check's :proof option."
  [spec-ns]
  (when-not (simple-sym? spec-ns)
    (fail! "`proof-of` names a spec namespace symbol, had: `" (pr-str spec-ns) "`"))
  `(-register-proof! '~(ns-name *ns*) :proves '~spec-ns))

(defmacro lemma
  "A law about the code that helps prove the spec's laws:

    (lemma insert-keeps-sorted
      (forall [x Nat, xs (List Nat)] (=> (ascending? xs) (ascending? (insert x xs)))))

  It is tested and must be proved, like a law the spec demands proof of;
  once proved, the spec's laws may cite it.  It is not part of the spec:
  it counts toward no law, and no stand-in is judged by it."
  [nm prop]
  (when-not (simple-sym? nm)
    (fail! "a `lemma` name must be a simple symbol: `" (pr-str nm) "`"))
  `(-register-proof! '~(ns-name *ns*) :lemma '~{:name nm :kind :lemma :prop prop}))

(defmacro hint
  "Tell the prover how to prove one of the spec's laws (or a lemma):

    (hint sorted {:induct xs :use [insert-keeps-sorted]})

  :induct, the variable to try induction on first; :vary, the other
  variables the induction hypothesis holds at every value of, not just
  the goal's -- an accumulator a fold passes on, say; :use, the only
  lemmas and laws the proof may cite; :strategy, one of :symbolic (run
  the code on symbolic values), :induction or :rewriting; :fuel, the
  rewrites one attempt may make.  A hint only steers the search: a proof it finds is
  checked like any other."
  [law-name m]
  (let [where (str "`hint " law-name "`")]
    (when-not (simple-sym? law-name)
      (fail! "a `hint` names a law by its simple symbol, had: `" (pr-str law-name) "`"))
    (hint-opts! where m)
    `(-register-proof! '~(ns-name *ns*) :hint '~[law-name m])))

(defmacro decreases-via
  "Hint every generated `f:decreases:N` law of fn f; a `hint` on one of
  those names wins for that law. Needed only when the prover cannot prove
  them unaided."
  [f m]
  (when-not (simple-sym? f)
    (fail! "`decreases-via` needs a simple fn name, had: `" (pr-str f) "`"))
  (hint-opts! (str "`decreases-via " f "`") m)
  `(-register-proof! '~(ns-name *ns*) :decreases-via '~[f m]))

(defmacro throws?
  "In a law: does evaluating expr throw?  A lazy seq it returns, and any
  inside what it returns, is realised first, since that is where its
  elements are computed.  An
  error writ raises -- an argument or a result that breaks a signature --
  is rethrown, not counted: it says the law misuses the code, not that
  the code throws.

    (law past-the-end-throws
      (forall [v (Vec Nat), i Nat] (= (throws? (at v i)) (>= i (count v)))))"
  [expr]
  `(try (let [v# ~expr] (walk/postwalk identity v#) false)
        (catch Throwable e#
          (if (:writ/error (ex-data e#)) (throw e#) true))))

(defn- register-laws [spec-ns laws extra]
  `(do ~@(for [lw laws]
           `(-register! '~spec-ns :law '~(merge lw extra)))))

(defmacro lawful
  "State that fn f belongs to a family of operations, and so meets every
  law of that family.  The types come from the fns' `ann`s.

    (lawful by-age :order)          ; a comparator: reflexive, antisymmetric, transitive
    (lawful same-key? :equivalence) ; reflexive, symmetric, transitive
    (lawful merge-totals :semigroup); associative
    (lawful merge-totals :monoid)   ; associative, with the empty value as identity
    (lawful plus :monoid {:identity 0 :commutative true})
    (lawful normalize :idempotent)  ; (f (f x)) is (f x)
    (lawful [get-name set-name] :lens) ; get-put, put-get, put-put

  Each law is named kind:f:law, as order:by-age:transitive.  A monoid on a
  collection or string has the empty one as identity unless :identity
  says otherwise.  A law that compares the values two calls build does so
  with `same`, so a NaN, in a Double! or under an open record's other key,
  is the same as itself."
  ([fs kind] `(lawful ~fs ~kind {}))
  ([fs kind opts]
   (let [spec-ns (ns-name *ns*)]
     (register-laws spec-ns (fam/lawful-laws (:anns (get @registry spec-ns)) fs kind opts)
                    {:family kind}))))

(defmacro inverse
  "State that decode undoes encode: (decode (encode x)) is x for every x
  encode's `ann` takes.  {:on T} narrows those x; {:both true} also asks
  (encode (decode y)) to be y.  The law is named inverse:decode:encode."
  ([decode encode] `(inverse ~decode ~encode {}))
  ([decode encode opts]
   (let [spec-ns (ns-name *ns*)]
     (register-laws spec-ns (fam/inverse-laws (:anns (get @registry spec-ns)) decode encode opts)
                    {:family :inverse}))))

(defmacro rejects
  "Name an implementation of fn f that is wrong: a plausible mistake the
  spec must rule out.  Some law has to fail when f is replaced by it, or
  the check fails, naming it as a gap in the spec.

    (rejects isort (fn [xs] (sort (distinct xs))))   ; duplicates must stay

  The fn is evaluated in the spec namespace, so it may use the spec's
  helpers.  It joins the stand-ins writ makes itself, and is judged with
  them."
  [f impl]
  (let [spec-ns (ns-name *ns*)
        sig (get-in @registry [spec-ns :anns f])
        n (count (:params sig))]
    (when-not (simple-sym? f)
      (fail! "`rejects` names a fn of the target, had " (pr-str f)))
    (when-not sig
      (fail! "`rejects " f "` needs (ann " f " [...]) before it, to judge the implementation it rejects"))
    (when-not (and (seq? impl) (contains? '#{fn fn*} (first impl)) (vector? (second impl))
                   (= n (count (second impl))))
      (fail! "`rejects " f "` takes (fn [" (str/join " " (take n (map #(str (char (+ 120 %))) (range))))
             "] ...), a fn of `" f "`'s " n " argument(s), had " (pr-str impl)))
    `(-register! '~spec-ns :reject '~{:fn f :impl impl})))

(defmacro fails
  "Declare a way fn f fails: it returns the failure tagged `tag` exactly
  when `pred`, over f's arguments, holds.

    (fails withdraw :Zero (fn [bal amt] (zero? amt)))
    (fails withdraw :Insufficient (fn [bal amt] (< bal amt)))

  A failure is a value: the keyword, a vector headed by it ([:Zero]), or a
  map with it at :error.  When several conditions hold, the one declared
  first wins, so each later condition is read with the earlier ones
  false.  Two laws come of each: f:fails:Tag, the iff, and
  f:fails:Tag:reachable, that some input makes f return it."
  [f tag pred]
  (let [spec-ns (ns-name *ns*)
        e (get @registry spec-ns)
        earlier (distinct (keep #(when (= f (:fn (:fails %))) (:fails %)) (:laws e)))]
    (register-laws spec-ns (fam/fails-laws (:anns e) (:data e) f tag pred earlier)
                   {:fails {:fn f :tag tag :pred pred}})))

(defmacro effects
  "Pin what fn f does beyond computing its result: a set of :io, :state,
  :time, :random and :host (interop writ cannot place), #{} for none.

    (effects shell/serve #{:io})
    (effects shell/record! #{:io :state})
    (effects handle #{})

  writ reads the set from the effect primitives f's code names, println
  and spit, swap! and reset!, System/currentTimeMillis, rand, and from
  everything f calls across the project's namespaces.  The check fails
  where they differ: a change that makes f do more, or less, must say so
  here."
  [f allowed]
  (when-not (symbol? f)
    (fail! "`effects` names a fn, had " (pr-str f)))
  (when-not (and (set? allowed) (every? effects-ns/kinds allowed))
    (fail! "`effects " f "` takes a set; effects are among " (pr-str (sort effects-ns/kinds))
           ", had " (pr-str allowed)))
  `(-register! '~(ns-name *ns*) :effects '~[(resolve-callee f) allowed]))

(defmacro fake
  "Replace effect fn f with impl while the check runs the spec's shell
  laws and faults; each call of it is logged.

    (fake shell/charge! (fn [card amount] :charged))"
  [f impl]
  (when-not (symbol? f)
    (fail! "`fake` names a fn, had " (pr-str f)))
  ;; its source too: the kernel route reads a faked fn as its fake (writ.spec.fakes)
  `(-register! '~(ns-name *ns*) :fake ['~(resolve-callee f) ~impl '~impl]))

(defmacro store
  "A store the spec's fakes keep what the shell saves in: an atom of the
  spec's own, named nm, holding values of shape T.

    (store orders (Map Int Order))
    (fake shell/save! (fn [id o] (swap! orders assoc id o)))

  A shell law sets it, as a behaviour spec's vars are set, with
  writ.spec.vars/with-vars, to a binder of shape T, and reads it with
  vars-now or @.  Taken to the kernel (:kernel), such a law is checked
  over the shell's source with each faked fn read as its fake and the
  store and the shell's own atoms passed as state
  (writ.lean.clj-model.state), so what it says of the saved state is
  proved for every input, not only run."
  [nm shape]
  (when-not (simple-symbol? nm)
    (fail! "`store` takes a name and a shape, (store orders (Map Int Order)), had " (pr-str nm)))
  `(do (defonce ~nm (atom nil))
       (-register! '~(ns-name *ns*) :store {:name '~nm :shape '~shape})))

(defmacro run
  "Run expr against the fakes: {:result r} or {:error msg}, with :calls,
  each call of a faked fn as {:name :args}, in order.  Read it with
  `called` and `before?`."
  [expr]
  `(fakes/run* (fn [] ~expr)))

(def called fakes/called)
(def before? fakes/before?)

(defn- forall-parts!
  "[binders body] of a shell law's or fault's (forall [x T ...] body)."
  [what nm prop]
  (let [[head binders body & more] (when (seq? prop) prop)]
    (when-not (and (= 'forall head) (vector? binders) (even? (count binders))
                   (every? simple-symbol? (take-nth 2 binders)) (some? body) (empty? more))
      (fail! "`" what " " nm "` takes (forall [x Type ...] body), had " (pr-str prop)))
    [binders body]))

(defmacro shell-law
  "A law of an effect shell, run on drawn arguments with the spec's fakes
  in place: `run` a shell fn and say what it returned and called.

    (shell-law charges-once
      (forall [o Order]
        (let [r (run (shell/checkout o))]
          (and (= 1 (count (called r shell/charge!)))
               (before? r shell/reserve! shell/charge!)))))

  A shell law that would reach an effect no fake replaces, other than
  :state, fails without running."
  [nm prop]
  (when-not (symbol? nm)
    (fail! "shell law name must be a symbol, got " (pr-str nm)))
  (let [[binders body] (forall-parts! "shell-law" nm prop)]
    `(-register! '~(ns-name *ns*) :shell-law
                 {:name '~nm :binders '~binders :body '~body
                  :f (fn [~@(take-nth 2 binders)] ~body)})))

(defmacro faults
  "Make each named fn fail in turn, the others faked, and hold the shell
  to the answer it gives for that failure: a vector tagged with its tag.

    (faults each-failure-answered
      (forall [o Order] (shell/checkout o))
      {shell/charge! :PaymentDown, shell/reserve! :OutOfStock})

  A run that throws, or answers otherwise, fails it, and so does a fn the
  shell never calls."
  [nm prop tags]
  (let [[binders body] (forall-parts! "faults" nm prop)]
    (when-not (and (map? tags) (seq tags) (every? symbol? (keys tags)) (every? keyword? (vals tags)))
      (fail! "`faults " nm "` takes a map of fn to the tag its failure answers, had " (pr-str tags)))
    `(-register! '~(ns-name *ns*) :fault
                 {:name '~nm :binders '~binders :body '~body
                  :faults '~(into {} (for [[f t] tags] [(resolve-callee f) t]))
                  :f (fn [~@(take-nth 2 binders)] ~body)})))

(defmacro recorded
  "Hold the spec to calls recorded from real use: path names an EDN vector
  of {:fn f :args [...] :result r}, as `record` writes it.  Each call must
  be of a signed fn, fit its ann and contracts, agree with its fails
  forms, and still give the result it gave.

    (recorded \"test/calls/withdraw.edn\")"
  [path]
  (when-not (string? path)
    (fail! "`recorded` takes the path of an EDN file, had " (pr-str path)))
  `(-register! '~(ns-name *ns*) :recorded ~path))

(defn record
  "Call thunk with the target's signed fns logging their outermost calls,
  appended to the EDN file at path for a spec's `recorded` to check;
  returns what thunk returns.

    (spec/record 'my.spec \"test/calls/withdraw.edn\" #(run-the-app))"
  [spec-ns path thunk]
  (recorded-ns/record-calls (instrument/entry spec-ns nil) path thunk))

(def drive values/drive)

(defmacro runner
  "Hold shell fn f, which runs the target's core for real, to connecting
  it: f calls the core's start and step fns and perform, the fn that does
  each request, and does no effect but through perform.

    (runner shell/checkout! {:start start :step step :perform shell/perform!})

  start gives a step, [:Do request state] or [:Done result]; step takes
  the state and the reply to the request.  Laws state what the core does
  on each reply with `drive`."
  [f opts]
  (when-not (and (symbol? f) (map? opts) (= #{:start :step :perform} (set (keys opts)))
                 (every? symbol? (vals opts)))
    (fail! "`runner` takes a shell fn and {:start f :step f :perform f}, had "
           (pr-str (list 'runner f opts))))
  `(-register! '~(ns-name *ns*) :runner
               '~[(resolve-callee f) (update opts :perform resolve-callee)]))

(defmacro law
  "State a law about the target's behaviour.

    (law sorted (forall [xs (List Nat)] (ascending? (isort xs))))
    (law sorted {:require :proved} (forall ...))   ; this law must be proved
    (law fast {:require :tested :because \"...\"} (forall ...))

  The options map is optional.  It overrides the spec's :require for this
  one law; letting a law off proof takes a reason, shown in every report."
  ([nm prop] `(law ~nm {} ~prop))
  ([nm opts prop]
   (when-not (simple-sym? nm)
     (fail! "a `law` name must be a simple symbol: `" (pr-str nm) "`"))
   (when-not (map? opts)
     (fail! "`law " nm "` takes (law name prop) or (law name {options} prop), had a "
            (pr-str opts) " where the options go"))
   (law-opts! nm opts)
   `(-register! '~(ns-name *ns*) :law '~(cond-> {:name nm :kind :law :prop prop}
                                          (seq opts) (assoc :opts opts)))))

(defmacro example
  "An example of what fn f returns at given arguments:

    (example price [6000] 12000)

  It is checked as a law, (= (price 6000) 12000), named example:price:N.
  It also asks of the other laws that they pin f down there: a stand-in
  that agrees with f everywhere but at the example, where it answers
  otherwise, must break one of them, or the report says no law says what
  f returns there."
  [f args out]
  (when-not (and (simple-sym? f) (vector? args))
    (fail! "`example` is (example f [arg ...] result), had " (pr-str (list 'example f args out))))
  (let [spec-ns (ns-name *ns*)
        n (inc (count (filter #(and (:example %) (= f (:fn (:example %))))
                              (:laws (get @registry spec-ns)))))]
    `(-register! '~spec-ns :law '~{:name (symbol (str "example:" f ":" n))
                                   :kind :example
                                   :prop (list '= (list* f args) out)
                                   :example {:fn f :args args :out out}})))
