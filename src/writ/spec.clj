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
  and `scan` says which of a namespace's fns writ could check at all."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.set :as set]
            [clojure.walk :as walk]
            [clojure.string :as str]
            [clojure.test]
            [writ.book :as book]
            [writ.bundle :as bundle]
            [writ.check :as ck]
            [writ.data :as dt]
            [writ.hash :as hash]
            [writ.solve :as solve]
            [writ.termination :as termination]
            [writ.kind :as kind]
            [writ.law :as lw]
            [writ.loop :as loop]
            [writ.lower :as l]
            [writ.norm :as norm]
            [writ.types :as ty]
            [writ.prove :as prover]
            [writ.prove.symbolic :as sym]
            [writ.prove.term :as pterm]
            [writ.proposition :as proposition]
            [writ.reuse :as reuse]
            [writ.rng :as rng]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [clojure.test.check.random :as random]
            [clojure.test.check.rose-tree :as rose]))

(defn- fail! [& msg]
  (throw (ex-info (str "Writ: " (apply str msg)) {:writ/error true})))

;; test.check's random numbers, the same ones, made without bignums
(rng/install!)

;; --- the spec surface ----------------------------------------------------

(def registry
  "spec ns name -> {:target sym :data [form] :anns {name sig} :laws [law]}"
  (atom {}))

(defn- simple-sym? [x] (and (symbol? x) (nil? (namespace x))))

(defn- parse-sig
  "`[A B -> R]` into {:params [A B] :ret R}; where names the form."
  [where sig]
  (when-not (vector? sig)
    (fail! where " needs a signature vector like [A B -> R]"))
  (let [[ps [arrow & rs]] (split-with #(not= '-> %) sig)]
    (when-not (and (= '-> arrow) (= 1 (count rs)))
      (fail! where " must end in `-> ReturnType`, had: " (pr-str sig)))
    {:params (vec ps) :ret (first rs)}))

(defn parse-ann
  "`[A B -> R]` into {:params [A B] :ret R}."
  [nm sig]
  (when-not (simple-sym? nm)
    (fail! "`ann` needs a simple fn name, had: `" (pr-str nm) "`"))
  (parse-sig (str "`ann " nm "`") sig))

(def proofs
  "proof ns name -> {:proves spec-ns :lemmas [lemma] :hints {law hint}}"
  (atom {}))

(defn -register-proof! [proof-ns k v]
  (swap! proofs update proof-ns
         (fn [e] (case k
                   :proves {:proves v :lemmas [] :hints {} :decreases-via {}}
                   :lemma (update e :lemmas conj v)
                   :hint (assoc-in e [:hints (first v)] (second v))
                   :decreases-via (let [[f opts] v]
                                    (when (contains? (:decreases-via e) f)
                                      (fail! "duplicate `decreases-via` declaration for `" f "`"))
                                    (assoc-in e [:decreases-via f] opts)))))
  nil)

(defn -register! [spec-ns k v]
  (swap! registry update spec-ns
         (fn [e] (case k
                   :target (merge {:target (first v) :data [] :anns {} :laws [] :calls [] :machines []
                                   :refines [] :graphs []}
                                  (second v))
                   :refine (update e :refines (fnil conj []) v)
                   :graph (update e :graphs (fnil conj []) v)
                   :data (update e :data conj v)
                   :calls (update e :calls (fnil conj []) v)
                   :flow (update e :flows (fnil conj []) v)
                   :machine (update e :machines (fnil conj []) v)
                   :invariant (update e :invariants (fnil conj []) v)
                   :loop-spec (update e :loop-specs (fnil conj []) v)
                   :question (update e :questions (fnil conj []) v)
                   :recommends (let [[f opts] v]
                                 (when (contains? (:recommends e) f)
                                   (fail! "duplicate `recommends` declaration for `" f "`"))
                                 (assoc-in e [:recommends f] opts))
                   :assume-fn (assoc-in e [:assumes (first v)] (second v))
                   :assume-law (update e :assumptions (fnil conj []) v)
                   :ann (assoc-in e [:anns (first v)] (second v))
                   :contract (assoc-in e [:contracts (first v)] (second v))
                   :law (update e :laws conj v))))
  nil)

(def levels
  "What a law's evidence may be, strongest first.  A law is proved when the
  prover proves it, when it is closed and evaluates to true, or when an
  existential has a witness; tested when it only ran on generated inputs."
  [:proved :tested])

(defn- check-level! [where lv]
  (when-not (some #{lv} levels)
    (fail! where ": :require must be :proved or :tested, had: " (pr-str lv))))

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
  {:test false} leaves the test out."
  ([target] `(spec ~target {}))
  ([target opts]
   (when-not (simple-sym? target)
     (fail! "`spec` names a namespace symbol, had: `" (pr-str target) "`"))
   (when-not (map? opts)
     (fail! "`spec " target "` takes an options map after the namespace, had: " (pr-str opts)))
   (when-let [bad (seq (remove #{:require :uses :test :baseline} (keys opts)))]
     (fail! "`spec " target "` has unknown options: " (pr-str bad) "; it takes :require, :uses, :test and :baseline"))
   (when (and (contains? opts :baseline) (not (string? (:baseline opts))))
     (fail! "`spec " target "` :baseline is the path of a record the check compares the spec with, had: "
            (pr-str (:baseline opts))))
   (when (contains? opts :require) (check-level! (str "`spec " target "`") (:require opts)))
   (when (and (contains? opts :uses) (not (and (vector? (:uses opts)) (every? simple-sym? (:uses opts)))))
     (fail! "`spec " target "` :uses takes a vector of spec namespaces, had: " (pr-str (:uses opts))))
   (let [t (get opts :test true)
         spec-ns (ns-name *ns*)]
     (when-not (or (boolean? t) (map? t))
       (fail! "`spec " target "` :test takes true, false or a map of `check` options, had: " (pr-str t)))
     `(do (-register! '~spec-ns :target '~[target (dissoc opts :test)])
          ~(when t
             `(clojure.test/deftest ~'writ-check
                (let [r# (check '~spec-ns ~(if (map? t) t {}))]
                  (clojure.test/is (:ok r#) (:message r#)))))))))

(defmacro data
  "Declare a datatype the target's values use, as writ.defn/data."
  [& args]
  (let [f (cons 'data args)]
    (dt/parse f)
    `(-register! '~(ns-name *ns*) :data '~f)))

(defn- contract-fn!
  "Check an ann's :requires or :ensures: (fn [arg ...] test), taking n
  parameters."
  [where k f n what]
  (when-not (and (seq? f) (= 'fn (first f)) (= 3 (count f)) (vector? (second f))
                 (every? simple-sym? (second f)) (= n (count (second f))))
    (fail! where ": " k " takes " what ", as (fn [" (str/join " " (repeat n "x")) "] test), had "
           (pr-str f))))

(defmacro ann
  "Give a target fn its signature: (ann f [A B -> R]).  An options map may
  say more than the types:

    (ann clamp [Int Int Int -> Int]
      {:requires (fn [lo hi x] (<= lo hi))
       :ensures  (fn [lo hi x r] (<= lo r hi))})

  :decreases is a nonempty vector of expressions giving a recursive fn its
  lexicographic termination measure, for when structural descent and the
  measures writ reads off the fn's guards do not do. Every self-call must
  decrease it. A measure outside the linear integer fragment becomes laws
  `f:decreases:N`, one per call, that always require ordinary proof.

  :ensures is a law, `clamp:ensures`: on arguments of the parameter types
  that meet :requires, the result meets it.  It is tested, proved and
  cited like any law.  While the laws run, a call whose arguments break
  :requires fails at the call, and a result that breaks :ensures where it
  returns."
  ([nm sig] `(ann ~nm ~sig {}))
  ([nm sig opts]
   (let [s (parse-ann nm sig)
         where (str "`ann " nm "`")
         n (count (:params s))]
     (when-not (map? opts)
       (fail! where " takes an options map after the signature, had " (pr-str opts)))
     (when-let [bad (seq (remove #{:requires :ensures :decreases} (keys opts)))]
       (fail! where " has unknown options " (pr-str bad) "; it takes :requires, :ensures and :decreases"))
     (when (and (contains? opts :decreases)
                (not (and (vector? (:decreases opts)) (seq (:decreases opts)))))
       (fail! where " :decreases must be a nonempty vector of integer expressions, had "
              (pr-str (:decreases opts))))
     (when (contains? opts :requires)
       (contract-fn! where :requires (:requires opts) n (str "the fn's " n " argument(s)")))
     (when (contains? opts :ensures)
       (contract-fn! where :ensures (:ensures opts) (inc n)
                     (str "the fn's " n " argument(s) and its result, " (inc n) " in all")))
     `(do (-register! '~(ns-name *ns*) :ann '~[nm s])
          ~(when (seq opts) `(-register! '~(ns-name *ns*) :contract '~[nm opts]))))))

(defn- resolve-callee
  "A callee as the spec writes it: a target fn by its simple name, or a fn
  of another namespace, whose alias in the spec namespace is resolved."
  [g]
  (if-let [n (namespace g)]
    (if-let [a (get (ns-aliases *ns*) (symbol n))]
      (symbol (str (ns-name a)) (name g))
      (l/host-name g))
    g))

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
  simple names are then that namespace's own fns."
  [f gs]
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

(defmacro flow
  "State how data moves through fn `f`:

    (flow handle [req]
      [req normalize respond :result])

  The vector after `f` names its parameters, by position, for the chains
  that follow.  Each chain is a path the data takes: every link reaches
  the next.  A link is a parameter, a fn (what it returns), or, last,
  `:result`, what `f` returns.  `a` reaches fn `b` when some call `f`
  makes to `b` is passed a value that comes from `a`, directly or through
  other calls; it reaches `:result` when what `f` returns comes from it.
  A branch's test counts: a value that decides the answer reaches it."
  [f params & chains]
  (let [where (str "`flow " f "`")]
    (when-not (and (symbol? f) (vector? params) (every? simple-sym? params))
      (fail! where " is (flow f [param ...] [link link ...] ...), had: "
             (pr-str (list* 'flow f params chains))))
    (when (empty? chains)
      (fail! where " needs at least one chain: [link link ...]"))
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
  "State that a target fn steps a state machine by a transition table:

    (machine turnstile
      {:step step :start [:Locked]
       :transitions {[:Locked] {[:Coin] [:Unlocked]} ...}
       :final [[:Locked]] :never [[a b]] :before [[a b]]})

  `step` is run on every state and event (from its `ann` when those are
  data with field-less constructors, or :states and :events) and must give
  the table's state, or keep the state where the table lists nothing.  The
  table must reach every state from :start, and a :final state from every
  state it reaches; `:never [a b]` says no path leads from a to b, and
  `:before [a b]` that every path from :start to b passes through a."
  [nm m]
  (when-not (simple-sym? nm)
    (fail! "a `machine` name must be a simple symbol: `" (pr-str nm) "`"))
  (when-not (and (map? m) (simple-sym? (:step m)) (contains? m :start) (map? (:transitions m)))
    (fail! "`machine " nm "` needs a map with :step (a fn name), :start and :transitions"))
  (when-let [bad (seq (remove #{:step :start :transitions :final :never :before :states :events}
                              (keys m)))]
    (fail! "`machine " nm "` has unknown keys: " (pr-str bad)))
  `(-register! '~(ns-name *ns*) :machine '~[nm m]))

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
  hands each to the spec's fn `settle`, which makes it one that meets pred."
  [nm binder pred & [opts]]
  (when-not (and (simple-sym? nm) (vector? binder) (= 2 (count binder)) (simple-sym? (first binder)))
    (fail! "`refine` is (refine Name [x BaseType] predicate), had: "
           (pr-str (list 'refine nm binder '...))))
  (when (and (some? opts) (not (and (map? opts) (= #{:build} (set (keys opts))) (symbol? (:build opts)))))
    (fail! "`refine " nm "` takes one option, {:build f}: f names the spec's fn that makes a base"
           " value one of the refinement, had: " (pr-str opts)))
  (let [[v base] binder
        pred-name (symbol (str nm "?"))
        ;; an Index's keys and unique fields are part of what a value of it
        ;; is, so a landing in a refinement of one must keep them
        pred (if (and (kind/index-type? base) (keyword? (second base)))
               (let [{k :key u :unique} (kind/index-parts base)
                     own (list 'writ.spec/indexed? k u v)]
                 (if (true? pred) own (list 'and own pred)))
               pred)]
    `(do (defn ~pred-name ~(str "Is `" v "` a " nm "?") [~v] ~pred)
         (-register! '~(ns-name *ns*) :refine '~(cond-> {:name nm :var v :base base :pred pred
                                                         :pred-name pred-name}
                                                  opts (assoc :build (:build opts)))))))

(defmacro invariant
  "State what always holds of a graph state's values, wherever they come
  from:

    (invariant signal :red [l] (pos? (second l)))

  Every edge that may land in :red carries the predicate as its own
  obligation, proved and tested with the edge itself, and the start
  value must satisfy it too.  A graph with every edge proved holds its
  invariants for every run of the code."
  [g state binder pred]
  (let [where (str "`invariant " g " " state "`")]
    (when-not (simple-sym? g)
      (fail! "an `invariant` names a graph by a simple symbol, had: `" (pr-str g) "`"))
    (when-not (keyword? state)
      (fail! "an `invariant` of `" g "` names a state by a keyword, had: " (pr-str state)))
    (when-not (and (vector? binder) (= 1 (count binder)) (simple-sym? (first binder)))
      (fail! "an `invariant` of `" g "` takes one binder for the state's value: [v predicate], had: "
             (pr-str binder)))
    `(-register! '~(ns-name *ns*) :invariant '~[g state binder pred])))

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

(def ^:private graph-keys #{:states :edges :start :never :before :final :tested :witnesses :runs :depth :actors
                             :model})

(declare guard-of)

(declare one-line-helpers)

(defn- when-shape!
  "An edge's :when must be (fn [state arg ...] test), taking the edge fn's
  n arguments."
  [edge w n]
  (when-not (and (seq? w) (= 'fn (first w)) (vector? (second w)) (= 3 (count w)))
    (fail! edge " needs :when (fn [state arg ...] test), or the name of a fn of the spec, of one"
           " expression, that takes the step's arguments in its order; had " (pr-str w)))
  (when-not (= n (count (second w)))
    (fail! edge ": its :when takes the fn's " n " argument(s), in the fn's order, had "
           (pr-str (second w)))))

(defn- by-acting-index
  "The position of the argument of the graph's :actors type among edge
  k's fn's parameters, the state first; fails, naming edge, when :by is
  malformed or no argument can act."
  [edge actors k by]
  (when-not (map? actors)
    (fail! edge ": :by needs the graph's :actors, {:type T :role :key},"
           " to know which argument acts"))
  (when-not (and (set? by) (seq by))
    (fail! edge ": :by is a set of the roles that may take the step, had "
           (pr-str by)))
  (let [args (rest k)
        order (if (some #{'_} args) (vec args) (into ['_] args))
        i (first (keep-indexed #(when (= (:type actors) %2) %1) order))]
    (when-not i
      (fail! edge " takes no " (:type actors) ", so no one is there to act;"
             " give it one, or drop :by"))
    [order i]))

(defn- by-edge-when
  "Edge map tos, from state from keyed k, with its :by made a guard joined
  by `and` with its own :when, kept as :own-when."
  [where actors from k tos]
  (let [edge (str where ": the edge " (pr-str from) " " (pr-str k))
        by (:by tos)
        [order i] (by-acting-index edge actors k by)
        ps (vec (for [j (range (count order))] (symbol (str "by%" j))))
        who (nth ps i)
        test (list 'contains? by (if (:role actors) (list 'get who (:role actors)) who))
        w (:when tos)
        _ (when (contains? tos :when) (when-shape! edge w (count order)))
        ;; the edge's own test, in the joined fn's
        ;; names, its clauses kept as clauses
        own (when w (guard-of w ps))
        body (cond (nil? w) test
                   (and (seq? own) (= 'and (first own))) (concat own [test])
                   :else (list 'and own test))]
    (cond-> (assoc tos :when (list 'fn ps body))
      w (assoc :own-when w))))

(defn- by-edge
  "Edge from state from keyed k, its targets tos, or each of its cases,
  with any :by made a guard."
  [where actors from k tos]
  (cond
    (vector? tos) (mapv #(by-edge where actors from k %) tos)
    (and (map? tos) (contains? tos :by)) (by-edge-when where actors from k tos)
    :else tos))

(defn- by->when
  "A graph's edges with each :by, the roles that may take the step, made
  a guard: the step is taken when the acting argument -- the one of the
  graph's :actors type -- has one of the roles, and joined by `and` with
  the edge's own :when.  Anyone else is refused, as by any guard."
  [where {:keys [actors edges] :as m}]
  (assoc m :edges
         (into {} (for [[from es] edges]
                    [from (into {} (for [[k tos] es]
                                     [k (by-edge where actors from k tos)]))]))))

(def ^:private projections
  "clojure.core fns an edge may use to take a state out of a tuple state:
  the tuple element's position, from its arity."
  {'first (constantly 0), 'second (constantly 1), 'last dec})

(defn- named-edge-when
  "A :when w of edge k that names a spec fn of the edge fn's arguments, as
  :when may-borrow?, made that fn's own (fn [params] body), so the graph
  and the laws share one guard and its clauses are each seen.  Any
  other w is kept."
  [where k w]
  (let [n (inc (count (remove #{'_} (rest k))))
        [ps body] (get (one-line-helpers (ns-name *ns*)) w)]
    (cond
      (and ps (= n (count ps))) (list 'fn ps body)
      ps (fail! where ": the edge " (pr-str k) " names :when " w ", which takes "
                (count ps) " argument(s); the step's fn takes " n)
      ;; not the spec's: the shape check says what a :when is
      :else w)))

(defn- name-case-when
  "Edge map or case c of edge k with a :when that names a spec fn made
  that fn; c as it is otherwise."
  [where k c]
  (if (and (map? c) (symbol? (:when c)))
    (update c :when #(named-edge-when where k %))
    c))

(defn- name-state-whens
  "The edges e out of one state, each :when that names a spec fn made
  that fn, in an edge map and in each of an edge's cases."
  [where e]
  (into {} (for [[k tos] e]
             [k (if (vector? tos)
                  (mapv #(name-case-when where k %) tos)
                  (name-case-when where k tos))])))

(defn- name-edge-whens
  "Graph map m0 with each edge's :when that names a spec fn made that
  fn."
  [where m0]
  (if (and (map? m0) (map? (:edges m0)))
    (update m0 :edges
            (fn [es] (into {} (for [[from e] es]
                                [from (if (map? e) (name-state-whens where e) e)]))))
    m0))

(defn- graph-actors!
  "Fails unless a graph's :actors a, when given, is {:type T :role :key}."
  [where a]
  (when a
    (when-not (and (map? a) (symbol? (:type a)) (every? #{:type :role} (keys a))
                   (or (nil? (:role a)) (keyword? (:role a))))
      (fail! where ": :actors is {:type T :role :key}: the type of the argument that acts, and the key"
             " of it that holds the role (none when the value is the role), had " (pr-str a)))))

(defn- graph-model!
  "Fails unless a graph's :model md, when given, is {:view f :steps {step
  model-step ...}}."
  [where md]
  (when md
    (when-not (and (map? md) (simple-sym? (:view md)) (map? (:steps md))
                   (every? (fn [[k v]] (and (simple-sym? k) (simple-sym? v))) (:steps md))
                   (every? #{:view :steps} (keys md)))
      (fail! where ": :model is {:view f :steps {step model-step ...}}: the spec's fn from a state to"
             " its model, and for each step fn of the graph the spec's fn that does the same to the"
             " model, taking the model and the step's other arguments; had " (pr-str md)))))

(defn- graph-shape!
  "Fails unless graph nm's map m has its name, keys, :actors, :model and
  :runs in shape."
  [where nm m]
  (when-not (simple-sym? nm)
    (fail! "a `graph` name must be a simple symbol: `" (pr-str nm) "`"))
  (when-not (and (map? m) (map? (:states m)) (map? (:edges m)))
    (fail! where " needs a map with :states (state -> type) and :edges"))
  (when-let [bad (seq (remove graph-keys (keys m)))]
    (fail! where " has unknown keys: " (pr-str bad) "; it takes " (pr-str (sort graph-keys))))
  (graph-actors! where (:actors m))
  (graph-model! where (:model m))
  (when (and (contains? m :runs) (not (pos-int? (:runs m))))
    (fail! where ": :runs is how many runs to walk from :start, a positive integer, had "
           (pr-str (:runs m)))))

(defn- graph-known!
  "Fails unless s, which what names, is one of the graph's states."
  [where states what s]
  (when-not (contains? states s)
    (fail! where ": " what " names " (pr-str s) ", which is not a state")))

(defn- graph-witnesses!
  "Fails unless a graph's :witnesses w, when given, maps [from to] of
  states to [value arg ...]."
  [where states w]
  (when w
    (when-not (map? w)
      (fail! where ": :witnesses is {[from to] [value arg ...]}, had " (pr-str w)))
    (doseq [[k v] w]
      (when-not (and (vector? k) (= 2 (count k)) (vector? v))
        (fail! where ": a witness is [from to] [value arg ...], had " (pr-str k) " " (pr-str v)))
      (graph-known! where states ":witnesses" (first k))
      (graph-known! where states ":witnesses" (second k)))))

(defn- graph-tested!
  "Fails unless a graph's :tested t, when given, maps states, or [state
  f], to the reason they cannot be proved yet."
  [where states t]
  (when t
    (when-not (map? t)
      (fail! where ": :tested is {state \"why it cannot be proved yet\"}, or {[state f] \"why\"}, had " (pr-str t)))
    (doseq [[st why] t]
      (graph-known! where states ":tested" (if (vector? st) (first st) st))
      (when-not (and (string? why) (not (str/blank? why)))
        (fail! where ": :tested " (pr-str st) " needs the reason its edges cannot be proved yet")))))

(defn- edge-cases-shape!
  "Fails unless a step of cases tos0, a vector, is maps each with its own
  :when and :to, and no :else."
  [where from k tos0]
  (when (vector? tos0)
    (when-not (and (seq tos0)
                   (every? #(and (map? %) (contains? % :when) (contains? % :to)
                                 (not (contains? % :else)))
                           tos0))
      (fail! where ": the edge " (pr-str from) " " (pr-str k) " gives a vector of cases;"
             " each is a map with its own :when and :to, and no :else -- where no case"
             " holds the step is refused and keeps the state"))))

(defn- edge-key-shape!
  "Fails unless edge key k is [fn ArgType ...], marks the state with `_`
  at most once, and gives a projection the state alone."
  [where m from k]
  (when-not (and (vector? k) (simple-sym? (first k)))
    (fail! where ": an edge from " (pr-str from) " is keyed [fn ArgType ...], had " (pr-str k)))
  (when (< 1 (count (filter #{'_} (rest k))))
    (fail! where ": the edge " (pr-str from) " " (pr-str k) " marks the state with `_` more than once"))
  (when (and (contains? projections (first k)) (next k))
    (fail! where ": the edge " (pr-str from) " " (pr-str k) " -- `" (first k)
           "` takes the state alone, a " (pr-str (get (:states m) from)))))

(defn- change-path-step?
  "Is x a step of a :changes path into the state: a key, an index, or
  (arg i) for the step's i-th argument after the state, of n in all?"
  [n x]
  (or (keyword? x) (number? x) (string? x)
      (and (seq? x) (= 'arg (first x)) (= 2 (count x))
           (integer? (second x)) (<= 1 (second x) (dec n)))))

(defn- edge-changes-ok?
  "Is ch a nonempty vector of keys, or of paths into the state?"
  [ch n]
  (and (vector? ch) (seq ch)
       (every? #(or (keyword? %)
                    (and (vector? %) (keyword? (first %))
                         (every? (fn [x] (change-path-step? n x)) (rest %))))
               ch)))

(defn- edge-map!
  "Fails unless edge map tos, from state from keyed k, has known keys and
  its :changes, :when and :else in shape."
  [where states from k tos]
  (let [edge (str where ": the edge " (pr-str from) " " (pr-str k))
        {w :when el :else ch :changes} tos
        n (inc (count (remove #{'_} (rest k))))]
    (when-let [bad (seq (remove #{:to :when :else :changes :by :own-when} (keys tos)))]
      (fail! edge " has unknown keys " (pr-str bad) "; an edge map takes :to, :when, :else, :changes and :by"))
    (when (contains? tos :changes)
      (when-not (edge-changes-ok? ch n)
        (fail! edge ": :changes is a vector of the keys the step may change, or of paths into the"
               " state such as [:copies (arg i)], where (arg i) is the step's i-th argument after the"
               " state, 1 to " (dec n) "; had " (pr-str ch))))
    (when (or (contains? tos :when) (not (contains? tos :changes)))
      (when-shape! edge w n))
    (when (and el (not (contains? tos :when)))
      (fail! edge ": :else says what a refused step does, so it needs :when"))
    (when-not (or (nil? el) (= :keep el) (contains? states el))
      (fail! edge ": :else is :keep, the state unchanged when the guard fails, or a state, had "
             (pr-str el)))))

(defn- edge-targets!
  "Fails unless edge tos, from state from keyed k, names a nonempty
  collection of known target states."
  [where states from k tos]
  (when-not (let [tos (if (map? tos) (:to tos) tos)] (and (coll? tos) (not (map? tos)) (seq tos)))
    (fail! where ": the edge " (pr-str from) " " (pr-str k) " needs a set of target states"))
  (doseq [t (if (map? tos) (:to tos) tos)]
    (when-not (contains? states t)
      (fail! where ": the edge from " (pr-str from) " names " (pr-str t) ", which is not a state"))))

(defn- graph-edges!
  "Fails unless every edge of graph m is in shape and names its states."
  [where states m]
  (doseq [[from es] (:edges m)]
    (graph-known! where states "an edge" from)
    (when-not (map? es)
      (fail! where ": the edges from " (pr-str from) " must be a map of [fn ArgType ...] to states"))
    (doseq [[k tos0] es
            ;; a step of cases, each a map with its own :when
            :let [_ (edge-cases-shape! where from k tos0)]
            tos (if (vector? tos0) tos0 [tos0])]
      (edge-key-shape! where m from k)
      (when (map? tos)
        (edge-map! where states from k tos))
      (edge-targets! where states from k tos))))

(defn- graph-rules!
  "Fails unless every state graph m's :witnesses, :tested, edges, :start
  and rules name is one of its states, each in shape."
  [where m]
  (let [states (set (keys (:states m)))]
    (graph-witnesses! where states (:witnesses m))
    (graph-tested! where states (:tested m))
    (graph-edges! where states m)
    (when-let [st (:start m)]
      (graph-known! where states ":start" (if (vector? st) (first st) st)))
    (doseq [[a b] (concat (:never m) (:before m))]
      (graph-known! where states "a rule" a)
      (graph-known! where states "a rule" b))
    (doseq [f (:final m)] (graph-known! where states ":final" f))))

(defmacro graph
  "The problem's state graph.  Its states are types, most often
  refinements; its edges are fns, each from a state to the states its
  result may be in:

    (graph signal
      {:start  [:green [:Green 0]]
       :states {:green Green, :yellow Yellow, :red Red}
       :edges  {:green  {[tick] #{:green :yellow}}
                :yellow {[tick] #{:yellow :red}}
                :red    {[tick] #{:red :green}}}
       :before [[:yellow :red]]})

  An edge's key is the fn and the types of any arguments after the
  state: [move Key] is (move state key) for every Key.  Each edge is an
  obligation, checked and proved like a law: the fn takes every value of
  its state to a value of one of the states named.  The fn's `ann` must
  fit: it takes the state's base type, and returns the targets' base
  type.  :start is a state, or [state value] with a value in it.
  :never [a b], :before [a b] and :final are rules of the graph itself,
  as for `machine`; with every edge proved they hold for every run.

  An edge on a record state may give :changes [:k ...], alone or beside
  :when: the step changes only those keys, and keeps every other one.

  :tested {state \"why\"} lets the edges out of state off proof, as a law's
  {:require :tested :because \"why\"} does: their obligations are tested,
  and every report shows the reason.

  :witnesses {[from to] [value arg ...]} gives the step from state from to
  state to an example: a value of from and the edge fn's other arguments
  that land in to.  The check tries it before any generated one, for a
  step no generated value takes -- one whose arguments must agree with
  each other, as a reply must carry the alias its request made.

  :actors {:type User :role :role} names the argument that acts, by its
  type, and the key of it that holds its role; an edge's :by #{:owner}
  then says which roles may take the step.  :by is a guard: anyone else
  is refused, and the state stays as it was."
  [nm m0]
  (let [where (str "`graph " nm "`")
        m0 (name-edge-whens where m0)
        m (if (and (map? m0) (map? (:edges m0)) (every? map? (vals (:edges m0))))
            (by->when where m0)
            m0)]
    (graph-shape! where nm m)
    (graph-rules! where m)
    `(-register! '~(ns-name *ns*) :graph '~[nm m])))

(def ^:private strategies #{:symbolic :induction :rewriting})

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
  `(-register-proof! '~(ns-name *ns*) :lemma '~{:name nm :prop prop}))

(defn- hint-opts! [where m]
  (when-not (map? m)
    (fail! where " takes a map: {:induct x :vary [y] :use [lemma ...] :strategy :symbolic :fuel n}"))
  (when-let [bad (seq (remove #{:induct :vary :use :strategy :fuel} (keys m)))]
    (fail! where " has unknown keys: " (pr-str bad) "; it takes :induct :vary :use :strategy :fuel"))
  (when (and (contains? m :strategy) (not (contains? strategies (:strategy m))))
    (fail! where ": :strategy must be one of " (pr-str (sort strategies)) ", had " (pr-str (:strategy m))))
  (when (and (contains? m :induct) (not (simple-sym? (:induct m))))
    (fail! where ": :induct names a variable of the law"))
  (when (and (contains? m :vary) (not (and (vector? (:vary m)) (every? simple-sym? (:vary m)))))
    (fail! where ": :vary is a vector of variables of the law"))
  (when (and (contains? m :vary) (contains? (set (:vary m)) (:induct m)))
    (fail! where ": the variable of the induction cannot vary in its own hypothesis"))
  (when (and (contains? m :use) (not (and (vector? (:use m)) (every? simple-sym? (:use m)))))
    (fail! where ": :use is a vector of lemma and law names"))
  (when (and (contains? m :fuel) (not (pos-int? (:fuel m))))
    (fail! where ": :fuel is a positive integer"))
  m)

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

(defn- law-opts!
  "Check a law's options: :require sets the evidence it needs, and
  :require :tested needs :because, the reason it cannot be proved yet."
  [nm opts]
  (let [where (str "`law " nm "`")]
    (when-let [bad (seq (remove #{:require :because} (keys opts)))]
      (fail! where " has unknown options: " (pr-str bad) "; it takes :require and :because"))
    (when (contains? opts :require) (check-level! where (:require opts)))
    (when (and (= :tested (:require opts)) (not (and (string? (:because opts))
                                                     (not (str/blank? (:because opts))))))
      (fail! where " is let off proof with {:require :tested}, so it needs :because, a "
             "string saying why it cannot be proved yet"))
    (when (and (contains? opts :because) (not= :tested (:require opts)))
      (fail! where ": :because goes with :require :tested, the reason a law is only tested"))
    opts))

(def ^{:arglists '([a b])} same
  "= with NaN the same as NaN, at any depth, so that every value is the
  same as itself.  A law over a ! type -- Any!, Double!, whose values
  take in NaN -- compares with same where it means the same value; = is
  false of two NaNs, so a law that compares them with = is false there.
  The prover takes same to be what it is: reflexive, and = on values that
  hold no NaN."
  pterm/same)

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
   `(-register! '~(ns-name *ns*) :law '~(cond-> {:name nm :prop prop}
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
                                   :prop (list '= (list* f args) out)
                                   :example {:fn f :args args :out out}})))

;; --- propositions ----------------------------------------------------------

(defn- head? [f s]
  (and (seq? f) (symbol? (first f)) (= s (name (first f)))))

(defn- quant? [p] (or (head? p "forall") (head? p "exists")))

(defn desugar
  "Multi-binder quantifiers, (forall [x A, y B] P), into nested ones, the
  single-binder shape writ.law reads; an implication inside an expression
  into the if it means there."
  [p]
  (cond
    (quant? p)
    (let [[q bs body & more] p]
      (when-not (and (vector? bs) (seq bs) (even? (count bs))
                     (every? simple-sym? (take-nth 2 bs)) (some? body) (empty? more))
        (fail! "`" (name q) "` must be (" (name q) " [x T ...] P), had: " (pr-str p)))
      (reduce (fn [acc [x t]] (list (symbol (name q)) [x t] acc))
              (desugar body)
              (reverse (partition 2 bs))))
    (or (head? p "and") (head? p "=>"))
    (cons (first p) (map desugar (rest p)))
    ;; (let [bs] (=> P Q)) is (=> (let [bs] P) (let [bs] Q)): a law may name
    ;; what its hypothesis and its conclusion both read
    (and (seq? p) (contains? '#{let clojure.core/let} (first p)) (= 3 (count p))
         (vector? (second p)) (head? (desugar (nth p 2)) "=>"))
    (let [[_ bs inner] p
          [_ h c] (desugar inner)]
      (list '=> (list 'let bs h) (list 'let bs c)))
    ;; an implication inside an expression, (every? (fn [k] (=> P Q)) ks),
    ;; is no hypothesis of the law: there it is a value, true where P is not
    :else (walk/prewalk (fn [f] (if (and (head? f "=>") (= 3 (count f)))
                                  (list 'if (nth f 1) (nth f 2) true)
                                  f))
                        p)))

;; --- an integer between bounds ----------------------------------------------------

(def ^:private binding-heads
  '#{let let* fn fn* loop loop* for doseq letfn binding when-let if-let when-some if-some
     as-> cond-> cond->> some-> some->> case condp})

(defn- inline-helpers
  "form with each call of a spec helper -- a defn of one expression that
  binds no names of its own -- replaced by its body at the call's
  arguments, to depth 4.  helpers: name -> [params body]."
  [form helpers]
  (let [plain? (fn [[_ body]] (not-any? #(and (seq? %) (contains? binding-heads (first %)))
                                        (tree-seq coll? seq body)))
        helpers (into {} (filter (comp plain? val)) helpers)]
    (letfn [(inl [f depth]
              (cond
                (and (seq? f) (contains? helpers (first f)) (pos? depth)
                     (= (count (first (get helpers (first f)))) (count (rest f))))
                (let [[params body] (get helpers (first f))]
                  (inl (walk/postwalk-replace (zipmap params (map #(inl % depth) (rest f))) body)
                       (dec depth)))
                (seq? f) (apply list (map #(inl % depth) f))
                (vector? f) (mapv #(inl % depth) f)
                :else f))]
      (inl form 4))))

(defn- mentions-term?
  "Does t appear anywhere in form f?"
  [t f]
  (some #{t} (tree-seq coll? seq f)))

(defn- bound-pair
  "The bounds one comparison (op l r) of < or <= puts on t, nil when t
  appears some other way."
  [t op l r]
  (let [k (if (= '< op) 1 0)]
    (cond
      (not (or (mentions-term? t l) (mentions-term? t r))) [[:fact (list op l r)]]
      (and (= t l) (not (mentions-term? t r))) [[:up r k]]
      (and (= t r) (not (mentions-term? t l))) [[:lo l k]])))

(defn- equal-bounds
  "The bounds (= l r) puts on t: both of them at the other side."
  [t xs]
  (when (= 2 (count xs))
    (let [[l r] xs]
      (cond (and (= t l) (not (mentions-term? t r))) [[:lo r 0] [:up r 0]]
            (and (= t r) (not (mentions-term? t l))) [[:lo l 0] [:up l 0]]))))

(defn- bounds-of
  "An atom of an integer t's range as a vector of [:lo L k] (L + k <= t),
  [:up U k] (t + k <= U) and [:fact f] (a part without t); nil when t
  appears some other way."
  [a t]
  (cond
    (not (mentions-term? t a)) [[:fact a]]
    (not (and (seq? a) (symbol? (first a)))) nil
    :else
    (let [op (symbol (name (first a))), xs (vec (rest a))]
      (case op
        (< <=) (when (>= (count xs) 2)
                 (let [ps (map #(bound-pair t op %1 %2) xs (rest xs))]
                   (when (every? some? ps) (vec (apply concat ps)))))
        (> >=) (bounds-of (apply list (if (= '> op) '< '<=) (rseq xs)) t)
        = (equal-bounds t xs)
        nil))))

(defn- bounds->formula
  "The facts of parts, and each lower bound at most each upper one, as
  one formula; a Nat's t is at least 0."
  [parts tn]
  (let [xs (apply concat parts)
        facts (keep #(when (= :fact (first %)) (second %)) xs)
        los (cond-> (filter #(= :lo (first %)) xs) (= 'Nat tn) (conj [:lo 0 0]))
        ups (filter #(= :up (first %)) xs)
        meets (for [[_ l k1] los, [_ u k2] ups
                    :let [k (+ k1 k2)]]
                (list '<= (if (zero? k) l (list '+ l k)) u))
        cs (distinct (concat facts meets))]
    (case (count cs) 0 true 1 (first cs) (cons 'and cs))))

(defn- and-parts
  "The conjuncts of f, nested ands flattened."
  [f]
  (if (head? f "and") (mapcat and-parts (rest f)) [f]))

(defn- eliminate-exists
  "Each (exists [t Nat] P), or over Int, whose body -- its spec helpers
  inlined -- is a conjunction of bounds on t and facts without t, read as
  the facts and each lower bound at most each upper one: over the
  integers there is such a t exactly then.  The prover reads that, and a
  test evaluates it exactly, where sampling t could miss the one value.
  An exists of any other shape is left as it is."
  [p helpers]
  (cond
    (head? p "exists")
    (let [[q [t ty] body] p
          body (eliminate-exists body helpers)
          tn (when (symbol? ty) (symbol (name ty)))
          parts (when (contains? '#{Nat Int} tn)
                  (map #(bounds-of % t) (and-parts (inline-helpers body helpers))))]
      (if (or (nil? parts) (some nil? parts))
        (list q [t ty] body)
        (bounds->formula parts tn)))
    (head? p "forall") (let [[q b body] p] (list q b (eliminate-exists body helpers)))
    (or (head? p "and") (head? p "=>")) (cons (first p) (map #(eliminate-exists % helpers) (rest p)))
    :else p))

(defn- auto-proof
  "The proof term a law's shape dictates, for writ.law/prove: refl for an
  equality, pair for a conjunction, fn for a universal or implication (a
  conclusion equal to its hypothesis cites it).  nil when the shape has no
  static proof (a predicate, an existential)."
  [p]
  (cond
    (head? p "=") 'refl
    (head? p "and") (let [ts (map auto-proof (rest p))]
                      (when (every? some? ts) (cons 'pair ts)))
    (head? p "=>") (let [h (gensym "h")]
                     (if (= (nth p 1) (nth p 2))
                       (list 'fn [h] h)
                       (when-let [t (auto-proof (nth p 2))] (list 'fn [h] t))))
    (head? p "forall") (let [[_ [x _] body] p]
                         (when-let [t (auto-proof body)] (list 'fn [x] t)))
    :else nil))

(defn- try-prove
  "true when writ.norm discharges `p` statically."
  [p tenv opaque numeric-fns]
  (when-let [t (auto-proof p)]
    (try
      (binding [norm/*opaque* opaque
                norm/*numeric-fns* numeric-fns]
        (lw/prove p t {:laws {} :hyps {} :numeric #{} :tenv tenv}))
      true
      (catch Throwable _ false))))

;; --- types at runtime --------------------------------------------------------

(defn- plain [t]
  (cond (symbol? t) (symbol (name t))
        (seq? t) (apply list (map plain t))
        (map? t) (update-vals t plain)
        :else t))

(defn- opt-type? [t] (and (seq? t) (= 'Opt (first t))))

(defn- subst [t m]
  (cond (symbol? t) (get m t t)
        (seq? t) (apply list (map #(subst % m) t))
        :else t))

(defn- ctor-info
  "[ctor-sym {:fields [types]}] for a data value's constructor, with the
  type's parameters instantiated at `args`."
  [decl args c]
  (when-let [info (get (:ctors decl) c)]
    (let [m (zipmap (:params decl) args)]
      {:fields (mapv #(subst % m) (:fields info))})))

(defn- data-decl [t tenv]
  (let [h (if (seq? t) (first t) t)]
    (when-let [d (get tenv h)]
      (when-not (:tvar d) [d (if (seq? t) (vec (rest t)) [])]))))

(declare conforms?)

(defn- conforms-data?
  "A data value is a vector headed by its constructor keyword, one element
  per field: [:Leaf], [:Node l v r]."
  [d args v tenv]
  (let [info (when (and (vector? v) (keyword? (first v)))
               (ctor-info d args (symbol (name (first v)))))]
    (boolean
      (and info
           (= (count (:fields info)) (dec (count v)))
           (every? true? (map #(conforms? %1 %2 tenv) (:fields info) (rest v)))))))

(defn unique-by?
  "Do no two of xs share (f x)?  True of none or one."
  [f xs]
  (let [ks (map f xs)] (= (count ks) (count (distinct ks)))))

(defn indexed?
  "Is db a map of records, each kept under its field k, no two sharing a
  field named in unique?  What an (Index :k R :unique [...]) says beyond
  its records' own type; a refinement of an Index checks it in its
  predicate, so a step that lands in one must keep it."
  [k unique db]
  (and (map? db)
       (every? (fn [[i x]] (= i (get x k))) db)
       (every? #(unique-by? % (vals db)) unique)))

(defn- refinement [t tenv]
  (when (symbol? t) (get-in tenv [::refines (symbol (name t))])))

(def ^:private conformers
  "Each type's compiled check, by type, for the few type environments
  seen last, each found by identity: a check runs the code thousands of
  times, every value through the same few types."
  (atom []))

(declare conformer)

(defn- named-conformer
  "The check of a type named by symbol t: a built-in, a data type, or
  anything else passing."
  [t tenv]
  (case t
    Nat nat-int?
    Int int?
    Bool boolean?
    String string?
    Char char?
    Keyword keyword?
    Symbol symbol?
    (Float Double Float! Double!) number?
    Unit nil?
    (Any Any!) (constantly true)
    (if-let [[d args] (data-decl t tenv)]
      (fn [v] (conforms-data? d args v tenv))
      (constantly true))))

(defn- index-conformer
  "The check of an index type t: a map of records of its record type,
  each kept under its key, no two sharing a unique field."
  [t c]
  (let [{k :key r :of u :unique} (kind/index-parts t)
        r? (c r)]
    (fn [v] (and (map? v)
                 (every? (fn [[i x]] (and (r? x) (= i (get x k)))) v)
                 (every? #(unique-by? % (vals v)) u)))))

(defn- compound-conformer
  "The check of a type applied to arguments, (h a ...); c compiles a
  type's check."
  [t tenv c]
  (let [[h & as] t
        a? (delay (c (first as)))]
    (case h
      Opt (fn [v] (or (nil? v) (@a? v)))
      List (fn [v] (and (or (nil? v) (sequential? v)) (every? @a? v)))
      Vec (fn [v] (and (vector? v) (every? @a? v)))
      Set (fn [v] (and (set? v) (every? @a? v)))
      Map (let [b? (delay (c (second as)))]
            (fn [v] (and (map? v) (every? (fn [[k x]] (and (@a? k) (@b? x))) v))))
      (Tuple &) (let [cs (delay (mapv c as))]
                  (fn [v] (and (vector? v) (= (count as) (count v))
                               (every? true? (map #(%1 %2) @cs v)))))
      -> ifn?
      (if-let [[d args] (data-decl t tenv)]
        (fn [v] (conforms-data? d args v tenv))
        (constantly true)))))

(defn- conformer*
  "Type t compiled to a predicate on values under tenv: what conforms?
  says of a value, the type read once."
  [t tenv]
  (let [t (plain t)
        c #(conformer % tenv)]
    (cond
      (refinement t tenv)
      (let [{:keys [base pred]} (refinement t tenv)
            base? (c base)]
        (fn [v] (boolean (and (base? v) (pred v)))))

      (symbol? t) (named-conformer t tenv)

      ;; a record: each key of its own type; an (Opt T) key may be absent,
      ;; and keys it does not name may be there too
      (map? t)
      (let [ks (mapv (fn [[k kt]] [k (c kt) (opt-type? kt)]) t)]
        (fn [v] (and (map? v)
                     (every? (fn [[k ok? opt]] (if (contains? v k) (ok? (get v k)) opt)) ks))))

      (and (kind/index-type? t) (not (data-decl t tenv))) (index-conformer t c)
      (seq? t) (compound-conformer t tenv c)
      :else (constantly true))))

(defn- conformer
  "Type t's compiled check under tenv, compiled once."
  [t tenv]
  (let [cs @conformers
        [_ m] (or (some #(when (identical? tenv (first %)) %) cs)
                  (let [e [tenv (atom {})]]
                    (swap! conformers #(conj (if (< (count %) 8) % (subvec % 1)) e))
                    e))]
    (or (get @m t)
        (let [f (conformer* t tenv)]
          (swap! m assoc t f)
          f))))

(defn conforms?
  "Does value `v` fit type `t`?  Unknown types and type variables pass."
  [t v tenv]
  ((conformer t tenv) v))

;; --- generators ---------------------------------------------------------------
;; Values come from test.check generators built from the spec's types, so a
;; failure shrinks through test.check's rose trees and a seed replays it.

(defn- mentions? [t nm]
  (boolean (some #{nm} (tree-seq #(or (seq? %) (map? %)) #(if (map? %) (vals %) (seq %))
                                 (if (or (seq? t) (map? t)) t (list t))))))

(declare type->gen)

(defn- int-rose
  "n with the shrinks test.check gives an integer: 0 first, then halfway
  back to n, and so on, each shrinking again."
  [n]
  (rose/make-rose n (map (fn [d] (int-rose (- n d)))
                         (take-while #(not= 0 %) (iterate #(quot % 2) n)))))

(defn- seed-gen
  "One of a code's literals.  gen/elements shrinks only to the literals
  listed before it, so a failing 251 stays near 251; an integer literal
  here shrinks as any integer does, toward the smallest that still fails."
  [seeds]
  (gen/gen-fmap (fn [r] (rose/bind r #(if (integer? %) (int-rose %) (rose/pure %))))
                (gen/elements seeds)))

(defn- data-gen
  "A data value is a vector headed by its constructor keyword: [:Leaf],
  [:Node l v r].  Recursive fields get half the size, and at size 0 only
  the constructors that do not recurse are picked, so values stay finite."
  [d args nm tenv]
  (let [ctors (sort-by str (keys (:ctors d)))
        fields (fn [c] (:fields (ctor-info d args c)))
        base (remove (fn [c] (some #(mentions? % nm) (fields c))) ctors)
        ctor-gen (fn [c size]
                   (let [k (keyword (name c))
                         fs (fields c)]
                     (if (empty? fs)
                       (gen/return [k])
                       (gen/fmap #(into [k] %)
                                 (apply gen/tuple
                                        (map #(gen/resize (quot size 2) (type->gen % tenv)) fs))))))]
    (gen/sized (fn [size]
                 (let [pick (if (and (<= size 1) (seq base)) base ctors)]
                   (gen/one-of (mapv #(ctor-gen % size) pick)))))))

(def ^:private any-string
  "Mostly words, but now and then printable ASCII with tabs and newlines,
  so code that trims, splits or escapes meets what it is there for, and
  now and then one of a few short strings, so two strings generated apart
  are sometimes the same, as two small integers often are: an email
  already taken, a name looked up."
  (gen/frequency [[3 gen/string-alphanumeric]
                  [1 (gen/elements ["" "a" "b" "ab"])]
                  [1 (gen/fmap #(apply str %)
                               (gen/vector (gen/frequency [[8 gen/char-ascii]
                                                           [1 (gen/elements [\tab \newline])]])))]]))

(deftype GenFn [seed results calls]
  clojure.lang.IFn
  (invoke [this] (.applyTo this nil))
  (invoke [this a] (.applyTo this (list a)))
  (invoke [this a b] (.applyTo this (list a b)))
  (invoke [this a b c] (.applyTo this (list a b c)))
  (invoke [this a b c d] (.applyTo this (list a b c d)))
  (invoke [this a b c d e] (.applyTo this (list a b c d e)))
  (invoke [this a b c d e f] (.applyTo this (list a b c d e f)))
  (invoke [this a b c d e f g] (.applyTo this (list a b c d e f g)))
  (invoke [this a b c d e f g h] (.applyTo this (list a b c d e f g h)))
  (applyTo [_ args]
    (let [k (if (= 1 (count args)) (first args) (vec args))
          ;; a fn's hash is its identity, which a replay does not share,
          ;; so a fn among the arguments counts as any fn: the answer is
          ;; still the same for the same arguments
          stable (walk/postwalk #(if (and (ifn? %) (not (coll? %)) (not (keyword? %)) (not (symbol? %))) ::fn %) k)
          r (gen/generate results 20 (hash [seed stable]))]
      (swap! calls assoc k r)
      r)))

(defmethod print-method GenFn [g ^java.io.Writer w]
  (.write w (str "(fn {" (str/join ", " (for [[k v] (sort-by (comp pr-str key) @(.-calls g))]
                                          (str (pr-str k) " " (pr-str v))))
                 "})")))

(defn- fn-gen
  "Pure fns returning values of result generator g: each answers the same
  arguments the same way, as a table drawn once per argument from its own
  seed.  One prints as the calls it answered."
  [g]
  (gen/fmap (fn [seed] (GenFn. seed g (atom {}))) (gen/choose 0 1000000)))

(def ^:private finite-double
  (gen/double* {:NaN? false :infinite? false}))

(defn- domain-size
  "How many values type t has, when it is a handful: a Bool, a refinement
  of an integer over a finite range, an enumeration.  nil for a type with
  many.  A refinement of a finite type has at most its base's values."
  [t tenv]
  (let [t (plain t)]
    (cond
      (= 'Bool t) 2
      (= 'Unit t) 1
      (refinement t tenv) (let [r (refinement t tenv)]
                            (or (some-> (:window r) count)
                                (when-not (:window r) (domain-size (:base r) tenv))))
      (and (symbol? t) (data-decl t tenv))
      (let [[d args] (data-decl t tenv)
            cs (keys (:ctors d))]
        (when (and (seq cs) (every? #(empty? (:fields (ctor-info d args %))) cs))
          (count cs)))
      :else nil)))

(defn- record-field-type
  "The type of field k of a record type r, or of the record a refinement
  refines."
  [r k tenv]
  (let [r (plain r)]
    (cond (map? r) (get r k)
          (refinement r tenv) (record-field-type (:base (refinement r tenv)) k tenv)
          :else nil)))

(defn- collection-type?
  "Is t a collection whose length its generator chooses from the size?"
  [t tenv]
  (let [t (plain t)]
    (or (and (seq? t) (contains? '#{List Vec Set Map} (first t)))
        (and (kind/index-type? t) (not (data-decl t tenv))))))

(defn- element-gen
  "The generator of a collection's elements of type t.  An element that is
  itself a collection is at most the square root of the size long, so a
  map of vectors stays near the size rather than its square; the values
  inside keep the whole size, so a number in a nested vector is as large
  as one anywhere.  A collection of a type with few values keeps the
  whole size."
  [t tenv]
  (let [tenv (dissoc tenv ::nested)
        t* (plain t)
        ;; a vector of a few values, such as a queue of members, keeps the
        ;; whole size: its elements cost little, and its repeats are the point
        few? (and (seq? t*) (contains? '#{List Vec Set} (first t*)) (domain-size (second t*) tenv))]
    (type->gen t (cond-> tenv (and (collection-type? t tenv) (not few?)) (assoc ::nested true)))))

(defn- max-length
  "The longest a collection may be at size s: s, its root when the
  collection is inside another, and no more than cap."
  [tenv s cap]
  (cond-> (if (::nested tenv) (long (Math/sqrt s)) s)
    cap (min cap)))

(defn- capped-vector
  "A vector of g, no longer than max-length allows."
  [g tenv cap]
  (if (or cap (::nested tenv))
    (gen/sized (fn [s] (gen/vector g 0 (max-length tenv s cap))))
    (gen/vector g)))

(defn- keys-first
  "A generator of [[key value] ...] with distinct keys: the keys drawn as
  a vector the size long, as many as a collection's entries, and a value
  made for each distinct one.  As many keys come out as when whole
  entries are drawn and those that share a key dropped, but no value is
  made to be dropped: a map over three titles draws its values three
  times, not fifty."
  [kg vg tenv]
  (gen/sized
    (fn [s]
      (gen/bind (gen/vector kg 0 (max-length tenv s nil))
                (fn [ks]
                  (let [ks (vec (distinct ks))]
                    (if (empty? ks)
                      (gen/return [])
                      (gen/fmap #(mapv vector ks %) (apply gen/tuple (repeat (count ks) vg))))))))))

(defn- with-twins
  "Values of g, a map of records, and now and then with one record a copy
  of another but for its key, and a field that holds its key: two lots of
  one sku that expire together, two jobs alike but for their ids.  Drawn
  apart, records almost never agree in every field an order compares, and
  where they do the tie-break decides.  The choice is drawn beside the
  value, so it shrinks as g's own do, and the choice toward no twin."
  [g]
  (gen/frequency
    [[3 g]
     [1 (gen/fmap (fn [[m i j]]
                    (let [ks (vec (keys m))]
                      (if (< (count ks) 2)
                        m
                        (let [from (nth ks (mod i (count ks)))
                              to (nth ks (mod j (count ks)))
                              a (get m from)
                              b (get m to)]
                          (if (and (map? a) (map? b) (not= from to))
                            (assoc m to (reduce-kv (fn [x f v] (if (= v to) (assoc x f v) x)) a b))
                            m)))))
                  (gen/tuple g gen/nat gen/nat))]]))

(defn- index-records
  "Records for an index keyed by k.  When its key type has few values,
  the keys are drawn first and a record made for each, its key set: a
  record that would land on a key already taken is never made."
  [r k tenv]
  (if-let [kt (when (domain-size (record-field-type r k tenv) tenv) (record-field-type r k tenv))]
    (gen/fmap (fn [kvs] (into [] (comp (map (fn [[kk rec]] (if (map? rec) (assoc rec k kk) rec)))
                                       (filter #(conforms? r % tenv)))
                              kvs))
              (keys-first (type->gen kt tenv) (element-gen r tenv) tenv))
    (capped-vector (element-gen r tenv) tenv nil)))

(defn- refinement-gen
  "The generator of refinement r's values."
  [r tenv]
  ;; the keywords only: a number inside a refined value is set to
  ;; the code's own at its boundaries, and a filter fed the code's
  ;; small numbers would pass on all-zero values rather than starve
  (if-let [seeds (and (:gen-for r) (not-empty (into {} (filter (comp seq val)) (select-keys (::seeds tenv) ['Keyword ::fields]))))]
    ((:gen-for r) seeds)
    (:gen r)))

(defn- seeded-gen
  "A law's own values of named type t: now and then, one of the scalars
  the target's code mentions, since the code branches on exactly those."
  [t tenv]
  (let [seeds (vec (get-in tenv [::seeds t]))
        plain (type->gen t (update tenv ::seeds dissoc t))
        tags (vec (filter keyword? seeds))]
    (gen/frequency
      (cond-> [[3 plain] [1 (seed-gen seeds)]]
        ;; code that dispatches on a tag, (case (first ret) :reply ...),
        ;; wants tagged vectors: one of its keywords, then a few values
        (and (= 'Any t) (seq tags))
        (conj [2 (gen/fmap (fn [[k xs]] (into [k] xs))
                           (gen/tuple (gen/elements tags)
                                      (gen/vector (gen/one-of [plain (seed-gen seeds)]) 0 3)))])))))

(defn- named-type-gen
  "The generator of a type named by symbol t: a built-in, or a data type."
  [t tenv]
  (case t
    Nat gen/nat
    Int gen/small-integer
    Bool gen/boolean
    Char gen/char-alpha
    String any-string
    Keyword gen/keyword
    Symbol gen/symbol
    (Float Double) finite-double
    ;; a ! type's values take in NaN, alone and inside a vector
    (Float! Double!) (gen/frequency [[4 finite-double] [1 (gen/return ##NaN)]])
    Unit (gen/return nil)
    Any (gen/one-of [gen/small-integer gen/string-alphanumeric gen/keyword
                     (gen/vector gen/small-integer)])
    Any! (gen/one-of [gen/small-integer gen/string-alphanumeric gen/keyword
                      (gen/return ##NaN) finite-double
                      (gen/vector (gen/one-of [gen/small-integer (gen/return ##NaN)]))])
    (if-let [[d args] (data-decl t tenv)]
      (data-gen d args t tenv)
      (fail! "cannot generate values of type `" t "`: declare it with `data`"))))

(defn- record-gen
  "A record: a map with its keys, an (Opt T) key now absent, now nil,
  now set."
  [t tenv]
  (let [ks (vec (sort-by str (keys t)))
        key-gen (fn [k]
                  (let [kt (get t k)]
                    (if (opt-type? kt)
                      (gen/frequency [[1 (gen/return ::absent)]
                                      [1 (gen/return nil)]
                                      [3 (type->gen (second kt) tenv)]])
                      (let [g (type->gen kt tenv)
                            fs (get-in tenv [::seeds ::fields k])]
                        (if (and (seq fs) (= 'Keyword (plain kt)))
                          (gen/frequency [[1 g] [3 (gen/elements (vec (sort fs)))]])
                          g)))))]
    (gen/fmap (fn [vs] (into {} (remove #(= ::absent (second %))) (map vector ks vs)))
              (apply gen/tuple (map key-gen ks)))))

(defn- index-gen
  "An index: records, each kept under its key, and one that would share
  a key or a unique field with one before it left out."
  [t tenv]
  (let [{k :key r :of u :unique} (kind/index-parts t)
        g (gen/fmap (fn [rs]
                      (reduce (fn [m x]
                                (if (or (contains? m (get x k))
                                        (some (fn [f] (some #(= (get x f) (get % f)) (vals m))) u))
                                  m
                                  (assoc m (get x k) x)))
                              {} rs))
                    (index-records r k tenv))]
    ;; a unique field a twin would share is left out
    (if (seq u) g (with-twins g))))

(defn- list-gen
  "A (List T) is any seq Clojure hands around: a list, a vector, a lazy
  seq or nil.  Shrinking prefers the list."
  [et tenv]
  (let [g (element-gen et tenv)
        v (capped-vector g tenv nil)
        l (if (::nested tenv) (gen/fmap #(apply list %) v) (gen/list g))]
    (gen/frequency [[3 l]
                    [3 v]
                    [2 (gen/fmap #(map identity %) l)]
                    [1 (gen/return nil)]])))

(defn- map-gen
  "A (Map K V): keys first, when they have few values, so a map over
  three keys never draws fifty values to keep three."
  [kt vt tenv]
  (let [kg (element-gen kt tenv)
        vg (element-gen vt tenv)]
    (cond (domain-size kt tenv) (gen/fmap #(into {} %) (keys-first kg vg tenv))
          (::nested tenv) (gen/sized (fn [s] (gen/map kg vg {:max-elements (max-length tenv s nil)})))
          :else (gen/map kg vg))))

(defn- compound-gen
  "The generator of a type applied to arguments, (h a ...)."
  [t tenv]
  (let [[h & as] t
        el #(type->gen (nth as %) tenv)]
    (case h
      Opt (gen/frequency [[1 (gen/return nil)] [3 (el 0)]])
      List (list-gen (nth as 0) tenv)
      Vec (capped-vector (element-gen (nth as 0) tenv) tenv nil)
      Set (let [g (element-gen (nth as 0) tenv)]
            (if (::nested tenv)
              (gen/sized (fn [s] (gen/set g {:max-elements (max-length tenv s nil)})))
              (gen/set g)))
      Map (map-gen (nth as 0) (nth as 1) tenv)
      (Tuple &) (apply gen/tuple (map #(type->gen % tenv) as))
      -> (fn-gen (type->gen (last t) tenv))
      (if-let [[d args] (data-decl t tenv)]
        (data-gen d args h tenv)
        (fail! "cannot generate values of type `" (pr-str t) "`")))))

(defn type->gen
  "The test.check generator for values of type `t`."
  [t tenv]
  (let [t (plain t)]
    (cond
      (refinement t tenv) (refinement-gen (refinement t tenv) tenv)

      (and (symbol? t) (seq (get-in tenv [::bias t])))
      (gen/frequency [[1 (type->gen t (update tenv ::bias dissoc t))]
                      [3 (gen/elements (vec (get-in tenv [::bias t])))]])

      (and (symbol? t) (seq (get-in tenv [::seeds t]))) (seeded-gen t tenv)
      (symbol? t) (named-type-gen t tenv)
      (map? t) (record-gen t tenv)
      (and (kind/index-type? t) (not (data-decl t tenv))) (index-gen t tenv)
      (seq? t) (compound-gen t tenv)
      :else (fail! "cannot generate values of type `" (pr-str t) "`"))))

(declare type-env)

(defn sample
  "`n` generated values of type `t`, for a look at what laws are run on.
  `tenv` is a type env, or a spec namespace whose types `t` may name:
  (sample 'Order 'my.spec 5).  A type qualified by its spec needs no env:
  (sample 'my.spec/Order) or (sample 'my.spec/Order 5)."
  ([t] (sample t {} 10))
  ([t tenv-or-n] (if (number? tenv-or-n) (sample t {} tenv-or-n) (sample t tenv-or-n 10)))
  ([t tenv n]
   (let [[t tenv] (cond (symbol? tenv) [t (type-env tenv)]
                        (and (qualified-symbol? t) (empty? tenv))
                        [(symbol (name t)) (type-env (symbol (namespace t)))]
                        :else [t tenv])]
     (gen/sample (type->gen t tenv) n))))

(def ^:dynamic *parallel*
  "Whether par-map may spread its work over threads: false under a check
  with {:parallel false}, and inside a par-map's own work, so a nested one
  runs on the thread it is given."
  true)

(defn- par-map
  "(mapv f xs), the calls spread over one thread a processor.  The results
  keep the order of xs; the first exception a call threw, in that order,
  is thrown again."
  [f xs]
  (let [xs (vec xs)
        n (min (count xs) (.availableProcessors (Runtime/getRuntime)))]
    (if (or (not *parallel*) (< n 2))
      (mapv f xs)
      (let [next-i (atom -1)
            out (object-array (count xs))
            work (fn []
                   (binding [*parallel* false]
                     (loop []
                       (let [i (swap! next-i inc)]
                         (when (< i (count xs))
                           (aset out i (try {:ok (f (nth xs i))} (catch Throwable e {:thrown e})))
                           (recur))))))]
        (run! deref (doall (repeatedly n #(future (work)))))
        (mapv #(if (contains? % :thrown) (throw (:thrown %)) (:ok %)) out)))))

(defn- draw
  "The value of type t drawn at size and seed.  The draw is deterministic,
  so a check makes it once: (:draws ctx), an atom, keeps it for every
  stand-in and law that asks for the same one."
  [ctx t size seed]
  (let [make #(gen/generate (type->gen t (:tenv ctx)) size seed)]
    (if-let [cache (:draws ctx)]
      ;; a delay, so threads that want the same draw at once make it once
      (let [k [t size seed]]
        @(or (get @cache k)
             (get (swap! cache #(if (contains? % k) % (assoc % k (delay (make))))) k)))
      (make))))

;; --- evaluating laws ---------------------------------------------------------

(defn- qualify
  "Resolve a law's free names the way the spec reads them: a target public
  first, then a name the spec ns interns; bound names and anything else
  (core, aliases) are left for eval in the spec ns.  own, name ->
  qualified name, comes before both: a lemma reads the defns of its proof
  namespace first."
  ([form bound target-publics spec-interns target spec-ns]
   (qualify form bound target-publics spec-interns target spec-ns {}))
  ([form bound target-publics spec-interns target spec-ns own]
   (l/transform-free
    form bound
    (fn [f]
      (cond
        (nil? (namespace f))
        (cond (contains? own f) (get own f)
              (contains? target-publics f) (symbol (name target) (name f))
              (contains? spec-interns f) (symbol (name spec-ns) (name f))
              :else f)
        ;; an alias of the spec's, set/intersection, by its namespace's
        ;; own name, which the prover knows
        :else
        (if-let [a (try (get (ns-aliases (the-ns spec-ns)) (symbol (namespace f))) (catch Throwable _ nil))]
          (symbol (str (ns-name a)) (name f))
          f))))))

(defn- proof-own
  "name -> qualified name for the defns a proof namespace interns."
  [proof-ns]
  (if proof-ns
    (into {} (for [[k v] (ns-interns (the-ns proof-ns)) :when (fn? @v)]
               [k (symbol (name proof-ns) (name k))]))
    {}))

(defn- calls-target?
  "Does a qualified law mention any fn of the target namespace?"
  [qp target]
  (boolean (some #(and (symbol? %) (= (name target) (namespace %)))
                 (tree-seq coll? seq qp))))

(def ^:dynamic *in-code*
  "Is the target's code, or a law, running?  An assumed fn's signature
  types those calls; writ's own calls to the fn, and the fn's calls to
  itself, are not the spec's to type."
  false)

(defn- evaluator
  "Compile and cache term fns: (ev vars term env) runs `term` with the
  variables bound from env."
  [spec-ns]
  ;; keyed by the printed term: '(a b) and '[a b] are =, but not the same term
  (let [cache (atom {})]
    (fn [vars term env]
      (let [k (pr-str [vars term])
            f (or (get @cache k)
                  (let [f (binding [*ns* (the-ns spec-ns)]
                            (eval (list 'fn (vec vars) term)))]
                    (swap! cache assoc k f)
                    f))]
        ;; compiling the term is writ's; running it is the law's
        (binding [*in-code* true] (apply f (map #(get env %) vars)))))))

(defn- run-term
  "{:ok v} or {:thrown msg}."
  [ctx term env]
  (try {:ok ((:ev ctx) (:vars ctx) term env)}
       (catch Throwable e {:thrown (or (ex-message e) (str e))})))

(defn- literal? [x]
  (or (number? x) (string? x) (keyword? x) (char? x) (boolean? x) (nil? x)
      (and (coll? x) (empty? x))))

(declare holds)

(defn- sample-quant
  "A nested quantifier: sampled over a handful of generated values."
  [ctx [q [x t] body] env]
  (let [ctx* (update ctx :vars conj x)
        g (type->gen t (:tenv ctx))
        ;; drawn from the values around it, so a check with a seed
        ;; replays the same samples
        base (hash env)
        vals (map #(gen/generate g % (+ base %)) (range 20))
        rs (map #(holds ctx* body (assoc env x %)) vals)]
    (if (= "forall" (name q))
      (or (first (filter #(= :fail (:result %)) rs)) {:result :pass})
      (or (first (filter #(= :pass (:result %)) rs))
          {:result :fail :detail [[(list q [x t] '...) "no witness among 20 samples"]]}))))

(defn- binding-form?
  "A form whose arguments are not all expressions: a special form or a
  macro, such as `let`, whose binding vector cannot be evaluated alone.
  The connectives are kept, since each of their arguments is one."
  [p]
  (let [h (first p)]
    (and (symbol? h)
         (not (contains? '#{or and when if not} (symbol (name h))))
         (or (special-symbol? h)
             (boolean (some-> (ns-resolve (the-ns 'clojure.core) h) meta :macro))))))

(defn- holds-equal
  "An equality (= a b) under env: both sides run, and the same value."
  [ctx p env]
  (let [[_ a b] p
        ra (run-term ctx a env)
        rb (run-term ctx b env)
        show (fn [r] (if (contains? r :ok) (pr-str (:ok r)) (str "threw: " (:thrown r))))]
    (if (and (contains? ra :ok) (contains? rb :ok) (= (:ok ra) (:ok rb)))
      {:result :pass}
      {:result :fail
       :detail (cond-> [[a (show ra)] [b (show rb)]]
                 ;; they print alike: a NaN inside, which = says is not itself
                 (and (contains? ra :ok) (contains? rb :ok) (pterm/same (:ok ra) (:ok rb)))
                 (conj [(list '= a b) "false only because = says NaN is not NaN; compare with same, where a NaN is the same as a NaN"]))})))

(defn- term-arg-values
  "Each argument of a failing term p shown with its value under env, but
  the literals, the names and the fn literals, whose values print as
  objects."
  [ctx p env]
  (when (and (seq? p) (not (binding-form? p)))
    (keep (fn [a]
            (when-not (or (literal? a) (symbol? a)
                          (and (seq? a) (contains? '#{fn fn*} (first a))))
              (let [ra (run-term ctx a env)]
                [a (if (contains? ra :ok) (pr-str (:ok ra))
                       (str "threw: " (:thrown ra)))])))
          (rest p))))

(defn- holds-term
  "A term p taken as a proposition under env: true when it runs to a
  truthy value."
  [ctx p env]
  (let [r (run-term ctx p env)]
    (cond
      (:thrown r) {:result :fail :detail [[p (str "threw: " (:thrown r))]]}
      (:ok r) {:result :pass}
      :else
      {:result :fail
       :detail (into [[p (pr-str (:ok r))]]
                     (term-arg-values ctx p env))})))

(defn holds
  "Evaluate proposition `p` under env: {:result :pass|:fail|:discard
  :detail [[term value-or-note]]}."
  [ctx p env]
  (cond
    (head? p "=") (holds-equal ctx p env)

    (head? p "and")
    (or (first (remove #(= :pass (:result %)) (map #(holds ctx % env) (rest p))))
        {:result :pass})

    (head? p "=>")
    (let [h (holds ctx (nth p 1) env)]
      (if (= :pass (:result h))
        (holds ctx (nth p 2) env)
        {:result :discard}))

    (quant? p) (sample-quant ctx p env)

    :else (holds-term ctx p env)))

(defn- leading-foralls [p]
  (loop [p p, bs []]
    (if (head? p "forall")
      (let [[_ [x t] body] p] (recur body (conj bs [x t])))
      [bs p])))

(defn- leading-exists [p]
  (loop [p p, bs []]
    (if (head? p "exists")
      (let [[_ [x t] body] p] (recur body (conj bs [x t])))
      [bs p])))


(def ^:private witness-trials 1000)

(defn- comparison-form?
  "Is f an order comparison, (< a b) and its kin?"
  [f]
  (and (seq? f) (contains? '#{< <= > >=} (first f))))

(defn- let-head?
  "Is f a let with its binding vector?"
  [f]
  (and (seq? f) (contains? '#{let clojure.core/let} (first f)) (vector? (second f))))

(defn- let-bound-names
  "The names a let's binding left-hand sides bind."
  [lhs]
  (set (filter #(and (symbol? %) (not= '& %)) (tree-seq coll? seq lhs))))

(defn- under-lets
  "f inside each binding vector of lets that binds a name it reads: a
  comparison that reads a name a let around it binds is taken with that
  let, so a test runs it where the name has its value."
  [lets f]
  (reduce (fn [f bv]
            (if (some (let-bound-names (take-nth 2 bv)) (tree-seq coll? seq f))
              (list 'let bv f)
              f))
          f (reverse lets)))

(defn- atom-walk
  "Each comparison inside f, under the lets around it, but not inside a
  fn literal, whose locals a test cannot bind."
  [f lets]
  (cond
    (and (seq? f) (contains? '#{fn fn* letfn} (first f))) []
    (let-head? f) (let [bv (second f)]
                    (concat (mapcat #(atom-walk % lets) (take-nth 2 (rest bv)))
                            (mapcat #(atom-walk % (conj lets bv)) (drop 2 f))))
    (seq? f) (concat (when (comparison-form? f) [(under-lets lets f)]) (mapcat #(atom-walk % lets) (rest f)))
    (coll? f) (mapcat #(atom-walk % lets) f)
    :else []))

(defn- asserted-atoms
  "The atoms of a law's conclusion f, without the comparisons it asserts,
  alone or as a part of an `and`."
  [f lets]
  (cond (head? f "and") (mapcat #(asserted-atoms % lets) (rest f))
        (let-head? f) (let [bv (second f)]
                        (concat (mapcat #(atom-walk % lets) (take-nth 2 (rest bv)))
                                (mapcat #(asserted-atoms % (conj lets bv)) (drop 2 f))))
        (comparison-form? f) (mapcat #(atom-walk % lets) (rest f))
        ;; each way an `or` can hold is a case of the law: one
        ;; never true is a case no test reached, such as a tie
        (head? f "or") (concat (map #(under-lets lets %) (rest f)) (mapcat #(atom-walk % lets) (rest f)))
        :else (atom-walk f lets)))

(defn- connective-parts
  "The parts of f under its and, or and not, flattened."
  [f]
  (if (and (seq? f) (contains? '#{and or not} (first f))) (mapcat connective-parts (rest f)) [f]))

(defn- law-atom-parts
  "The clauses of a law whose outcome a test should see both ways: each
  comparison in it, and each part of its hypotheses, that mentions one of
  its variables.  Not inside a fn literal, whose locals a test cannot
  bind, and not a comparison the conclusion asserts, alone or as a part
  of an `and`: that one is false only where the law fails, so seeing it
  one way is the law holding.  At most 8."
  [body vars]
  (let [vars (set vars)
        mentions? (fn [f] (some vars (tree-seq coll? seq f)))
        [hyps concl] (loop [p body, hs []]
                       (if (head? p "=>") (recur (nth p 2) (conj hs (nth p 1))) [hs p]))
        keep* #(filter (fn [f] (and (seq? f) (mentions? f))) %)
        hs (keep* (concat (mapcat connective-parts hyps) (mapcat #(atom-walk % []) hyps)))
        all (vec (take 8 (distinct (concat hs (keep* (asserted-atoms concl []))))))]
    {:atoms all :hyp-atoms (set hs)}))

(defn- law-atoms [body vars] (:atoms (law-atom-parts body vars)))

(defn- count-atoms!
  "Note how each atom came out at env, in counts: {atom {true n false n}}."
  [ctx atoms counts env]
  (doseq [a atoms]
    (let [r (run-term ctx a env)]
      (when (contains? r :ok)
        (swap! counts update-in [a (boolean (:ok r))] (fnil inc 0))))))

(defn- scalars-inside
  "The scalars inside v, map keys too, each with the key it sits under
  (nil for a map key or an element): [[key x] ...]."
  [v]
  (letfn [(walk [k v]
            (cond
              (map? v) (mapcat (fn [[mk x]] (concat (walk nil mk) (walk mk x))) v)
              (coll? v) (mapcat #(walk nil %) v)
              (or (integer? v) (keyword? v)) [[k v]]
              :else []))]
    (vec (walk nil v))))

(defn- records-inside
  "The maps inside v, at any depth, that hold a scalar under a keyword:
  the records a law's scalars may be about."
  [v]
  (letfn [(walk [v]
            (cond
              (map? v) (concat (when (some (fn [[k x]] (and (keyword? k) (or (integer? x) (keyword? x)))) v) [v])
                               (mapcat walk (vals v)))
              (coll? v) (mapcat walk v)
              :else []))]
    (vec (walk v))))

(defn- focus-points
  "Each scalar inside v, with the map keys on the way to it and the
  record it sits in: {:vals [key ... value] :rec map}.  A law's scalars
  asked about one such point -- a line and a member of it, a lot's sku
  and a time near its expiry -- meet the case the law is about."
  [v]
  (letfn [(walk [v keys rec]
            (cond
              (map? v) (let [rec (if (some (fn [[k x]] (and (keyword? k) (or (integer? x) (keyword? x)))) v) v rec)]
                         (mapcat (fn [[k x]] (walk x (if (or (integer? k) (keyword? k)) (conj keys k) keys) rec)) v))
              (coll? v) (mapcat #(walk % keys rec) v)
              (or (integer? v) (keyword? v)) [{:vals (conj keys v) :rec rec}]
              :else []))]
    (vec (walk v [] nil))))

(defn- scalar-kind
  "The kind of scalar a law's variable of type t is, for related-gen:
  :nat, :int or :kw, or nil for any other type."
  [t tenv]
  (let [t (plain t)]
    (when (and (symbol? t) (not (refinement t tenv)))
      ({'Nat :nat 'Int :int 'Keyword :kw} t))))

(defn- fits-kind?
  "Is x a value of scalar kind?"
  [kind x]
  (case kind
    :nat (and (integer? x) (<= 0 x))
    :int (integer? x)
    :kw (keyword? x)))

(defn- twinned-records
  "The records of recs alike but for one field to another of them."
  [recs]
  (filterv (fn [r] (some (fn [o] (and (not (identical? r o)) (= (set (keys r)) (set (keys o)))
                                      (>= 1 (count (filter #(not= (get r %) (get o %)) (keys r))))))
                         recs))
           recs))

(defn- trial-focus
  "What one related trial is about, from the law's values vs and their
  kinds: the scalars inside its structured values, the point it asks
  after, the record, and by-place, each scalar's position to the
  point's key or value when the trial places them in order."
  [vs kinds ri]
  (let [structured (mapcat (fn [v kind] (when-not kind [v])) vs kinds)
        inside (vec (mapcat scalars-inside structured))
        points (vec (mapcat focus-points structured))
        point (when (seq points) (nth points (mod (quot ri 2) (count points))))
        recs (vec (mapcat records-inside structured))
        ;; a record alike but for one field to another: where a
        ;; tie-break decides, a trial is about it half the time
        twinned (twinned-records recs)
        ;; the record a trial is about: one with a twin half the
        ;; time, else the one its point sits in
        rec (if (and (seq twinned) (even? ri))
              (nth twinned (mod (quot ri 2) (count twinned)))
              (:rec point))
        ;; half the time a point's keys and value go to the law's
        ;; scalars in order, the last to its value: [t m] a line and a
        ;; member of it
        scalar-idx (vec (keep-indexed (fn [j k] (when k j)) kinds))
        path (:vals point)
        by-place (when (and point (odd? ri))
                   (into {} (map vector (reverse scalar-idx) (reverse path))))]
    {:inside inside :point point :rec rec :by-place by-place}))

(defn- scalar-pool
  "The [key value] pairs scalar variable nm, of kind, at place j, may take
  its value from in a trial about focus, and whether the trial relates
  it to its point: [pool related?]."
  [{:keys [inside point rec by-place]} tenv nm kind j focus? i]
  (let [own (keyword (clojure.core/name nm))
        of-rec (when (and kind rec) (filterv #(fits-kind? kind (second %)) (seq rec)))
        named (filterv #(= own (first %)) of-rec)
        compared (get-in tenv [::seeds ::compares nm])
        near (filterv #(contains? compared (first %)) of-rec)
        ok (when kind (filterv #(fits-kind? kind (second %)) inside))
        named-anywhere (filterv #(= own (first %)) ok)
        ;; the record's own field of that name, or one the code
        ;; compares it with; else a field of that name
        ;; anywhere, else anything inside
        at-rec (cond (seq named) named (seq near) near)
        ;; the keys on the way to the point, and the point
        on-path (when (and kind point)
                  (not-empty (filterv #(fits-kind? kind (second %))
                                      (map (fn [x] [nil x]) (:vals point)))))
        placed (let [y (get by-place j ::none)]
                 (when (and kind (not= ::none y) (fits-kind? kind y)) [[nil y]]))
        pool (cond at-rec at-rec
                   (and focus? placed) placed
                   (and focus? on-path) on-path
                   (and (seq named-anywhere) (even? i)) named-anywhere
                   :else ok)]
    [pool (and focus? (or at-rec on-path))]))

(defn- related-value
  "Variable nm's value x in a trial about focus: a scalar related to the
  trial's point, or now and then to what is inside the other values;
  else x as drawn."
  [focus tenv focus? [x nm] kind [use? i off] j]
  (let [[pool related?] (scalar-pool focus tenv nm kind j focus? i)]
    ;; a trial about a point relates every scalar to it; the
    ;; others, as any trial, now and then
    (if (and kind (or related? use?) (seq pool))
      (let [y (second (nth pool (mod (quot i 2) (count pool))))]
        ;; an integer, or one either side of it: a `now` just
        ;; before an `:expires`, at it, or just past it
        (if (integer? y)
          (let [z (+ y off)] (if (and (= :nat kind) (neg? z)) y z))
          y))
      x)))

(defn- related-gen
  "Generators for a law's variables, drawn together: half the trials are
  about one record inside the law's other values, every scalar -- a Nat,
  Int or Keyword -- a value of that record, and in the rest a scalar now
  and then is one. `(forall [s Stock, sku Nat, now Nat] ...)` asks after a lot's
  sku at a time near its expiry, a field of the scalar's own name first,
  an integer now and then one either side of it.  Drawn apart, a law
  almost never asks after a sku the stock holds, nor at a time one of
  its lots is live.  The choice is drawn beside the values, so they
  shrink as they would apart and the choice toward none."
  [bs tenv]
  (let [gens (mapv #(type->gen (second %) tenv) bs)
        kinds (mapv (fn [[_ t]] (scalar-kind t tenv)) bs)
        choice (gen/tuple (gen/frequency [[2 (gen/return false)] [1 (gen/return true)]])
                          gen/nat
                          (gen/elements [0 -1 1]))]
    (if (or (not-any? some? kinds) (every? some? kinds))
      gens
      [(gen/fmap
         (fn [[vs [focus? ri] choices]]
           (let [focus (trial-focus vs kinds ri)]
             (mapv (fn [xn kind ch j] (related-value focus tenv focus? xn kind ch j))
                   (map vector vs (map first bs)) kinds choices (range))))
         (gen/tuple (apply gen/tuple gens)
                    (gen/tuple (gen/frequency [[1 (gen/return false)] [1 (gen/return true)]]) gen/nat)
                    (apply gen/tuple (repeat (count bs) choice))))])))

(defn- evaluate-closed-law
  "A law with no variables, run once."
  [ctx name body]
  (let [r (holds (assoc ctx :vars []) body {})]
    (if (= :pass (:result r))
      {:law name :status :evaluated}
      {:law name :status :failed :counterexample {}
       :detail (or (:detail r) [[body "the hypothesis does not hold"]])})))

(defn- given-witness-holds?
  "Does the witness the spec gives an existential law take it?"
  [ctx body witness]
  (let [[ebs inner] (leading-exists body)
        xs (mapv first ebs)]
    (and (= (count xs) (count witness))
         (= :pass (:result (holds (assoc ctx :vars xs) inner (zipmap xs witness)))))))

(defn- search-witness
  "An existential law, its witness searched for: a witness is a
  counterexample to its negation, so test.check finds it and shrinks it
  to the simplest one.  The search stops at the first, so a rare one -- a
  pong game a point from won, with the ball past the paddle -- is looked
  for harder than a law is tested: at least witness-trials values."
  [ctx name body witness {:keys [trials seed max-size]}]
  (let [[ebs inner] (leading-exists body)
        xs (mapv first ebs)
        ctx* (assoc ctx :vars xs)
        res (tc/quick-check (max trials witness-trials)
              (prop/for-all* (mapv #(type->gen (second %) (:tenv ctx)) ebs)
                               (fn [& vs] (not= :pass (:result (holds ctx* inner (zipmap xs vs))))))
              :seed seed :max-size max-size)]
    (if (:pass? res)
      {:law name :status :failed :counterexample {} :seed (:seed res)
       :detail (cond-> [[(list 'exists (vec (apply concat ebs)) '...)
                         (str "no witness among " (:num-tests res) " generated values")]]
                 ;; one the spec gave and the law did not take: say so,
                 ;; or a wrong one looks like none at all
                 witness (conj [(list 'exists (vec (apply concat ebs)) '...)
                                (str "the witness the graph gives, " (pr-str witness) ", is not one"
                                     (when (not= (count xs) (count witness))
                                       (str ": it has " (count witness) " values for "
                                            (count xs) " variables")))]))}
      {:law name :status :witnessed :seed (:seed res)
       :witness (zipmap xs (get-in res [:shrunk :smallest]))})))

(defn- trial-holds?
  "Does a universal law's body hold on one trial's vals?  A passing trial
  counts its atoms, and a discarded one its hypothesis atoms."
  [ctx* body vars {:keys [atoms hyp-atoms counts discards]} vals]
  (case (:result (holds ctx* body (zipmap vars vals)))
    :pass (do (count-atoms! ctx* atoms counts (zipmap vars vals)) true)
    ;; a trial its hypothesis refused still shows
    ;; how the hypothesis came out, and only that:
    ;; the conclusion's clauses were not in play
    :discard (do (swap! discards inc)
                 (count-atoms! ctx* (filter hyp-atoms atoms) counts (zipmap vars vals))
                 true)
    false))

(defn- forall-outcome
  "A universal law's result from test.check's res."
  [ctx* name body vars res {:keys [counts discards unpack]}]
  (cond
    (not (:pass? res))
    (let [small (zipmap vars (unpack (get-in res [:shrunk :smallest])))]
      {:law name :status :failed
       :counterexample small
       :original (zipmap vars (unpack (:fail res)))
       :trial (:num-tests res) :seed (:seed res)
       :detail (:detail (holds ctx* body small))})

    (= @discards (:num-tests res))
    {:law name :status :failed :counterexample {} :seed (:seed res) :no-hypothesis true
     :detail [[body (str "the hypothesis never held in " (:num-tests res) " trials")]]}

    :else
    {:law name :status :tested :trials (:num-tests res) :seed (:seed res)
     :discarded @discards :coverage @counts}))

(defn- test-forall-law
  "A universal law, tested on generated values of its variables bs."
  [ctx name bs body {:keys [trials seed max-size]}]
  (let [vars (mapv first bs)
        ctx* (assoc ctx :vars vars)
        discards (atom 0)
        {:keys [atoms hyp-atoms]} (law-atom-parts body vars)
        counts (atom {})
        gens (related-gen bs (:tenv ctx))
        ;; drawn together, the values come as one vector
        together? (not= (count gens) (count bs))
        st {:atoms atoms :hyp-atoms hyp-atoms :counts counts :discards discards
            :unpack #(if together? (first %) %)}
        res (tc/quick-check trials
                            (prop/for-all* gens
                                           (fn [& vals]
                                             (trial-holds? ctx* body vars st (if together? (first vals) vals))))
                            :seed seed :max-size max-size)]
    (forall-outcome ctx* name body vars res st)))

(defn- test-law
  [ctx {:keys [name prop witness termination]} opts]
  (let [[bs body] (leading-foralls prop)]
    (cond
      ;; closed: run it once, except a termination law, which needs a proof
      (and (empty? bs) (not (quant? body)) (not termination))
      (evaluate-closed-law ctx name body)

      ;; an existential with a witness the spec gives: that one, first
      (and (empty? bs) (head? body "exists") witness (given-witness-holds? ctx body witness))
      (let [[ebs] (leading-exists body)]
        {:law name :status :witnessed :witness (zipmap (map first ebs) witness)})

      (and (empty? bs) (head? body "exists"))
      (search-witness ctx name body witness opts)

      :else
      (test-forall-law ctx name bs body opts))))

;; --- adequacy: does the spec pin the code down? ------------------------------

(defn- other-value
  "A fn from a result to a different value of type `ret`, or nil when the
  type has only one value.  Types with no perturbation of their own take
  the first of a few generated values that differs from the result."
  [ret tenv seed]
  (let [h (if (seq? ret) (first ret) ret)]
    (case h
      (Nat Int) inc
      Bool not
      String #(str % "x")
      (Unit Any) nil
      (let [g (type->gen ret tenv)
            cands (distinct (map #(gen/generate g (* 3 %) (+ seed %)) (range 8)))]
        (when (next cands)
          (fn [r] (or (first (remove #(= r %) cands)) r)))))))

(defn- pinned-args
  "{i #{values}} for each argument position of `f` that every law calls it
  with a literal at: the laws say what `f` does there and nowhere else.
  Empty when some law uses `f` as a value rather than calling it, since
  then its arguments cannot be read off the law."
  [props f n]
  (let [forms (mapcat #(tree-seq coll? seq %) props)
        calls (filter #(and (seq? %) (= f (first %))) forms)
        lit? #(or (number? %) (string? %) (keyword? %) (char? %) (boolean? %) (nil? %))]
    (if (or (empty? calls) (not= (count calls) (count (filter #{f} forms))))
      {}
      (into {} (for [i (range n)
                     :let [as (map #(nth % (inc i) ::none) calls)]
                     :when (every? #(and (not= ::none %) (lit? %)) as)]
                 [i (set as)])))))

(defn- perturbed-impostor
  "The impostor that returns the real result passed through f."
  [desc f]
  {:desc desc :kind :perturbed
   :make (fn [real] (fn [& args] (f (apply real args))))})

(defn- collection-perturbations
  "The real result of collection head h changed a little: reversed, an
  element dropped, or el added when there is one."
  [h el]
  (case h
    List (cond-> [(perturbed-impostor "returns the real result reversed" reverse)
                  (perturbed-impostor "returns the real result without its first element" rest)
                  (perturbed-impostor "returns the real result without its last element" #(or (butlast %) ()))]
           (some? el) (conj (perturbed-impostor (str "returns the real result with " (pr-str el) " added") #(cons el %))))
    Vec (cond-> [(perturbed-impostor "returns the real result reversed" #(vec (reverse %)))
                 (perturbed-impostor "returns the real result without its first element" #(vec (rest %)))
                 (perturbed-impostor "returns the real result without its last element" #(vec (butlast %)))]
          (some? el) (conj (perturbed-impostor (str "returns the real result with " (pr-str el) " added") #(conj (vec %) el))))
    Set (cond-> [(perturbed-impostor "returns the real result without one of its elements" #(if (seq %) (disj % (first (sort-by pr-str %))) %))]
          (some? el) (conj (perturbed-impostor (str "returns the real result with " (pr-str el) " added") #(conj (set %) el))))))

(defn- result-perturbations
  "The real result, changed a little: the mistakes that keep its type --
  one off, an element dropped or added, a field changed."
  [ret tenv seed other]
  (let [h (if (seq? ret) (first ret) ret)
        el (when (and (seq? ret) (contains? '#{List Vec Set} h))
             (try (gen/generate (type->gen (second ret) tenv) 3 seed) (catch Throwable _ nil)))]
    (case h
      Nat [(perturbed-impostor "returns one more than the real result" inc)
           (perturbed-impostor "returns one less than the real result (one more at 0)" #(if (pos? %) (dec %) 1))]
      Int [(perturbed-impostor "returns one more than the real result" inc)
           (perturbed-impostor "returns one less than the real result" dec)]
      Bool [(perturbed-impostor "returns the opposite of the real result" not)]
      String [(perturbed-impostor "returns the real result with a character appended" #(str % "x"))]
      (List Vec Set) (collection-perturbations h el)
      (if (and (map? ret) (seq ret) (every? keyword? (keys ret)))
        ;; a record: each field, changed alone
        (vec (for [[k kt] (sort-by (comp str key) ret)
                   :let [o (other-value (plain kt) tenv seed)]
                   :when o]
               (perturbed-impostor (str "returns the real result with its " k " changed")
                                   #(if (map? %) (update % k o) %))))
        (when other [(perturbed-impostor "returns a different value than the real result" other)])))))

(defn- off-pin-impostors
  "For each argument pins fixes to a set of literals, the impostor that
  returns the real result on those literals and other's change of it
  everywhere else.  A Bool pinned to both its values is not pinned."
  [sig pins other arg-name]
  (for [[i vs] (sort-by key pins)
        :when (not (and (= 'Bool (plain (nth (:params sig) i nil)))
                        (= #{true false} vs)))
        :let [shown (str/join ", " (map pr-str (sort-by (fn [v] [(if (number? v) 0 1)
                                                                 (if (number? v) v 0)
                                                                 (pr-str v)])
                                                        vs)))
              vs (vec vs)]]
    {:desc (str "returns a different value whenever `" (arg-name i)
                "` is not one of " shown)
     :kind :off-pin
     :make (fn [real]
             (fn [& args]
               (let [r (apply real args)]
                 (if (some #(= % (nth args i)) vs) r (other r)))))}))

(defn impostors
  "Well-typed stand-ins for fn `nm` with signature `sig`: {:desc :kind
  :make}, where (make real-fn) is the impostor.  Constants of the return
  type, each argument of the return type passed through, the real result
  perturbed, and -- for each argument `pins` fixes to a set of literals --
  the real result on those literals and a different one everywhere else.
  A spec that means something rejects every one of them."
  [nm sig argn tenv seed & [pins]]
  (let [ret (plain (:ret sig))
        g (type->gen ret tenv)
        consts (distinct [(gen/generate g 0 seed) (gen/generate g 5 (inc seed))])
        other (other-value ret tenv seed)
        arg-name #(nth argn % (str "arg" %))]
    (concat
      (for [v consts]
        {:desc (str "always returns " (pr-str v)) :kind :constant :make (fn [_] (fn [& _] v))})
      (keep-indexed (fn [i t]
                      (when (= (plain t) ret)
                        {:desc (str "returns its argument `" (arg-name i) "` unchanged")
                         :kind :pass-through
                         :make (fn [_] (fn [& args] (nth args i)))}))
                    (:params sig))
      (result-perturbations ret tenv seed other)
      (when other
        (off-pin-impostors sig pins other arg-name)))))

(def ^:private swaps
  "What a mutant puts in place of an operator: the mistake a slip of the
  hand makes."
  '{< <=, <= <, > >=, >= >, = not=, not= =, inc dec, dec inc, + -, - +, and or, or and,
    first last, rest butlast, pos? neg?, zero? pos?, empty? seq, max min, min max})

(defn- mutation-sites
  "The places in form a mutant changes, as [path replacement desc]: an
  operator swapped, an integer one off, an if's branches swapped.  A
  quoted form is data, and is left alone."
  [form]
  (letfn [(sites [f path parent]
            (cond
              (and (seq? f) (= 'quote (first f))) []
              (seq? f)
              (let [[h & args] f]
                (concat
                  (when-let [r (and (symbol? h) (get swaps (symbol (name h))))]
                    [[(conj path 0) r (str "uses `" r "` for `" h "` in " (pr-str f))]])
                  (when (and (contains? '#{if clojure.core/if} h) (= 4 (count f)))
                    [[path (list h (nth f 1) (nth f 3) (nth f 2)) (str "swaps the branches of " (pr-str f))]])
                  (mapcat (fn [i x] (sites x (conj path i) f)) (range 1 (count f)) args)))
              (vector? f) (mapcat (fn [i x] (sites x (conj path i) f)) (range) f)
              (and (integer? f) (not (boolean? f)))
              (for [x [(inc f) (dec f)]]
                [path x (str "has " x " for " f (when parent (str " in " (pr-str parent))))])
              :else []))]
    (sites form [] nil)))

(defn- put-at
  "form with the part at path replaced by x; lists stay lists."
  [form path x]
  (if (empty? path)
    x
    (let [[i & more] path
          v (vec form)
          v (assoc v i (put-at (nth v i) more x))]
      (if (vector? form) v (with-meta (apply list v) (meta form))))))

(declare static-check defn-parts source-url unbang)

(defn- mutant-static-ok?
  "Does writ's static check pass defn f of nm with its body body*, and
  certify outright that it terminates?  A mutant whose termination rests
  on laws still to prove may not terminate, and running it could hang."
  [e f nm params body*]
  (let [f* (apply list (concat (take-while #(not= params %) f) [params] body*))
        s (static-check (assoc e ::forms-override {nm f*}))]
    (and (:ok s)
         (not-any? #(= nm (:fn %)) (:decreases-obligations s)))))

(defn- run-caught
  "{:ok result} of g on args, or ::threw."
  [g args]
  (try {:ok (apply g args)} (catch Throwable _ ::threw)))

(defn- mutant-differs
  "The first of 200 drawn inputs on which g and the real fn differ, as
  {param value} with the arguments in order under ::args in its meta;
  nil when none does, or when the params have no generators."
  [ctx sig params seed gens real g]
  (when gens
    (first (for [i (range 200)
                 :let [args (map-indexed (fn [j t] (draw ctx t (mod i 20) (+ seed i (* 31 j)))) (:params sig))]
                 :when (not= (run-caught real args) (run-caught g args))]
             (with-meta (zipmap (map-indexed (fn [i _] (nth params i (symbol (str "arg" i)))) (:params sig)) args)
               {::args (vec args)})))))

(defn- eval-mutant
  "The fn nm of params with body body*, evaluated in target; nil when it
  does not compile."
  [target nm params body*]
  (try (binding [*ns* (the-ns target)]
         (eval (list* 'fn nm params body*)))
       (catch Throwable _ nil)))

(defn- mutant-impostor
  "Mutant g as an impostor, when differ finds an input that tells it
  from the real fn."
  [g desc differ]
  (when-let [d (differ g)]
    {:desc (str desc ", and it differs from the real fn on " (pr-str d))
     :kind :mutant
     :args (::args (meta d))
     :make (fn [_] g)}))

(defn- mutants
  "Mutants of signed fn nm, as impostors: its source changed at one place,
  kept only when writ's static check still passes it -- so it is
  well-typed and terminates -- and when some input tells it from the
  real fn, which :distinguish holds.  A mutant no input tells apart is the
  same fn, and never a gap.  At most budget of them."
  [e target nm sig ctx seed budget]
  (let [forms (book/read-forms (source-url target))
        f (first (filter #(and (ck/defn-form? %) (= nm (second %))) forms))
        {:keys [params body]} (when f (defn-parts f))]
    (when (and f (vector? params))
      (let [gens (try (mapv #(type->gen % (:tenv ctx)) (:params sig)) (catch Throwable _ nil))
            real @(ns-resolve (the-ns target) nm)
            differ #(mutant-differs ctx sig params seed gens real %)]
        (->> (mutation-sites (vec body))
             (take (* 4 budget))
             (keep (fn [[path x desc]]
                     (let [body* (seq (put-at (vec body) path x))]
                       (when (mutant-static-ok? e f nm params body*)
                         (some-> (eval-mutant target nm params body*)
                                 (mutant-impostor desc differ))))))
             (take budget))))))

(declare leading-foralls holds)

(defn- holds-sampled?
  "Does `prop` hold on `n` deterministic samples?  Existentials never
  reject an impostor; a law's own failure is what adequacy looks for."
  [ctx prop n seed]
  (let [[bs body] (leading-foralls prop)]
    (cond
      (and (empty? bs) (not (quant? body)))
      (not= :fail (:result (holds (assoc ctx :vars []) body {})))

      (empty? bs) true

      :else
      (let [vars (mapv first bs)
            ctx* (assoc ctx :vars vars)]
        ;; each variable its own seed: with one seed, two variables of a
        ;; type get the same value every time, and a law relating them
        ;; never sees them differ
        (and (every? (fn [i]
                       (not= :fail (:result (holds ctx* body
                                                   (zipmap vars (map-indexed
                                                                  (fn [j [_ t]] (draw ctx t (mod i 30)
                                                                                          (+ seed i (* 7919 j))))
                                                                  bs))))))
                     (range n))
             ;; the inputs the solver found to meet a hypothesis no sample meets
             (every? #(not= :fail (:result (holds ctx* body %))) (::witness (meta prop))))))))

(defn- match-arg
  "The law variables argument form f pins when the call is made at value
  v, added to m, or nil when f cannot give v: a variable is v (the same v
  wherever it appears), a vector literal is a vector of as many, each
  part matched, a literal is itself, and an expression of none of the
  law's variables is any value."
  [f v vars m]
  (cond
    (contains? vars f) (if (contains? m f) (when (= v (get m f)) m) (assoc m f v))
    (vector? f) (when (and (vector? v) (= (count f) (count v)))
                  (reduce (fn [m [g x]] (or (match-arg g x vars m) (reduced nil))) m (map vector f v)))
    (or (keyword? f) (number? f) (string? f) (nil? f) (boolean? f) (char? f)) (when (= f v) m)
    (and (seq? f) (= 'quote (first f))) (when (= (second f) v) m)
    (not-any? vars (tree-seq coll? seq f)) m
    :else nil))

(defn- pin-sites
  "The calls of fn qnm in law prop at which the law can be run at given
  arguments of qnm: each as a fn of the arguments to the law variables
  they pin, or nil where that call cannot be made at them.  A call whose
  arguments are the law's variables, or are built of them,
  (size [:add a b]), at [:add [:num 1] [:var :x]] pins a and b."
  [prop qnm n]
  (let [[bs body] (leading-foralls prop)
        vars (set (map first bs))]
    (vec (for [forms (distinct
                       (for [c (tree-seq coll? seq body)
                             :when (and (seq? c) (= qnm (first c)) (= n (count (rest c))))
                             :let [forms (vec (rest c))]
                             :when (some #(some vars (tree-seq coll? seq %)) forms)
                             :when (every? #(or (contains? vars %) (vector? %)
                                                (not-any? vars (tree-seq coll? seq %)))
                                           forms)]
                         forms))]
             (fn [args]
               (let [m (reduce (fn [m [f a]] (or (match-arg f a vars m) (reduced nil)))
                               {} (map vector forms args))]
                 (when (seq m) m)))))))

(defn- rejects-at?
  "Does law prop fail when run with fn qnm's arguments set to args, at a
  call that takes them straight from the law's variables, the law's
  other variables drawn n times?  A pinned value its variable's type
  does not take is no input of the law."
  [ctx prop qnm args n seed]
  (let [[bs body] (leading-foralls prop)
        vars (mapv first bs)
        types (into {} bs)
        ctx* (assoc ctx :vars vars)]
    (boolean
      (some (fn [site]
              (let [pinned (site args)]
                (when (and pinned (every? (fn [[v x]] (conforms? (get types v) x (:tenv ctx))) pinned))
                  (let [rest-bs (remove #(contains? pinned (first %)) bs)]
                    (some (fn [i]
                            (= :fail (:result
                                       (holds ctx* body
                                              (merge (zipmap (map first rest-bs)
                                                             (map-indexed (fn [j [_ t]] (draw ctx t (mod i 30) (+ seed i (* 7919 j))))
                                                                          rest-bs))
                                                     pinned)))))
                          (range n))))))
            (pin-sites prop qnm (count args))))))

(defn- rejects-at-env
  "Where law prop fails with fn qnm's arguments set to args, its other
  variables drawn n times: {:env :detail}, or nil."
  [ctx prop qnm args n seed]
  (let [[bs body] (leading-foralls prop)
        vars (mapv first bs)
        types (into {} bs)
        ctx* (assoc ctx :vars vars)]
    (first
      (for [site (pin-sites prop qnm (count args))
            :let [pinned (site args)]
            :when (and pinned (every? (fn [[v x]] (conforms? (get types v) x (:tenv ctx))) pinned))
            :let [rest-bs (remove #(contains? pinned (first %)) bs)]
            i (range n)
            :let [env (merge (zipmap (map first rest-bs)
                                     (map-indexed (fn [j [_ t]] (draw ctx t (mod i 30) (+ seed i (* 7919 j))))
                                                  rest-bs))
                             pinned)
                  h (holds ctx* body env)]
            :when (= :fail (:result h))]
        {:env env :detail (:detail h)}))))

(def ^:dynamic *stand-ins*
  "var -> the fn a stand-in puts in its place, on this thread: a var
  adequacy dispatches calls it while it judges stand-ins, so threads judge
  different ones at once."
  {})

(defn- dispatching
  "In place of fn real at var v: the stand-in this thread has for v, or real."
  [v real]
  (fn [& args]
    (if-let [g (get *stand-ins* v)]
      (apply g args)
      (apply real args))))

(declare adequacy*)

(def ^:dynamic *target-originals*
  "Uninstrumented target fns available while adequacy judges stand-ins."
  {})

(defn- adequacy
  "Swap each signed public fn for its impostors, and run every law against
  each.  The impostors of every fn are judged at once, each on its own
  thread's view of the fns.  Returns, per fn, [{:fn f :laws n :rejected
  [impostor] :survivors [desc]}]: a survivor is a gap in the spec."
  [ctx target fns anns props {:keys [trials seed]} & [extra]]
  (let [vars (into {} (for [nm fns
                            :let [v (ns-resolve (the-ns target) nm)]
                            :when (and (var? v) (fn? @v))]
                        [nm [v @v (get *target-originals* v @v)]]))]
    (try
      (doseq [[_ [v current]] vars] (alter-var-root v (constantly (dispatching v current))))
      (adequacy* {:ctx ctx :target target :fns fns :anns anns :props props
                  :trials trials :seed seed :extra extra :vars vars})
      (finally
        (doseq [[_ [v current]] vars] (alter-var-root v (constantly current)))))))

(defn- standin-judges
  "The laws that judge stand-in imp.  A stand-in off an example is judged
  by the other laws: the example's own law rejects it, and says nothing
  of them."
  [props imp]
  (if (= :off-example (:kind imp)) (remove #(::example (meta %)) props) props))

(defn- standin-verdict
  "Do the laws that judge stand-in imp all hold with s* in v's place:
  sampled, and run at the arguments imp names, if any?"
  [{:keys [ctx props trials seed]} v qnm imp s*]
  (let [judges (standin-judges props imp)]
    (binding [*stand-ins* {v s*}]
      (and (every? #(holds-sampled? ctx % trials seed) judges)
           (not (and (:args imp)
                     (some #(rejects-at? ctx % qnm (:args imp) 10 seed) judges)))))))

(defn- standin-survives?
  "Does stand-in imp of fn entry f survive the laws, so that it shows a
  gap in them?  A mutant is told apart at the input that shows it: when
  the samples miss it, each law that calls the fn on its own variables
  is run there, so a survivor is a gap in the laws, not in the data."
  [job {:keys [v real baseline qnm]} imp]
  (try
    (let [s ((:make imp) (if (= :mutant (:kind imp)) real baseline))
          calls (atom [])
          s* (fn [& a]
               (let [x (apply s a)]
                 (swap! calls conj [a x])
                 x))
          verdict (standin-verdict job v qnm imp s*)
          ;; compare after restoring ordinary dispatch, so a recursive
          ;; baseline cannot re-enter the stand-in
          differed (and verdict
                        (some (fn [[a x]]
                                (not= x (try (apply baseline a) (catch Throwable _ ::threw))))
                              @calls))]
      (and verdict
           ;; one off the laws' pins differs where they do not
           ;; look, and that is the gap it shows
           ;; and one no law calls is a gap of the plainest kind
           (or (some? (:args imp)) (contains? #{:off-pin :off-example} (:kind imp))
               differed (empty? @calls))))
    (catch Throwable _ false)))

(defn- example-standin
  "A stand-in for fn nm off example law p, written in namespace sns: it
  agrees with the real fn except at the example's arguments, where it
  returns (other out); nil when that is out itself or the example cannot
  be read."
  [nm other [p {forms :args sns :spec-ns}]]
  ;; an example may name the spec's own values
  ;; or call the target, (example f [(g sample)]
  ;; ...): the stand-in is off at what they are,
  ;; read from the law, whose names are qualified
  (let [[_ call out] p
        vs (try (binding [*ns* (the-ns sns)]
                  (mapv eval (cons out (rest call))))
                (catch Throwable _ nil))]
    (when vs
      (let [[out & args] vs, args (vec args), wrong (other out)]
        (when (not= wrong out)
          {:desc (str "agrees with the real fn except at " (pr-str (list* nm forms))
                      ", where it returns " (pr-str wrong) " -- the example says "
                      (pr-str out) ", and no other law says what `" nm "` returns there")
           :kind :off-example
           :args args
           :make (fn [real] (fn [& a] (if (= (vec a) args) wrong (apply real a))))})))))

(defn- off-example-standins
  "A stand-in for fn nm, of signature sig, off each example law of it."
  [{:keys [ctx props seed]} nm sig]
  (let [ret (plain (:ret sig))
        other (other-value ret (:tenv ctx) seed)]
    (when other
      (keep #(example-standin nm other %)
            (keep #(let [x (::example (meta %))]
                     (when (= nm (:fn x)) [% x]))
                  props)))))

(defn- standin-gap
  "What surviving stand-in imp of fn nm says is missing from the laws."
  [props nm qnm imp]
  (if (and (:args imp) (not= :off-example (:kind imp)))
    (str (:desc imp)
         (if (some #(seq (pin-sites % qnm (count (:args imp)))) props)
           ", and no law tells it apart, even run there"
           (str ", and no law calls `" nm "` on its own variables, so none could be run there")))
    (:desc imp)))

(defn- fn-standins
  "Signed fn nm, as adequacy judges it: its var, the real fn and the
  baseline a stand-in is made from, its qualified name, and its
  stand-ins."
  [{:keys [ctx target anns props seed extra vars] :as job} nm]
  (let [v (ns-resolve (the-ns target) nm)
        real (or (second (get vars nm)) @v)
        baseline (or (nth (get vars nm) 2) real)
        sig (get anns nm)
        argn (vec (take (count (:params sig)) (first (:arglists (meta v)))))
        qnm (symbol (name target) (name nm))
        pins (pinned-args props qnm (count (:params sig)))
        off-examples (off-example-standins job nm sig)
        imps (vec (concat (impostors nm sig argn (:tenv ctx) seed pins)
                          off-examples
                          (when extra (extra nm sig))))]
    {:nm nm :v v :real real :baseline baseline :qnm qnm :imps imps}))

(defn- warm-draws
  "Draw the values every stand-in is judged on, first and at once: judged
  at once, the stand-ins would all wait on the same draw."
  [{:keys [ctx props trials seed]}]
  (par-map (fn [[t size sd]] (try (draw ctx t size sd) (catch Throwable _ nil)))
           (distinct (for [p props
                           :let [[bs] (leading-foralls p)]
                           i (range trials)
                           [j [_ t]] (map-indexed vector bs)]
                       [t (mod i 30) (+ seed i (* 7919 j))]))))

(defn- verdicts-by-fn
  "The flat verdicts, split into one vector per fn entry, by its count of
  stand-ins."
  [verdicts per-fn]
  (loop [vs verdicts, fs per-fn, out []]
    (if-let [f (first fs)]
      (let [n (count (:imps f))]
        (recur (drop n vs) (rest fs) (conj out (vec (take n vs)))))
      out)))

(defn- credit-standin
  "done, with each law about fn v not credited yet that, on its own,
  tells rejected stand-in imp apart; reduced once every law is."
  [{:keys [ctx trials seed]} v real about done imp]
  (let [open (remove #(or (nil? (::law (meta %))) (contains? done (::law (meta %))))
                     about)]
    (if (empty? open)
      (reduced done)
      (try
        (binding [*stand-ins* {v ((:make imp) real)}]
          (into done (keep #(when-not (holds-sampled? ctx % trials seed)
                              (::law (meta %)))
                           open)))
        (catch Throwable _ done)))))

(defn- adequacy-row
  "Adequacy's report on fn entry f, whose stand-ins got verdicts vs."
  [{:keys [props] :as job} {:keys [nm v real qnm imps]} vs]
  (let [{survived true rejected false} (group-by first (map vector vs imps))
        survived (map second survived)
        rejected (map second rejected)
        ;; which laws, each on its own, tell some stand-in apart: a
        ;; law that tells none says no more than the types do
        about (filter #(some #{qnm} (tree-seq coll? seq %)) props)
        credited (reduce #(credit-standin job v real about %1 %2) #{} rejected)]
    {:fn nm
     :laws (count about)
     :about (set (keep #(::law (meta %)) about))
     :credited credited
     :impostors (+ (count rejected) (count survived))
     :rejected (mapv #(dissoc % :make :args) rejected)
     :survivors (mapv #(standin-gap props nm qnm %) survived)}))

(defn- adequacy*
  "Adequacy over job, {:ctx :target :fns :anns :props :trials :seed :extra
  :vars}, once each fn of vars dispatches to this thread's stand-in."
  [{:keys [fns] :as job}]
  (let [per-fn (mapv #(fn-standins job %) fns)
        _ (warm-draws job)
        ;; every stand-in of every fn, judged at once
        verdicts (par-map (fn [[i imp]] (standin-survives? job (nth per-fn i) imp))
                          (for [[i f] (map-indexed vector per-fn), imp (:imps f)] [i imp]))
        verdicts (verdicts-by-fn verdicts per-fn)]
    (mapv #(adequacy-row job %1 %2) per-fn verdicts)))

;; --- the target's source -----------------------------------------------------

(def ^:private spec-forms-accepted
  (str "is not supported: in the code a spec covers, writ checks def and defn "
       "forms only (the ns form and comment blocks are skipped)"))

(defn- source-url [target]
  (let [base (-> (name target) (str/replace "-" "_") (str/replace "." "/"))]
    (or (io/resource (str base ".clj")) (io/resource (str base ".cljc"))
        (fail! "cannot find the source of `" target "` on the classpath"))))

(defn- defn-parts
  "[name docstring? attrs? params body] positions for a defn form."
  [f]
  (let [[h nm & tail] f
        doc (when (string? (first tail)) (first tail))
        tail (if doc (rest tail) tail)
        attrs (when (map? (first tail)) (first tail))
        tail (if attrs (rest tail) tail)]
    {:head h :name nm :doc doc :attrs attrs :params (first tail) :body (rest tail)}))

(defn- annotate-defn
  "Put a spec signature on a plain defn: param types as :writ/type, the
  return type as the name's :tag -- where writ's checker reads them."
  ([f sig] (annotate-defn f sig nil nil))
  ([f sig decreases] (annotate-defn f sig decreases nil))
  ([f sig decreases requires]
  (let [{:keys [head name doc attrs params body]} (defn-parts f)]
    (when-not (vector? params)
      (fail! "`" name "` is multi-arity; `ann` gives a single signature"))
    (let [fixed (vec (take-while #(not= '& %) params))
          rest? (some #{'&} params)]
      (when (if rest?
              (< (count (:params sig)) (count fixed))
              (not= (count (:params sig)) (count fixed)))
        (fail! "`ann " name "` gives " (count (:params sig)) " parameter type(s) but `"
               name "` takes " (count fixed)))
      (let [types (:params sig)
            params* (loop [ps params, ts types, out []]
                      (cond
                        (empty? ps) out
                        (= '& (first ps)) (into out ps)
                        (or (symbol? (first ps)) (coll? (first ps)))
                        (recur (rest ps) (rest ts)
                               (conj out (vary-meta (first ps) assoc :writ/type (first ts))))
                        :else (recur (rest ps) (rest ts) (conj out (first ps)))))]
        (let [attrs (cond-> attrs
                      decreases (assoc :writ/decreases decreases)
                      requires (assoc :writ/requires requires))]
          (apply list (concat [head (vary-meta name assoc :tag (:ret sig))]
                              (when doc [doc]) (when attrs [attrs])
                              [params*] body))))))))

(declare erase erase-data refines-of)

(declare ns-names core-name?)

(defn- validate-loop-specs! [target loop-specs forms]
  (doseq [{:keys [fn bindings]} loop-specs]
    (let [f (first (filter #(and (ck/defn-form? %) (= fn (second %))) forms))]
      (when-not f
        (fail! "`loop-spec " fn "` names no defn in " target))
      (when-let [why (loop/shape-problem f (count bindings))]
        (fail! "`loop-spec " fn "` " why))))
  nil)

(defn- validate-decreases-via! [e]
  (let [via (get-in e [::proof :decreases-via])]
    (doseq [[f _] via]
      (when-not (contains? (:anns e) f)
        (fail! "`decreases-via " f "` names no signed fn"))
      (when-not (get-in e [:contracts f :decreases])
        (fail! "`decreases-via " f "` needs an `ann " f "` :decreases measure"))
      (when (some #(= f (:fn %)) (:loop-specs e))
        (fail! "`decreases-via " f "` cannot be combined with `loop-spec " f
               "`; loop termination lemmas are not supported in this increment"))))
  nil)

(defn- static-forms
  "The target's top-level forms, each defn a mutant stands in for read as
  the mutant's source."
  [{:keys [target] :as e}]
  (cond->> (book/read-forms (source-url target))
    ;; a mutant's source in place of the fn's own
    (::forms-override e)
    (mapv #(if (and (ck/defn-form? %) (contains? (::forms-override e) (second %)))
             (get (::forms-override e) (second %))
             %))))

(defn- defn-privacy
  "{name private?} for each defn among forms."
  [forms]
  (into {} (keep (fn [f] (when (ck/defn-form? f)
                           (let [p (defn-parts f)]
                             [(:name p) (or (= "defn-" (name (first f)))
                                            (boolean (:private (meta (:name p)))))]))))
        forms))

(defn- static-loop-spec-fns
  "A loop-spec's fn, and a fn whose tail loop terminates by a measure read
  off its guard, certified with no spec."
  [{:keys [target] :as e} anns others]
  (into (set (map :fn (:loop-specs e)))
        (for [f others
              :when (and (ck/defn-form? f)
                         (contains? anns (second f))
                         (not-any? #(= (second f) (:fn %)) (:loop-specs e))
                         (binding [loop/*target* target]
                           (loop/terminates? f (get anns (second f)))))]
          (second f))))

(defn- static-extra-sigs
  "The signatures the spec assumes, by the qualified name an alias
  resolves to, and by a name the target refers."
  [e nsf refs]
  (let [sig-of #(unbang (erase (get (:assumes e) %) refs))
        {:keys [refers] :as names} (some-> (first nsf) ns-names)]
    (merge (into {} (for [q (keys (:assumes e))] [q (sig-of q)]))
           ;; a core fn by its plain name, where the
           ;; code reads that name as core's
           (into {} (for [q (keys (:assumes e))
                          :when (and (= "clojure.core" (namespace q))
                                     (core-name? names (symbol (name q))))]
                      [(symbol (name q)) (sig-of q)]))
           (into {} (for [[r q] refers :when (contains? (:assumes e) q)]
                      [r (sig-of q)])))))

(defn- static-loop-results
  "After the book is checked: each decreases-via fn must have its
  obligation, and the loop-specs are completed and proved.  The result
  of a static check that passes."
  [{:keys [target] :as e} defns anns others]
  (let [obligations @ck/*decreases-obligations*
        _ (doseq [[f _] (get-in e [::proof :decreases-via])]
            (when-not (some #(and (= f (:fn %)) (= :decreases (:kind %))) obligations)
              (fail! "`decreases-via " f "` names a fn with no self-call or function-tail `recur`")))
        specs (binding [loop/*target* target]
                (mapv (fn [spec]
                        (loop/complete spec anns (:contracts e)
                                       (first (filter #(and (seq? %) (= (:fn spec) (second %))) others))))
                      (:loop-specs e)))
        proofs (binding [loop/*target* target]
                 (loop/check-specs specs anns (:contracts e) others))
        evidence (into {}
                       (for [spec specs
                             :let [f (first (filter #(and (seq? %) (= (:fn spec) (second %))) others))]]
                         [(:fn spec) {:target target :form f :spec spec :sig (get anns (:fn spec))}]))]
    {:ok true :defns defns :loop-proofs proofs :loop-evidence evidence
     :decreases-obligations obligations}))

(defn- annotate-signed
  "forms, each defn the spec signs annotated with its type and contract."
  [e anns forms]
  (mapv (fn [f]
          (if (and (ck/defn-form? f) (contains? anns (second f)))
            (annotate-defn f (get anns (second f))
                           (get-in e [:contracts (second f) :decreases])
                           (get-in e [:contracts (second f) :requires]))
            f))
        forms))

(defn- static-check
  "Run writ's rules over the target's source with the spec's types, each
  refinement read as its base type.  Returns {:ok true :defns {name
  private?}} or {:ok false :error msg}."
  [{:keys [target data anns] :as e}]
  (try
    (let [forms (static-forms e)
          defns (defn-privacy forms)
          missing (remove #(contains? defns %) (sort (keys anns)))
          refs (refines-of e)
          ;; to the type checker a ! type is its plain type: NaN is a Double
          anns (into {} (map (fn [[k sig]] [k (unbang (erase sig refs))])) anns)
          own-names (set (map second data))
          data (mapv #(unbang (erase-data % refs))
                     (concat data (remove #(contains? own-names (second %)) (::uses-data e))))]
      (when (seq missing)
        (fail! "the spec gives `" (first missing) "` a signature, but `" target
               "` defines no fn `" (first missing) "`"))
      (validate-decreases-via! e)
      (validate-loop-specs! target (:loop-specs e) forms)
      (let [forms* (annotate-signed e anns forms)
            [nsf others] [(filter #(head? % "ns") forms*) (remove #(head? % "ns") forms*)]]
        (binding [ck/*affine* false
                  ck/*descend-all* true
                  ck/*loop-spec-fns* (static-loop-spec-fns e anns others)
                  ck/*decreases-via* (set (keys (get-in e [::proof :decreases-via])))
                  ck/*decreases-obligations* (atom [])
                  ty/*tagged* true
                  book/*forms-accepted* spec-forms-accepted
                  book/*extra-sigs* (static-extra-sigs e nsf refs)]
          (book/check-book (vec (concat nsf data others)))
          (static-loop-results e defns anns others))))
    (catch Throwable e
      {:ok false :error (or (ex-message e) (str e))})))

(defn- form-name [f]
  (when (and (seq? f) (symbol? (second f))) (second f)))

(defn- scan-form-status
  "[status why] of form f, named nm: checked against the ns forms nsf and
  the forms kept above it, or blocked by a name it uses that did not pass."
  [nsf kept blocked nm f]
  (let [dep (first (keep #(when (symbol? %)
                            (let [s (symbol (name %))]
                              (when (and (not= nm s) (contains? blocked s)) s)))
                         (tree-seq coll? seq (rest f))))]
    (if dep
      [(get blocked dep)
       (str "it uses `" dep "`, which "
            (if (= :needs-ann (get blocked dep))
              "needs an `ann` first"
              "writ cannot check"))]
      (try
        (binding [ck/*affine* false
                  ck/*descend-all* true
                  ty/*tagged* true
                  book/*forms-accepted* spec-forms-accepted]
          (book/check-book (vec (concat nsf kept [f]))))
        [:ok nil]
        (catch Throwable e
          (let [m (str/replace (or (ex-message e) (str e)) #"^Writ: " "")]
            [(if (str/includes? m "must be a finite collection") :needs-ann :no)
             m]))))))

(defn- scan-rows
  "A row per form of body, each checked in order against the ns forms nsf
  and the forms above it that passed."
  [nsf body]
  (loop [fs body, kept [], blocked {}, out []]
    (if-let [f (first fs)]
      (let [nm (form-name f)
            [status why] (scan-form-status nsf kept blocked nm f)]
        (recur (rest fs)
               (if (= :ok status) (conj kept f) kept)
               (if (and nm (not= :ok status)) (assoc blocked nm status) blocked)
               (conj out (cond-> {:name nm :head (first f) :status status
                                  :private? (boolean (or (head? f "defn-")
                                                         (and nm (:private (meta nm)))))}
                           why (assoc :why why)))))
      out)))

(defn- scan-label
  "A scanned form's name, with its head when it is no def or defn, and
  whether it is private."
  [{:keys [name head private?]}]
  (str (or name head)
       (when-not (contains? #{"defn" "defn-" "def"} (clojure.core/name head))
         (str " (" head ")"))
       (when private? " (private)")))

(defn- scan-message
  "The summary of a scan of target's rows, to read."
  [target rows]
  (let [group (fn [k title]
                (when-let [rs (seq (filter #(= k (:status %)) rows))]
                  (str "\n\n" title
                       (apply str (for [r rs]
                                    (str "\n  " (scan-label r)
                                         (when (:why r) (str ": " (:why r)))))))))
        n (fn [k] (count (filter #(= k (:status %)) rows)))]
    (str "writ.spec/scan " target ": " (n :ok) " of " (count rows)
         " forms can be checked"
         (when (pos? (n :needs-ann)) (str ", " (n :needs-ann) " more once signed"))
         (group :ok "can be checked:")
         (group :needs-ann "can be checked once an `ann` types its collection:")
         (group :no "cannot be checked:"))))

(defn scan
  "Which of `target`'s top-level forms writ could check, before any spec is
  written.  Reads the source from the classpath without loading it, and
  checks each form in order against the forms above it that passed.
  Returns {:target t :forms [{:name :head :private? :status :why}]}, with
  :status :ok, :needs-ann (it fails only because a collection it recurses
  over has no type, which an `ann` gives it) or :no, and :message, a
  summary to read."
  [target]
  (let [forms (book/read-forms (source-url target))
        nsf (filterv #(head? % "ns") forms)
        body (remove #(or (head? % "ns") (head? % "comment")) forms)
        rows (scan-rows nsf body)]
    {:target target
     :forms rows
     :message (scan-message target rows)}))

;; --- the call graph --------------------------------------------------------------

(defn- ns-names
  "The names an ns form brings in: {:aliases {alias lib} :refers {name
  lib/name} :excludes #{name}}, from its :require clauses and the
  clojure.core names its :refer-clojure :exclude leaves out."
  [ns-form]
  (assoc
  (reduce (fn [acc [lib & opts]]
            (let [o (apply hash-map (take (* 2 (quot (count opts) 2)) opts))]
              (cond-> acc
                (symbol? (:as o)) (assoc-in [:aliases (:as o)] lib)
                (sequential? (:refer o))
                (update :refers into (map (fn [r] [r (symbol (name lib) (name r))]))
                        (:refer o)))))
          {:aliases {} :refers {}}
          (for [clause (rest ns-form)
                :when (and (seq? clause) (= :require (first clause)))
                spec (rest clause)
                :when (or (vector? spec) (symbol? spec))]
            (if (symbol? spec) [spec] (seq spec))))
  :excludes (set (for [clause (rest ns-form)
                       :when (and (seq? clause) (= :refer-clojure (first clause)))
                       :let [o (apply hash-map (take (* 2 (quot (count (rest clause)) 2)) (rest clause)))]
                       x (:exclude o)]
                   x))))

(defn- core-name?
  "Does a namespace with these names read the plain name nm as
  clojure.core's?"
  [{:keys [refers excludes]} nm]
  (not (or (contains? refers nm) (contains? excludes nm))))

(defn- callee
  "What a name in a body refers to in the call graph: the simple name of
  one of the namespace's own fns, or a qualified fn of another namespace.
  nil for clojure.core, host members, and anything else."
  [s own {:keys [aliases refers]}]
  (cond
    (nil? (namespace s)) (cond (contains? own s) s
                               (contains? refers s) (get refers s))
    (l/host-member? s) nil
    :else (let [q (symbol (namespace s))
                lib (get aliases q q)
                nm (symbol (name s))]
            ;; the namespace decides: other/f is other's f even when this
            ;; namespace has an f of its own
            (cond (and (= lib (:self aliases)) (contains? own nm)) nm
                  (= 'clojure.core lib) nil
                  :else (symbol (name lib) (name s))))))

(defn- body-refs
  "Every name a defn's body refers to, locals excluded.  The body is
  lowered and its binders renamed apart, so a local that shadows a fn is
  not a reference to it.  Code writ cannot lower is read as plain symbols."
  [params body own]
  (try
    (let [ast (binding [l/*locals* own]
                (l/uniquify (l/lower (list* 'fn params body))))]
      (keep #(when (and (map? %) (= :ref (:op %))) (:name %))
            (tree-seq coll? #(if (map? %) (vals %) (seq %)) ast)))
    (catch Throwable _
      (let [locals (set (mapcat l/binding-names params))]
        (remove locals (filter symbol? (tree-seq coll? seq body)))))))

(defn- graph-of
  "{f #{callee}} for each defn and defmacro in `forms`, in the terms of
  `callee`.  A macro calls what it calls as it expands and what its
  expansion names, so an effect shell's receive or with-x macro can be
  held to the layers it must go through."
  [forms]
  (let [nsf (first (filter #(head? % "ns") forms))
        names (assoc-in (ns-names nsf) [:aliases :self] (second nsf))
        defns (keep #(when (or (ck/defn-form? %) (head? % "defmacro")) (defn-parts %)) forms)
        own (set (map :name defns))]
    (into {} (for [{nm :name params :params body :body head :head} defns
                   :let [arities (cond (vector? params) [[params body]]
                                       (seq? params) (for [a (cons params body)
                                                           :when (and (seq? a) (vector? (first a)))]
                                                       [(first a) (rest a)]))]
                   :when (seq arities)]
               ;; a multi-arity fn calls whatever any of its arities calls;
               ;; one arity delegating to another is self-reference, left out
               [nm (disj (into (into #{} (comp (mapcat (fn [[ps b]] (body-refs ps b own)))
                                               (keep #(callee % own names)))
                                     arities)
                               ;; what a macro's expansion names: syntax-quote
                               ;; qualifies it, so it reads as quoted symbols
                               (when (= "defmacro" (name head))
                                 (keep #(when (and (symbol? %) (namespace %)
                                                   (not= "clojure.core" (namespace %)))
                                          (callee % own names))
                                       (tree-seq coll? seq body))))
                         nm)]))))

(defn- home
  "Where a `calls` or `flow` form's fn lives: [its namespace, its simple
  name].  A simple name is the target's."
  [target f]
  (if (namespace f) [(symbol (namespace f)) (symbol (name f))] [target f]))

(defn- reach-path
  "The shortest chain of calls from `f` to `g` in `graph`, through the
  namespace's own fns, as [f ... g]; nil when `f` never reaches `g`."
  [graph f g]
  (loop [frontier [[f]], seen #{f}]
    (when (seq frontier)
      (let [nexts (for [path frontier, h (get graph (peek path)) :when (not (contains? seen h))]
                    (conj path h))]
        (or (first (filter #(= g (peek %)) nexts))
            (recur (vec (filter #(contains? graph (peek %)) nexts))
                   (into seen (map peek nexts))))))))

(defn- ns-context
  "The names a namespace's source brings in, and its defns by name."
  [forms]
  (let [nsf (first (filter #(head? % "ns") forms))
        defns (keep #(when (ck/defn-form? %) (defn-parts %)) forms)]
    {:names (assoc-in (ns-names nsf) [:aliases :self] (second nsf))
     :defns (into {} (map (juxt :name identity)) defns)
     :own (set (map :name defns))}))

(defn- dataflow
  "Where each value in a fn comes from.  `ast` is the fn, lowered and
  uniquified.  A source is [:param i], the fn's i-th parameter, or
  [:call g], what a call to g returns.  Returns {:calls [{:g g :args
  [sources ...]}] :result sources}: each call the fn makes to a named fn,
  with the sources of each argument, and the sources of its result.
  A branch's test flows into its value.  A lambda passed to a fn is given
  that call's other arguments, and so is a fn passed by name."
  [ast self own names]
  (let [calls (atom #{})
        un (fn [xs] (reduce into #{} xs))
        named (fn [a] (when (= :ref (:op a)) (callee (:name a) own names)))]
    (letfn [(src [a env sink]
              (case (:op a)
                :ref (or (get env (:name a))
                         (when-let [g (named a)] (when (not= g self) #{[:call g]}))
                         #{})
                :lit #{}
                :if (un [(src (:test a) env sink) (src (:then a) env sink) (src (:else a) env sink)])
                :do (src (:ret a) env sink)
                :let (src (:body a)
                          (reduce (fn [e [b init]]
                                    (let [v (src init e sink)]
                                      (reduce #(assoc %1 %2 v) e (l/binding-names b))))
                                  env (:bindings a))
                          sink)
                :loop (frame (map (comp first) (:bindings a))
                             (mapv #(src (second %) env sink) (:bindings a))
                             (:body a) env)
                :recur (do (swap! sink conj (mapv #(src % env sink) (:args a))) #{})
                :fn (lambda a env #{})
                :case (un (concat [(src (:scrut a) env sink)]
                                  (map #(src (:body %) env sink) (:clauses a))
                                  (when (:default a) [(src (:default a) env sink)])))
                (:vec :set) (un (map #(src % env sink) (:items a)))
                :map (un (map #(src % env sink) (concat (:keys a) (:vals a))))
                :invoke (invoke a env sink)
                #{}))
            ;; a loop, or the fn itself: its binders take their inits and
            ;; whatever each recur passes, until nothing new arrives
            (frame [names inits body env]
              (loop [ins inits, n 0]
                (let [sink (atom [])
                      v (src body (merge env (zipmap names ins)) sink)
                      ins2 (reduce (fn [acc args] (mapv into acc (concat args (repeat #{}))))
                                   ins @sink)]
                  (if (or (= ins2 ins) (< 8 n)) v (recur ins2 (inc n))))))
            (lambda [a env given]
              (let [sink (atom [])]
                (src (:body a) (merge env (zipmap (:params a) (repeat given))) sink)))
            (invoke [a env sink]
              (let [fa (:fn a), args (:args a)
                    g (named fa)
                    plain (remove #(or (= :fn (:op %)) (named %)) args)
                    given (un (map #(src % env sink) plain))
                    arg-src (fn [x] (cond (= :fn (:op x)) (lambda x env given)
                                          :else (src x env sink)))]
                (cond
                  (= :fn (:op fa))
                  (let [s (atom [])]
                    (src (:body fa) (merge env (zipmap (:params fa) (map #(src % env sink) args))) s))

                  (= g self)
                  (do (swap! sink conj (mapv #(src % env sink) args))
                      (un (map #(src % env sink) args)))

                  :else
                  (let [srcs (mapv arg-src args)]
                    ;; a fn passed by name is called on the other arguments
                    (doseq [x args :let [h (named x)] :when (and h (not= h self))]
                      (swap! calls conj {:g h :args [given]}))
                    (when g (swap! calls conj {:g g :args srcs}))
                    (un (concat srcs [(src fa env sink)]
                                (when g [#{[:call g]}])))))))]
      (let [ps (:params ast)
            v (frame ps (mapv (fn [i] #{[:param i]}) (range (count ps))) (:body ast) {})]
        {:calls (vec @calls) :result v}))))

(defn- flow-facts*
  [ctx f]
  (when-let [{params :params body :body} (get (:defns ctx) f)]
    (let [ast (binding [l/*locals* (:own ctx)]
                (l/uniquify (l/lower (list* 'fn params body))))]
      (assoc (dataflow ast f (:own ctx) (:names ctx)) :arity (count params)))))

(defn flow-facts
  "How data moves through fn `f` of namespace `ns-sym`, read from source:
  {:calls [{:g g :args [sources ...]}] :result sources :arity n}.  A
  source is [:param i] or [:call g].  Nothing is checked."
  [ns-sym f]
  (flow-facts* (ns-context (book/read-forms (source-url ns-sym))) f))

(defn- flow-link-error
  "What is wrong with link a -> b of a flow chain of fn f, by its facts,
  where pos gives each parameter's position; nil when nothing is."
  [f facts pos a b]
  (let [t (if (contains? pos a) [:param (pos a)] [:call a])
        from (str "`" a "`")]
    (cond
      (= :result b)
      (when-not (contains? (:result facts) t)
        (str "what `" f "` returns does not come from " from))

      (not-any? #(= b (:g %)) (:calls facts))
      (str "`" f "` never calls `" b "`")

      (not-any? #(and (= b (:g %)) (some (fn [x] (contains? x t)) (:args %)))
                (:calls facts))
      (str "`" b "` is never given anything that comes from " from))))

(defn- flow-shape-errors
  "The names in a flow of f that are neither its parameters ps nor fns of
  target, and a parameter count f does not take."
  [f target ps facts unknown]
  (concat
    (for [l unknown]
      (str "the flow of `" f "` names `" l "`, which is neither a parameter of `" f
           "` nor a fn of " target))
    (when (not= (count ps) (:arity facts))
      [(str "the flow of `" f "` names " (count ps) " parameter(s), but `" f "` takes "
            (:arity facts))])))

(defn- flow-form-errors
  "What is wrong with a `flow` of fn f, whose facts were read from
  target's source: an fn it cannot find or read, names it does not know,
  or a link of a chain the data does not follow."
  [{:keys [f target ps chains facts unknown]}]
  (cond
    (nil? facts)
    [(str "the spec gives `" f "` a flow, but " target " defines no fn `" f "`")]

    (:unreadable facts)
    [(str "writ cannot follow the data through `" f "`: " (:unreadable facts))]

    (or (seq unknown) (not= (count ps) (:arity facts)))
    (flow-shape-errors f target ps facts unknown)

    :else
    (let [pos (zipmap ps (range))]
      (distinct
        (for [c chains, [a b] (partition 2 1 c)
              err [(flow-link-error f facts pos a b)]
              :when err]
          err)))))

(defn- check-flows
  "Each `flow` form against the source of the namespace its fn is in."
  [{:keys [target flows]} forms forms-of]
  (vec (for [[qf ps chains] flows]
           (let [[hns f] (home target qf)
                 ctx (ns-context (if (= hns target) forms (forms-of hns)))
                 facts (try (flow-facts* ctx f)
                            (catch Throwable ex {:unreadable (or (ex-message ex) (str ex))}))
                 pos (zipmap ps (range))
                 show #(if (= :result %) "result" (str %))
                 unknown (distinct (for [c chains, l c
                                         :when (and (symbol? l) (not (contains? pos l))
                                                    (nil? (namespace l)) (not (contains? (:own ctx) l)))]
                                     l))
                 errors (flow-form-errors {:f f :target hns :ps ps :chains chains
                                           :facts facts :unknown unknown})]
             (cond-> {:fn qf :chains (mapv #(str/join " -> " (map show %)) chains)
                      :status (if (seq errors) :failed :ok)}
               (seq errors) (assoc :errors (vec errors)))))))

(defn call-graph
  "The call graph of a namespace, read from its source: {f #{g ...}} for
  each of its defns and macros.  The namespace is loaded only so that
  ::alias/k keywords read as they compile; nothing of it is run.  A callee is one of its own fns
  by simple name, or a fn of another namespace, qualified in full.
  clojure.core, host members and self-recursion are left out.  Effect
  code is read too; nothing here is checked."
  [ns-sym]
  (graph-of (book/read-forms (source-url ns-sym))))

(defn- reachable-fns
  "nm and the fns of ns-sym its code reaches, by simple name."
  [ns-sym nm]
  (let [g (try (call-graph ns-sym) (catch Throwable _ {}))]
    (loop [todo [nm] seen #{}]
      (if-let [x (first todo)]
        (if (contains? seen x)
          (recur (rest todo) seen)
          (recur (concat (rest todo) (filter #(nil? (namespace %)) (get g x))) (conj seen x)))
        seen))))

(defn- qualified-graph
  "Call graph `local` of namespace n, every fn by its qualified name."
  [n local]
  (let [q (fn [x] (if (namespace x) x (symbol (str n) (str x))))]
    (into {} (for [[f cs] local] [(q f) (set (map q cs))]))))

(defn- called-libs
  "The namespaces call graph `local` calls into that are not in seen,
  leaving out clojure.* and jolt.*."
  [local seen]
  (distinct (for [cs (vals local), c cs
                  :let [lib (some-> (namespace c) symbol)]
                  :when (and lib (not (re-find #"^(clojure|jolt)\." (str lib)))
                             (not (contains? seen lib)))]
              lib)))

(defn- lib-forms
  "[lib forms] for each of libs whose source forms-of can read."
  [forms-of libs]
  (keep (fn [lib] (when-let [fs (try (forms-of lib) (catch Throwable _ nil))] [lib fs])) libs))

(defn- wide-graph
  "The call graph across the project namespaces reachable from ns-sym,
  every fn by its qualified name, so a reach can go from a shell through
  the core it calls into the helpers that core calls.  clojure.* and
  jolt.* are left out, as is a namespace whose source cannot be read."
  [ns-sym forms forms-of]
  (loop [todo [[ns-sym forms]], seen #{}, g {}]
    (if-let [[n fs] (first todo)]
      (if (contains? seen n)
        (recur (rest todo) seen g)
        (let [local (graph-of fs)
              more (lib-forms forms-of (called-libs local seen))]
          (recur (concat (rest todo) more) (conj seen n) (into g (qualified-graph n local)))))
      g)))

(defn- calls-reach-result
  "A `calls` form of reach, {:through [...] :not [...]}, against the
  graph across namespaces wide: every :through reached from qf's fn f
  in namespace hns, and no :not."
  [qf gs hns f wide]
  (let [q (fn [x] (if (namespace x) x (symbol (str hns) (str x))))
        ;; a path names the shell's own fns simply, as the spec does
        plain (fn [x] (if (= (namespace x) (str hns)) (symbol (name x)) x))
        reach (fn [g] (some->> (reach-path wide (q f) (q g)) (mapv plain)))
        missing (vec (remove reach (:through gs)))
        reached (vec (keep reach (:not gs)))]
    (if (and (empty? missing) (empty? reached))
      {:fn qf :calls gs :status :ok}
      {:fn qf :calls gs :status :failed :unreached missing :reached reached})))

(defn- calls-set-result
  "A `calls` form of a set against what fn qf calls: no more, no less."
  [qf gs actual]
  (let [declared (set gs)
        missing (vec (sort-by str (remove actual declared)))
        extra (vec (sort-by str (remove declared actual)))]
    (if (and (empty? missing) (empty? extra))
      {:fn qf :calls gs :status :ok}
      {:fn qf :calls gs :status :failed :missing missing :extra extra})))

(defn- check-calls
  "Each `calls` form against the call graph of the namespace its fn is in:
  the target's, read from `forms`, or another's, read by `forms-of`."
  [{:keys [target calls]} forms forms-of]
  (vec (for [[qf gs] (sort-by (comp str first) calls)]
         (let [[hns f] (home target qf)
               ;; a fn of f's own namespace, however it is written, is the
               ;; graph's simple name
               own (fn [g] (if (= (namespace g) (str hns)) (symbol (name g)) g))
               gs (if (map? gs) (update-vals gs #(mapv own %)) (mapv own gs))
               graph (graph-of (if (= hns target) forms (forms-of hns)))
               actual (get graph f)
               names (if (map? gs) (apply concat (vals gs)) gs)
               unknown (first (filter #(and (nil? (namespace %)) (not (contains? graph %))) names))]
           (cond
             (nil? actual)
             {:fn qf :calls gs :status :failed
              :error (str "the spec gives `" qf "` a call set, but " hns " defines no fn `" f "`")}

             unknown
             {:fn qf :calls gs :status :failed
              :error (str "the spec says `" qf "` calls `" unknown "`, but " hns
                          " defines no fn `" unknown "`")}

             (map? gs)
             ;; reach is read across namespaces: a shell reaches a helper
             ;; through the core it calls
             (calls-reach-result qf gs hns f
                                 (wide-graph hns (if (= hns target) forms (forms-of hns)) forms-of))

             :else
             (calls-set-result qf gs actual))))))

;; --- machines ----------------------------------------------------------------------

(defn- enum-values
  "Every value of type `t`, when it has only field-less constructors (or
  is Bool), in declaration order; nil otherwise."
  [t data]
  (cond
    (= 'Bool t) [true false]
    (symbol? t)
    (when-let [f (first (filter #(= t (second %)) data))]
      (let [ctors (remove vector? (drop 2 f))]
        (when (every? symbol? ctors)
          (mapv (fn [c] [(keyword (name c))]) ctors))))
    :else nil))

(defn- table-edges
  "[from event to] for each transition the table lists."
  [transitions]
  (for [[s evs] transitions, [ev t] evs] [s ev t]))

(defn- find-path
  "The shortest path of edges from `from` to `to`, never passing through
  `avoid`, as [[s ev t] ...]; nil when there is none.  A path has at least
  one edge."
  [edges from to avoid]
  (loop [frontier (mapv (fn [e] [e]) (filter #(= from (first %)) edges))
         seen #{from}]
    (when (seq frontier)
      (let [done (first (filter #(= to (nth (peek %) 2)) frontier))]
        (or done
            (let [nexts (for [path frontier
                              :let [t (nth (peek path) 2)]
                              :when (and (not (contains? seen t)) (not= t avoid))
                              e edges :when (= t (first e))]
                          (conj path e))]
              (recur (vec nexts) (into seen (map #(nth (peek %) 2) frontier)))))))))

(defn- reachable [edges from]
  (loop [todo (conj clojure.lang.PersistentQueue/EMPTY from), seen #{from}]
    (if-let [s (peek todo)]
      (let [ts (remove seen (map #(nth % 2) (filter #(= s (first %)) edges)))]
        (recur (into (pop todo) ts) (into seen ts)))
      seen)))

(defn- find-cycle
  "The first loop a depth-first walk from `from` runs into, as the path
  around it, [a b a]; nil when every walk ends."
  [edges from]
  (let [succ (reduce (fn [m [a _ b]] (update m a (fnil conj []) b)) {} edges)]
    (letfn [(walk [s path on done]
              (reduce (fn [done t]
                        (cond
                          (:cycle done) done
                          (contains? on t) {:cycle (conj (subvec path (first (keep-indexed #(when (= t %2) %1) path))) t)}
                          (contains? done t) done
                          :else (walk t (conj path t) (conj on t) done)))
                      (conj done s)
                      (get succ s)))]
      (:cycle (walk from [from] #{from} #{})))))

(defn- no-final-error
  "From s no final state can be reached, with the loop that keeps it
  there when there is one."
  [edges s]
  (str "from " (pr-str s) " no final state can be reached"
       (when-let [c (find-cycle edges s)]
         (str ": it loops " (str/join " -> " (map pr-str c))))))

(defn- show-path [path]
  (apply str (pr-str (first (first path)))
         (for [[_ ev t] path] (str " -" (pr-str ev) "-> " (pr-str t)))))

(defn- machine-domain
  "[states events] a machine's step is checked over."
  [[_ {:keys [step start transitions final states events]}] {:keys [anns data]}]
  (let [sig (get anns step)
        listed (distinct (concat [start] (keys transitions)
                                 (mapcat vals (vals transitions)) final))]
    [(vec (or states (enum-values (first (:params sig)) data) listed))
     (vec (or events (enum-values (second (:params sig)) data)
              (distinct (mapcat keys (vals transitions)))))]))

(defn- machine-prop
  "The machine's table as one closed proposition, so the adequacy check
  holds each stand-in for the step fn to it as it does to the laws."
  [[_ {:keys [step transitions]} :as m] e]
  (let [[states events] (machine-domain m e)]
    (cons 'and (for [s states, ev events]
                 (list '= (list step (list 'quote s) (list 'quote ev))
                       (list 'quote (get-in transitions [s ev] s)))))))

(defn- machine-mismatches
  "Each state and event where step fn f disagrees with the table: what
  the table wants, what f gives, and whether the table lists it."
  [f transitions states events]
  (vec (for [s states, ev events
             :let [listed? (contains? (get transitions s) ev)
                   want (get-in transitions [s ev] s)
                   got (try (f s ev) (catch Throwable t {:threw (ex-message t)}))]
             :when (not= want got)]
         (cond-> {:state s :event ev :expected want :actual got}
           (not listed?) (assoc :unlisted true)))))

(defn- machine-rule-errors
  "The table against the machine's own constraints: every state reached
  from the start, a final state from each, :never and :before."
  [{:keys [start transitions final never before]} states]
  (let [edges (table-edges transitions)
        from-start (reachable edges start)]
    (vec (concat
           (for [s states :when (not (contains? from-start s))]
             (str (pr-str s) " cannot be reached from the start " (pr-str start)))
           (when (seq final)
             (for [s states
                   :when (and (contains? from-start s)
                              (not-any? (reachable edges s) final))]
               (no-final-error edges s)))
           (for [[a b] never
                 :let [p (find-path edges a b nil)]
                 :when p]
             (str (pr-str a) " must never lead to " (pr-str b) ", but it does: "
                  (show-path p)))
           (for [[a b] before
                 :let [p (when (not= start a) (find-path edges start b a))]
                 :when p]
             (str (pr-str b) " must be reached only through " (pr-str a) ", but "
                  (show-path p) " avoids it"))))))

(defn- show-mismatch
  "A mismatch of step fn `step` with the table, to read."
  [step {:keys [state event expected actual unlisted]}]
  (str "(" step " " (pr-str state) " " (pr-str event) ") is "
       (if (and (map? actual) (:threw actual))
         (str "a throw: " (:threw actual))
         (pr-str actual))
       ", but the table says " (pr-str expected)
       (when unlisted " (no transition listed: the state stays)")))

(defn- check-machine
  "Run the target's step fn over every state and event, against the table,
  then check the table against the machine's own constraints."
  [[nm {:keys [step transitions] :as spec} :as m] e target]
  (let [f (some-> (ns-resolve (the-ns target) step) deref)
        [states events] (machine-domain m e)
        mismatches (machine-mismatches f transitions states events)
        errors (machine-rule-errors spec states)
        base {:machine nm :step step :states (count states) :events (count events)}]
    (if (and (empty? mismatches) (empty? errors))
      (assoc base :status :ok)
      (assoc base :status :failed
                  :mismatches (mapv #(dissoc % :unlisted) mismatches)
                  :shown (mapv #(show-mismatch step %) mismatches)
                  :errors errors))))

;; --- graphs -----------------------------------------------------------------------

(defn- graph-edges
  "Each edge of a graph as {:from :f :args :pos :key :tos}: the types of the
  arguments beside the state, the state's position among the fn's
  parameters (where `_` marks it, else first), the edge's key as written,
  and its targets in the order the graph lists its states."
  [[_ m]]
  ;; a step of several cases, [{:when ... :to ...} ...], is an edge per
  ;; case, each knowing every case's guard and targets
  (for [[from es] (:edges m), [[f & args :as k] v0] es
        [i v] (if (vector? v0) (map-indexed vector v0) [[nil v0]])
        :let [tos (if (map? v) (:to v) v)
              in-order #(filterv (set %) (keys (:states m)))]]
    (cond-> {:from from :f f :args (vec (remove #{'_} args)) :key k
             :pos (or (first (keep-indexed #(when (= '_ %2) %1) args)) 0)
             :tos (in-order tos)}
      (and (map? v) (:when v)) (assoc :guard (:when v) :else (or (:else v) :keep)
                                      :by (:by v) :own-when (:own-when v))
      (and (map? v) (:changes v)) (assoc :changes (:changes v))
      i (assoc :case (inc i)
               :cases (mapv (fn [c] {:guard (:when c) :tos (in-order (:to c))}) v0)))))

(defn- insert-at [v i x] (vec (concat (take i v) [x] (drop i v))))

(defn- fixed-arg?
  "An edge argument written 'name: not a type to generate, but the spec's
  own value of that name, passed as is -- how an edge gives a fn a fn
  argument, a comparator or a guard, which cannot be generated."
  [a]
  (and (seq? a) (= 'quote (first a)) (symbol? (second a))))

(def ^:private subst-var
  "`form` with free occurrences of symbol `x` replaced by `e`."
  l/subst-var)

(defn- arg-var
  "A law's name for argument i, of type t: the type's name in lower case,
  unless that is taken or a clojure.core fn a law may call (`keyword`,
  `int`)."
  [t i taken]
  (let [base (if (symbol? t) (str/lower-case (name t)) (str "arg" i))
        v (symbol base)]
    (if (or (contains? taken v) (contains? (ns-publics 'clojure.core) v)) (symbol (str base i)) v)))

(defn- invariants-of
  "The predicates the spec's invariants give state `s` of graph `g`, each
  as [binder pred]."
  [invs g s]
  (for [[g' s' [b] pred] invs :when (and (= g g') (= s s'))] [b pred]))

(defn- guard-of
  "An edge's guard, (fn [state arg ...] test), as its test of the call's
  own arguments: each parameter replaced, all at once, by what the call
  passes in its place."
  [[_ ps body] call-args]
  (let [tmp (vec (for [i (range (count ps))] (symbol (str "guard%" i))))
        body (reduce (fn [b [p t]] (subst-var b p t)) body (map vector ps tmp))]
    (reduce (fn [b [t a]] (subst-var b t a)) body (map vector tmp call-args))))

(defn- guard-clauses
  "The clauses of a guard's test: the parts of a top-level `and`, or
  nothing when there is only one."
  [test]
  (when (and (seq? test) (= 'and (first test)) (< 2 (count test)))
    (vec (rest test))))

(defn- obligation-edges
  "The edges of graph g a law is written for.  A [first] edge out of a
  tuple state takes nothing a law can judge: it is read through the
  edges into that state instead, each landing its projection where the
  [first] edge leads."
  [g]
  (let [es (graph-edges g)
        outs (group-by :from (filter #(contains? projections (:f %)) es))]
    (mapcat (fn [e]
              (if (contains? projections (:f e))
                []
                (cons e (for [p (:tos e), pe (get outs p)]
                          (-> e
                              (assoc :tos (:tos pe) :wrap (:f pe))
                              (dissoc :changes :case :cases :else))))))
            es)))

(defn- says-more?
  "Does refinement r say more than its base?  A refinement that only
  names its base, (refine Member [m {...}] true), says no more than the
  base does: an edge into it is data flow."
  [refs r]
  (and r (or (not (true? (:pred r)))
             (let [b (plain (:base r))] (and (symbol? b) (says-more? refs (get refs b)))))))

(defn- edge-landing
  "Edge e of graph [gname m], with what its laws need of its states:
  :ty and :ref-of of a state, :inv? when it has invariants, whether every
  target is :refined?, whether the edge is a :landing? a law checks, and
  its :model-step."
  [[gname m] refs invs e]
  (let [ty #(get (:states m) %)
        ref-of #(let [t (plain (ty %))] (when (symbol? t) (let [r (get refs t)] (when (says-more? refs r) r))))
        refined? (every? ref-of (:tos e))
        ;; a landing in a state with invariants is checked even
        ;; when the state is a plain type, since edges out of it
        ;; assume them
        inv? #(seq (invariants-of invs gname %))]
    (assoc e :gname gname :m m :invs invs :ty ty :ref-of ref-of :inv? inv?
           :refined? refined?
           :landing? (or refined? (some inv? (:tos e)))
           :model-step (get-in m [:model :steps (:f e)]))))

(defn- edge-call
  "The edge's law variables: :v for the state and :avs for its
  arguments, their :binders, and :call, the edge's fn on :call-args."
  [{:keys [from f args pos wrap ty ref-of] :as c}]
  (let [v (or (:var (ref-of from)) 's)
        avs (reduce (fn [acc [i t]]
                      (conj acc (if (fixed-arg? t) (second t) (arg-var t i (set (conj acc v))))))
                    [] (map-indexed vector args))
        binders (vec (concat [v (ty from)]
                             (mapcat (fn [a t] (when-not (fixed-arg? t) [a t])) avs args)))
        call-args (insert-at avs pos v)]
    (assoc c :v v :avs avs :binders binders :call-args call-args
           :call (cond->> (apply list f call-args) wrap (list wrap)))))

(defn- edge-landings
  "Each target's predicate, of the edge's call: :in, and :in-held with
  the target's invariants; :held-of, the targets that have some; and
  :lands, of a set of targets."
  [{:keys [gname invs tos call ref-of] :as c}]
  (let [;; each target's predicate, of the call itself: the law
        ;; reads as the spec would write it, (ascending? (isort xs)),
        ;; the shape the prover takes apart
        in (fn [t] (if-let [r (ref-of t)]
                     (if-let [d (:spec-ns r)]
                       (list (symbol (str d) (str (:pred-name r))) call)
                       (subst-var (:pred r) (:var r) call))
                     true))
        ;; a landing in t holds t's invariants: (and (Hot? ..) (even? ..))
        in-held (fn [t]
                  (let [ps (for [[b pred] (invariants-of invs gname t)] (subst-var pred b call))]
                    (if (seq ps) (list* 'and (in t) ps) (in t))))]
    (assoc c :in in :in-held in-held
           :held-of (filterv #(seq (invariants-of invs gname %)) tos)
           :lands (fn [ts] (if (next ts) (cons 'or (map in-held ts)) (in-held (first ts)))))))

(defn- edge-pre
  "What the edge's laws hold under: :test, its guard of the call; :held,
  the invariants of the state it leaves and what its fn requires; :pre,
  both; and :under, a law put under :pre."
  [{:keys [gname m invs from f v guard call-args] :as c} contracts]
  (let [test (when guard (guard-of guard call-args))
        ;; the invariants of the state the step leaves hold of it:
        ;; a step keeps an invariant when it holds before it, and
        ;; the start holds each, so every run holds them
        ;; a [state value] start is checked against them; a
        ;; start named by its state alone may be any value of it,
        ;; and a graph with no start any value of any state
        start (:start m)
        entered? (or (vector? start) (and (keyword? start) (not= from start)))
        held (let [hs (for [[b pred] (invariants-of invs gname from)] (subst-var pred b v))]
               (when (and entered? (seq hs)) (if (next hs) (cons 'and hs) (first hs))))
        ;; a step whose fn requires something is only ever taken
        ;; where it holds: each law of the step is under it
        rq (when-let [r (get-in contracts [f :requires])] (guard-of r call-args))
        held (cond (and held rq) (list 'and held rq) rq rq :else held)
        pre (cond (and held test) (list 'and held test) held held :else test)]
    (assoc c :test test :held held :pre pre
           :under (fn [p] (if pre (list '=> pre p) p)))))

(defn- edge-law-names
  "The edge's names: :step-name, :edge with its case, and :sfx; and
  :off-proof, which marks a law of a step the graph says is :tested."
  [{:keys [gname m from f wrap case] :as c}]
  (let [step-name (str gname ":" (name from) ":" f (when wrap (str "." wrap)))
        ;; every edge out of a state, or one step of it, [state fn]
        tested (or (get-in m [:tested [from f]]) (get-in m [:tested from]))]
    (assoc c :step-name step-name
           :edge (str step-name (when case (str "#" case)))
           :sfx (when case (str "#" case))
           :off-proof #(cond-> % tested (assoc :opts {:require :tested :because tested})))))

(defn- edge-landing-laws
  "A landing edge's law that it lands in its targets, and, when they are
  refinements, one per target that the step is taken."
  [{:keys [gname m from f tos landing? refined? binders under lands in pre test held-of
           edge sfx off-proof]}]
  (when landing?
    (cons (off-proof
            {:name (symbol edge) :oid (str "edge." gname "." (name from) "." f sfx)
             :prop (list 'forall binders (under (lands tos)))
             :explain (str "a " f " from " (name from)
                           (when test " that passes its guard")
                           " must land in " (str/join " or " (map name tos))
                           (when (seq held-of)
                             (str ", holding the invariant of "
                                  (str/join " and " (map #(str ":" (name %)) held-of)))))
             :graph gname
             :total true})
          (for [t (when refined? tos)]
            (cond-> {:name (symbol (str edge "->" (name t)))
                     :oid (str "step." gname "." (name from) "." f "." (name t))
                     :prop (list 'exists binders (if pre (list 'and pre (in t)) (in t)))
                     :explain (str "the graph says a " f " can take " (name from) " to "
                                   (name t) ", but no generated " (name from) " does")
                     :step-of gname}
              (get-in m [:witnesses [from t]])
              (assoc :witness (get-in m [:witnesses [from t]])))))))

(defn- edge-frame-laws
  "A frame: the keys the step may change, and every other key, named by
  the record or not, as it was."
  [{:keys [gname from f changes avs binders under call v edge sfx off-proof]}]
  (when (seq changes)
    (let [;; (arg i), the step's i-th argument after the state
          at (fn [x] (if (and (seq? x) (= 'arg (first x))) (nth avs (dec (second x))) x))
          paths (mapv #(if (vector? %) (mapv at %) %) changes)]
      [(off-proof
         {:name (symbol (str edge ":frame"))
          :oid (str "frame." gname "." (name from) "." f sfx)
          :prop (list 'forall binders
                      (under (if (every? keyword? paths)
                               (list '= (list* 'dissoc call paths) (list* 'dissoc v paths))
                               (list '= (list 'writ.spec/without call paths)
                                     (list 'writ.spec/without v paths)))))
          :explain (str "a " f " from " (name from) " may change only "
                        (str/join ", " (map pr-str changes))
                        ", and must keep everything else as it was")
          :graph gname})])))

(defn- edge-model-laws
  "The step does to the model what the model's own step does."
  [{:keys [gname m from f model-step avs binders under call v edge sfx off-proof]}]
  (when model-step
    (let [view (get-in m [:model :view])]
      [(off-proof
         {:name (symbol (str edge ":model"))
          :oid (str "model." gname "." (name from) "." f sfx)
          :prop (list 'forall binders
                      (under (list '= (list view call) (list* model-step (list view v) avs))))
          :explain (str "a " f " from " (name from) " must do to its " view " what "
                        model-step " does")
          :graph gname})])))

(defn- edge-case-laws
  "A step of cases: once, that where no case holds it is refused, and
  that no two cases hold at once."
  [{:keys [gname from f case cases call-args binders call v held step-name off-proof]}]
  (when (= 1 case)
    (let [tests (mapv #(guard-of (:guard %) call-args) cases)
          pairs (for [i (range (count tests)) j (range (inc i) (count tests))] [i j])]
      (cons (off-proof
              {:name (symbol (str step-name ":refused"))
               :oid (str "refused." gname "." (name from) "." f)
               ;; some case holds, or the state is kept: an
               ;; implication from "no case holds" starves
               ;; when the cases cover every input
               :prop (list 'forall binders
                           (let [p (list 'or (cons 'or tests) (list '= call v))]
                             (if held (list '=> held p) p)))
               :explain (str "when none of its cases holds, a " f " from " (name from)
                             " must leave it as it was")
               :graph gname
               :total true})
            (for [[i j] pairs]
              {:name (symbol (str step-name ":cases" (when (next pairs) (str "." (inc i) "." (inc j)))))
               :oid (str "cases." gname "." (name from) "." f "." (inc i) "." (inc j))
               :prop (list 'forall binders
                           (let [p (list 'not (list 'and (nth tests i) (nth tests j)))]
                             (if held (list '=> held p) p)))
               :explain (str "cases " (inc i) " and " (inc j) " of " f " from " (name from)
                             " both hold: a step is in one case at most, or which it takes is"
                             " left to the code")
               ;; about the spec's guards, not the code
               :graph gname :guard-law true})))))

(defn- edge-refused-laws
  "A guarded edge's law that where its guard fails the state is kept or
  lands in the :else state."
  [{:keys [gname from f else by own-when case binders held test call v in-held ref-of inv?
           edge off-proof]}]
  (when (and (nil? case) (or (= :keep else) (ref-of else) (inv? else)))
    [(off-proof
       {:name (symbol (str edge ":refused"))
        :oid (str "refused." gname "." (name from) "." f)
        :prop (list 'forall binders
                    (list '=> (if held (list 'and held (list 'not test)) (list 'not test))
                          (if (= :keep else) (list '= call v) (in-held else))))
        :explain (str (if by
                        (str "taken by anyone but " (str/join " or " (sort-by str by))
                             (when own-when ", or when its guard fails")
                             ",")
                        "when its guard fails,")
                      " a " f " from " (name from)
                      (if (= :keep else)
                        " must leave it as it was"
                        (str " must land in " (name else))))
        :graph gname
        :total true})]))

(defn- edge-guard-laws
  "A guarded edge's laws: the refusal, that some value passes the guard,
  and, for a test that is an `and`, one per clause that it fails while
  the others hold.  A projection's edge lands what its edge lands; the
  guard is that edge's, and said there."
  [{:keys [gname from f guard wrap binders test edge sfx] :as c}]
  (when (and guard (not wrap))
    (concat
      (edge-refused-laws c)
      [{:name (symbol (str edge ":when"))
        :oid (str "guard." gname "." (name from) "." f sfx)
        :prop (list 'exists binders test)
        :explain (str "the guard of " f " from " (name from) " never holds: no generated "
                      (name from) " and arguments pass it, so the step can never be taken")
        :step-of gname :guard-law true}]
      (let [cs (guard-clauses test)]
        (for [[i c] (map-indexed vector cs)]
          {:name (symbol (str edge ":when." (inc i)))
           :oid (str "guard." gname "." (name from) "." f sfx "." (inc i))
           :prop (list 'exists binders
                       (list* 'and (list 'not c) (concat (take i cs) (drop (inc i) cs))))
           :explain (str "clause " (pr-str (nth (guard-clauses (nth guard 2)) i))
                         " of the guard of " f " from " (name from)
                         " never fails on its own: whenever the other clauses hold,"
                         " so does it, and it rules out nothing they do not")
           :step-of gname :guard-law true})))))

(defn- graph-obligations
  "Laws for each edge whose targets are refinements.  One says every value
  of its state goes, by the edge's fn, to a value of one of its targets,
  holding every invariant of the state it lands in.  One per target says
  the step is taken: some value of the state, and some arguments, land
  there.  Without those the graph only bounds the code, and code that
  never leaves its state keeps every bound.  An edge into plain types
  needs no law; the signatures and the static check keep it.

  A guarded edge, {:to #{...} :when (fn [state arg ...] test) :else s},
  is taken only when its test holds: the landing law and each step are
  under the test.  Where it fails the step is refused, and a law says so:
  the state is left as it was (:else :keep, the default) or lands in the
  :else state.  One more law says some value passes the guard, and, for a
  test that is an `and`, one per clause says it fails while the others
  hold, so each clause rules out something of its own."
  ([g refs invs] (graph-obligations g refs invs nil))
  ([g refs invs contracts]
   (vec (for [e (obligation-edges g)
              :let [c (edge-landing g refs invs e)]
              :when (or (:landing? c) (:guard c) (seq (:changes c)) (:model-step c))
              :let [c (-> c edge-call edge-landings (edge-pre contracts) edge-law-names)]
              law (concat (edge-landing-laws c)
                          (edge-frame-laws c)
                          (edge-model-laws c)
                          (edge-case-laws c)
                          (edge-guard-laws c))]
          law))))

(defn- ensures-laws
  "A law per ann with :ensures, `f:ensures`: on arguments of f's parameter
  types that meet its :requires, what f returns meets :ensures."
  [e]
  (vec (for [[f {:keys [requires ensures]}] (sort-by (comp str key) (:contracts e))
             :when ensures
             :let [{:keys [params]} (get (:anns e) f)
                   ;; the contract's own names for the arguments, as it wrote them
                   avs (let [own (vec (butlast (second ensures)))]
                         (if (and (every? symbol? own) (apply distinct? nil own)
                                  (not-any? #{'_ '&} own) (= (count own) (count params)))
                           own
                           (reduce (fn [acc [i t]] (conj acc (arg-var t i (set acc)))) [] (map-indexed vector params))))
                   call (apply list f avs)
                   post (guard-of ensures (conj avs call))
                   pre (when requires (guard-of requires avs))]]
         {:name (symbol (str f ":ensures"))
          :oid (str "ensures." f)
          :prop (list 'forall (vec (interleave avs params)) (if pre (list '=> pre post) post))
          :explain (str "what `" f "` returns must meet its :ensures, " (pr-str (nth ensures 2)))})))

(defn- fits?
  "Does a value of type `a` fit where type `b` is expected?"
  [a b]
  (or (= a b) (and (= 'Nat a) (= 'Int b)) (= 'Any b)))

(defn- same-type-errors
  "States of one plain type: a value of one is a value of the other, so an
  edge between them checks the type and nothing else, and the names say
  more than the graph does."
  [[gname m] refs]
  (let [refined? #(let [t (plain %)] (and (symbol? t) (contains? refs t)))]
    (for [[t ss] (group-by val (:states m))
          :when (and (next ss) (not (refined? t)))
          :let [ss (map key ss)]]
      (str "graph `" gname "`: " (str/join " and " (map pr-str ss)) " are both " (pr-str t)
           ", so nothing tells them apart and a step between them checks only the type;"
           " make each a refinement that says what sets it apart"))))

(defn without
  "m with each of paths taken out: a key, or a path to an entry, which is
  left out of the map that holds it.  What a frame compares."
  [m paths]
  (reduce (fn [m p]
            (cond
              (keyword? p) (dissoc m p)
              (= 1 (count p)) (dissoc m (first p))
              (map? (get-in m (pop p))) (update-in m (pop p) dissoc (peek p))
              :else m))
          m paths))

(defn- frame-key-errors
  "Each :changes edge against its state: it needs a record, with every
  key the frame names."
  [[gname m :as g] base]
  (for [{:keys [from key changes]} (graph-edges g)
        :when (seq changes)
        :let [t (base (get (:states m) from))
              edge (str "graph `" gname "`: the edge " (pr-str from) " " (pr-str key))]
        err (if (kind/record-type? t)
              (for [c changes :let [k (if (vector? c) (first c) c)] :when (not (contains? t k))]
                (str edge ": :changes names " k ", which the record of " (pr-str from)
                     " does not have; name only its keys"))
              [(str edge ": :changes needs a record state, but " (pr-str from) " is a " (pr-str t)
                    "; a frame names the keys a step may change")])]
    err))

(defn- edge-fit-errors
  "A signed edge's targets, state and arguments against its fn's ann, whose
  params ps lead with the state's."
  [{:keys [refs base ty]} {:keys [from f args tos edge ps sig]}]
  (concat
    (let [refined? #(let [t (plain (ty %))] (and (symbol? t) (contains? refs t)))]
      (when (some refined? tos)
        (for [t tos :when (not (refined? t))]
          (str edge " lands in " (pr-str t) ", a plain " (pr-str (ty t))
               ", beside refined states, so every result is in it and the edge"
               " says nothing about where `" f "` goes; make " (pr-str t)
               " a refinement"))))
    (when-not (fits? (base (ty from)) (first ps))
      [(str edge " passes `" f "` a " (pr-str (base (ty from)))
            ", but its ann takes " (pr-str (first ps)))])
    (for [[a p] (map vector args (rest ps))
          :when (not (fixed-arg? a))
          :let [a (base a)]
          :when (not (fits? a p))]
      (str edge " passes `" f "` a " (pr-str a) ", but its ann takes " (pr-str p)))
    (for [t tos :when (not (fits? (base (:ret sig)) (base (ty t))))]
      (str edge " " (pr-str t) " expects a " (pr-str (base (ty t)))
           ", but `" f "` returns " (pr-str (base (:ret sig))) " by its ann"))))

(defn- edge-type-errors
  "One edge's fn against the types of its states: a projection of a
  Tuple state, or a fn with an ann that takes the state and returns the
  targets'."
  [{:keys [anns base ty] :as tc} {:keys [from f args pos key else] tos :tos}]
  (let [tos (cond-> tos (and else (not= :keep else) (not-any? #{else} tos)) (conj else))
        proj (get projections f)
        tup (let [t (base (ty from))] (when (and (seq? t) (= 'Tuple (first t))) (vec (rest t))))
        sig (if proj
              (when tup {:params [(base (ty from))] :ret (get tup (proj (count tup)))})
              (get anns f))
        edge (str "the edge " (pr-str from) " -" (pr-str key) "->")
        ps (let [ps (mapv base (:params sig))]
             (if (< pos (count ps))
               (into [(nth ps pos)] (concat (take pos ps) (drop (inc pos) ps)))
               ps))]
    (cond
      (and proj (nil? tup))
      [(str edge " takes `" f "` of " (pr-str from) ", which is a " (pr-str (ty from))
            ", not a Tuple")]
      proj
      (for [t tos :when (not (fits? (base (:ret sig)) (base (ty t))))]
        (str edge " " (pr-str t) " expects a " (pr-str (base (ty t))) ", but `" f "` of "
             (pr-str from) " gives a " (pr-str (base (:ret sig)))))
      (nil? sig) [(str edge " uses `" f "`, which has no ann")]
      (not= (count ps) (inc (count args)))
      [(str edge " calls `" f "` with " (inc (count args)) " argument(s), but its ann takes "
            (count ps))]
      :else
      (edge-fit-errors tc {:from from :f f :args args :tos tos :edge edge :ps ps :sig sig}))))

(defn- graph-flow-errors
  "Each edge's fn must take its state's type, and return its targets'."
  [[gname m :as g] anns refs]
  (let [base #(plain (erase % refs))
        ty #(get (:states m) %)
        tc {:anns anns :refs refs :base base :ty ty}]
    (vec (concat (same-type-errors g refs)
                 (frame-key-errors g base)
                 (for [e (graph-edges g)
                       err (edge-type-errors tc e)]
                   (str "graph `" gname "`: " err))))))

(defn- graph-reach-errors
  "States the start cannot reach, and states it reaches from which no
  :final state can be."
  [m edges start from-start]
  (concat
    (when start
      (for [s (keys (:states m)) :when (not (contains? from-start s))]
        (str (pr-str s) " cannot be reached from the start " (pr-str start))))
    (when (and start (seq (:final m)))
      (for [s (keys (:states m))
            :when (and (contains? from-start s) (not-any? (reachable edges s) (:final m)))]
        (no-final-error edges s)))))

(defn- graph-order-errors
  "The graph's :never and :before rules, each broken by a path."
  [m edges start]
  (concat
    (for [[a b] (:never m) :let [p (find-path edges a b nil)] :when p]
      (str (pr-str a) " must never lead to " (pr-str b) ", but it does: " (show-path p)))
    (for [[a b] (:before m)
          :let [p (when (and start (not= start a)) (find-path edges start b a))]
          :when p]
      (str (pr-str b) " must be reached only through " (pr-str a) ", but "
           (show-path p) " avoids it"))))

(defn- graph-dead-end-errors
  "States reached from the start that cannot be left and are not final."
  [m edges from-start]
  (let [finals (set (:final m))
        out (fn [s] (some #(= s (nth % 0)) edges))]
    (for [s (keys (:states m))
          :when (and (contains? from-start s) (not (finals s)) (not (out s)))]
      (str (pr-str s) " cannot be left and is not final"))))

(defn- graph-rule-errors
  "The graph's own rules, over its edges: reachability from :start, a
  :final state from every state reached, :never and :before."
  [[_ m :as g]]
  (let [edges (vec (for [{:keys [from key tos]} (graph-edges g), t tos]
                     [from key t]))
        st (:start m)
        start (if (vector? st) (first st) st)
        from-start (when start (reachable edges start))]
    (vec (concat
           (graph-reach-errors m edges start from-start)
           (graph-order-errors m edges start)
           (graph-dead-end-errors m edges from-start)))))

(defn- invariant-check
  "A fn of one value that returns the first invariant of state `s` it
  breaks, or nil when it holds them all.  A predicate that throws is
  broken."
  [invs g s spec-ns qualify-form]
  (let [fs (vec (for [[b pred] (invariants-of invs g s)]
                  [pred (binding [*ns* (the-ns spec-ns)]
                          (eval (list 'fn [b] (qualify-form pred))))]))]
    (fn [v]
      (some (fn [[pred f]] (when-not (try (f v) (catch Throwable _ false)) pred)) fs))))

(defn- graph-start-errors
  "A [state value] start: the value, run once, must be in its state and
  hold its invariants."
  [[gname m :as g] spec-ns tenv qualify-form invs]
  (let [st (:start m)]
    (when (vector? st)
      (let [[s expr] st
            expr (qualify-form expr)
            t (get (:states m) s)
            v (try {:ok (binding [*ns* (the-ns spec-ns)] (eval expr))}
                   (catch Throwable ex {:thrown (ex-message ex)}))]
        (cond
          (:thrown v) [(str "graph `" gname "`: the start " (pr-str expr) " throws: " (:thrown v))]
          (not (conforms? t (:ok v) tenv))
          [(str "graph `" gname "`: the start " (pr-str (:ok v)) " is not a " (pr-str t)
                ", the type of " (pr-str s))]
          :else
          (when-let [pred ((invariant-check invs gname s spec-ns qualify-form) (:ok v))]
            [(str "graph `" gname "`: the start " (pr-str (:ok v)) " breaks the invariant of "
                  (pr-str s) ": " (pr-str pred))]))))))

(def ^:private default-depth 20)

(def ^:private guard-draws
  "How many plain draws a run makes for a guarded step before it draws
  from the state's own integers; it makes twice as many of those."
  4)

(defn- run-draw-arg
  "One argument of type t for a run's step, drawn with seed sd: an edge's
  fixed value as is, else a generated value, quoted.  From draw
  guard-draws on, an integer is first sought in pool."
  [tenv pool t sd i]
  (if (fixed-arg? t)
    (second t)
    (list 'quote
          (let [g (type->gen t tenv)
                x (when (and (>= i guard-draws) (seq pool)
                             (contains? '#{Nat Int} (plain t)))
                    (gen/generate (gen/elements pool) 30 sd))]
            (if (and (some? x) (conforms? t x tenv)) x (gen/generate g 30 sd))))))

(defn- run-draw
  "Draw i of the arguments args of a step from state value v, at seed r:
  its pool is v's own integers and their neighbours."
  [tenv v args r i]
  (let [pool (vec (distinct (mapcat (fn [n] [n (inc n) (dec n)])
                                    (filter integer? (tree-seq coll? seq v)))))]
    (vec (map-indexed (fn [j t] (run-draw-arg tenv pool t (+ r j 1 (* 104729 i)) i))
                      args))))

(defn- run-eval
  "form, evaluated in the spec's namespace."
  [spec-ns form]
  (binding [*ns* (the-ns spec-ns)] (eval form)))

(defn- run-guard-holds?
  "Does guard hold of a call with call-args?  A guard that throws does not."
  [{:keys [spec-ns qualify-form]} guard call-args]
  (try (boolean (run-eval spec-ns (qualify-form (guard-of guard call-args))))
       (catch Throwable _ false)))

(defn- run-call-edge
  "Call edge e's fn on state value v with drawn arguments, at seed r:
  {:v result}, with :passes on a guarded edge and :case-tos on a step of
  cases, or {:thrown msg}.  A searching step looks for arguments its
  guard takes."
  [{:keys [spec-ns tenv qualify-form] :as rc} v {:keys [f args pos guard cases]} r search?]
  (let [call-args (fn [avs] (insert-at avs pos (list 'quote v)))
        passes? #(run-guard-holds? rc guard (call-args %))
        ;; every other step takes its first draw, so a
        ;; run still meets the guard's refusals
        avs (if (and guard (or search? (odd? r)))
              (let [tries (map #(run-draw tenv v args r %) (range (* 3 guard-draws)))]
                (or (first (filter passes? tries)) (first tries)))
              (run-draw tenv v args r 0))
        call (qualify-form (apply list f (call-args avs)))]
    (try (cond-> {:v (run-eval spec-ns call)}
           guard (assoc :passes (passes? avs))
           ;; a step of cases: the targets of whichever case holds
           cases (assoc :case-tos
                        (some (fn [c] (when (run-guard-holds? rc (:guard c) (call-args avs))
                                        (:tos c)))
                              cases)))
         (catch Throwable ex {:thrown (ex-message ex)}))))

(defn- run-steps-to
  "A memoized fn of state s: how many steps each state is from s, by the
  graph's edges, grouped by the state they leave."
  [edges]
  (let [preds (reduce (fn [m [from es]] (reduce #(update %1 %2 (fnil conj #{}) from) m (mapcat :tos es)))
                      {} edges)]
    (memoize
      (fn [s]
        (loop [d {s 0}, frontier [s], k 1]
          (let [nxt (distinct (remove d (mapcat preds frontier)))]
            (if (empty? nxt)
              d
              (recur (into d (map #(vector % k) nxt)) nxt (inc k)))))))))

(defn- run-context
  "What every run of graph g shares: its edges by the state they leave,
  each state's invariant check, the start value (::none when it throws),
  the count of each step's refusals, and the rest of graph-runs' args."
  [[gname m :as g] spec-ns tenv invs qualify-form seed]
  (let [depth (or (:depth m) default-depth)
        edges (group-by :from (graph-edges g))
        checks (into {} (for [s (keys (:states m))]
                          [s (invariant-check invs gname s spec-ns qualify-form)]))
        start-v (try (run-eval spec-ns (qualify-form (second (:start m))))
                     (catch Throwable _ ::none))]
    {:m m :st (:start m) :spec-ns spec-ns :tenv tenv :qualify-form qualify-form :seed seed
     :depth depth :edges edges :checks checks :start-v start-v
     ;; a guard compares an argument with the state, most often: a
     ;; payment with the order's total.  On a searching step a draw it
     ;; refuses is tried again, then with the state's own integers and
     ;; their neighbours, so a run gets past a guard a random value
     ;; rarely meets.  Each step's refusal is counted, by edge
     :refusals (atom {})
     ;; how many steps each state is from s, by the graph's edges
     :steps-to (run-steps-to edges)}))

(defn- run-edges
  "The edges out of state a run may take: on a run toward a state, those
  that bring it closer when there are any."
  [{:keys [edges steps-to]} state toward]
  (let [es (get edges state)]
    (if-let [d (some-> toward steps-to)]
      (or (seq (filter (fn [e] (some #(< (get d % ##Inf) (get d state ##Inf)) (:tos e))) es))
          es)
      es)))

(defn- run-step
  "A run's step from state, at value v, by edge e at seed r: {:land s :v
  nv} to go on, or {:reason why} where the landing breaks the graph."
  [{:keys [m tenv refusals checks] :as rc} state v e r toward]
  (let [{:keys [tos guard else]} e
        {nv :v thrown :thrown passes :passes case-tos :case-tos} (run-call-edge rc v e r (boolean toward))
        ;; a case refused is no refusal when another case holds
        refused (and guard (not passes) (not case-tos))
        tos (if (and guard (not passes) case-tos) case-tos tos)
        _ (when guard
            (swap! refusals update [state (:f e)]
                   (fnil #(update % (if refused :refused :passed) inc)
                         {:refused 0 :passed 0})))
        tos (if refused (if (= :keep else) [state] [else]) tos)
        conforms (fn [s v] (try (conforms? (get (:states m) s) v tenv) (catch Throwable _ false)))
        land (first (filter #(conforms % nv) tos))]
    (cond
      thrown {:reason (str "a " (:f e) " from " (pr-str state) " at " (pr-str v)
                           " throws: " thrown)}
      (and refused (= :keep else) (not= v nv))
      {:reason (str "a " (:f e) " takes " (pr-str v) " to " (pr-str nv)
                    ", though its guard fails there and it must leave it as it was")}
      (nil? land)
      {:reason (str "a " (:f e) " takes " (pr-str v) " to " (pr-str nv)
                    ", which is in none of " (str/join ", " (map pr-str tos)))}
      :else
      (if-let [pred ((checks land) nv)]
        {:reason (str "a " (:f e) " takes " (pr-str v) " to " (pr-str nv) ", which breaks"
                      " the invariant of " (pr-str land) ": " (pr-str pred))}
        {:land land :v nv}))))

(defn- graph-run
  "Run i through the graph from its start.  A run toward a state takes,
  at each step, an edge that brings it closer when there is one, and
  looks for arguments its guard takes.  {:path path}, or with :value
  and :reason where it fails."
  [{:keys [st start-v depth seed] :as rc} i toward]
  (loop [state (first st), v start-v, path [(first st)], k 0]
    (let [es (run-edges rc state toward)]
      (if (or (empty? es) (= k depth) (and toward (= state toward)))
        {:path path}
        (let [r (+ (or seed 0) (* 7919 i) (* 31 k))
              e (nth es (gen/generate (gen/choose 0 (dec (count es))) 30 r))
              {:keys [land reason] nv :v} (run-step rc state v e r toward)]
          (if reason
            {:path path :value v :reason reason}
            (recur land nv (conj path land) (inc k))))))))

(defn- runs-toward-finals
  "For each final state no run of rs reached, runs toward it, until one
  gets there."
  [rc n finals rs]
  (let [missed (remove (set (mapcat :path rs)) finals)]
    (doall (mapcat (fn [f]
                     (let [ts (map #(graph-run rc (+ n %) f) (range n))]
                       (concat (take-while #(not (some #{f} (:path %))) ts)
                               (take 1 (drop-while #(not (some #{f} (:path %))) ts)))))
                   missed))))

(defn- graph-runs
  "Walk :runs runs through the graph's real steps.  Each starts at the
  :start value and takes up to :depth steps (default 20): at each, an
  edge out of the current state, chosen by the seed, is called with
  generated arguments.  A run stops early at a state with no edges out.
  Each landing must be a state the edge allows and hold that state's
  invariants.  Returns {:failures [...] :visited #{state ...}}: a failure
  carries the path walked, the value it was at and the reason."
  [[gname m :as g] spec-ns tenv invs qualify-form seed]
  (when-let [n (:runs m)]
    (when-not (vector? (:start m))
      (fail! "graph `" gname "`: :runs needs a :start of [state value] to walk from"))
    (let [rc (run-context g spec-ns tenv invs qualify-form seed)]
      (if (= ::none (:start-v rc))
        {:failures [] :visited #{}}
        (let [rs (doall (map #(graph-run rc % nil) (range n)))
              ;; a final state no run happened to reach: runs toward it,
              ;; until one gets there
              rs (concat rs (runs-toward-finals rc n (:final m) rs))]
          {:failures (vec (distinct (filter :reason rs)))
           :visited (set (mapcat :path rs))
           :refusals @(:refusals rc)})))))

(defn- vacuous-invariants
  "Invariants the state's own type already says: the prover shows them
  from the refinement alone, without the code, so they constrain
  nothing a landing in the state does not already."
  [[gname m] invs refs data-tenv]
  (vec (for [[g st [b] pred] invs
             :when (and (= gname g) (contains? (:states m) st))
             :let [t (get (:states m) st)
                   r (let [p (plain t)] (when (symbol? p) (get refs p)))
                   prop (if r
                          (list 'forall [b (:base r)]
                                (list '=> (subst-var (:pred r) (:var r) b) pred))
                          (list 'forall [b t] pred))]
             :when (try (try-prove (desugar prop) data-tenv #{} #{}) (catch Throwable _ false))]
         (str "invariant `" g " " st "` is vacuous: " (pr-str t) " already says " (pr-str pred)
              ", so it holds of the state whatever the code does. State what a landing in "
              (pr-str st) " must keep that its type does not."))))

(defn- invariant-errors
  "Each invariant names a graph and a state of it."
  [[gname m] invs]
  (vec (keep (fn [[g state _ _]]
               (when (and (= gname g) (not (contains? (:states m) state)))
                 (str "invariant `" g " " state "` names a state the graph does not have")))
             invs)))

(defn- state-id [s]
  (let [id (-> (str/join "_" (map #(if (keyword? %) (name %) (str %)) (flatten [s])))
               (str/replace #"[^A-Za-z0-9_]" "_"))]
    (if (contains? #{"end" "state" "note"} id) (str id "_") id)))

(defn- state-diagram [{:keys [start transitions final]}]
  (str "stateDiagram-v2"
       "\n  [*] --> " (state-id start)
       (apply str (for [[s ev t] (table-edges transitions)]
                    (str "\n  " (state-id s) " --> " (state-id t) " : " (state-id ev))))
       (apply str (for [s final] (str "\n  " (state-id s) " --> [*]")))))

(defn- graph-diagram [[_ m :as g]]
  (let [st (:start m)
        start (if (vector? st) (first st) st)]
    (str "stateDiagram-v2"
         (apply str (for [[s t] (:states m)]
                      (str "\n  " (state-id s) " : " (name s) ", a " (pr-str t))))
         (when start (str "\n  [*] --> " (state-id start)))
         (apply str (for [{:keys [from key tos]} (graph-edges g), t tos]
                      (str "\n  " (state-id from) " --> " (state-id t) " : "
                           (str/join " " (map str key)))))
         (apply str (for [s (:final m)] (str "\n  " (state-id s) " --> [*]"))))))

(defn- mermaid-id [s]
  (let [id (-> (str s) (str/replace "?" "_Q") (str/replace "!" "_B")
               (str/replace #"[^A-Za-z0-9_]" "_"))]
    (if (contains? #{"end" "graph" "subgraph" "flowchart"} id) (str id "_") id)))

(defn mermaid
  "A mermaid flowchart of a call graph.  Given a namespace, its own call
  graph.  Given a spec namespace, its target's (or opts :target's), with
  the spec's `calls` laid over it: a call the spec does not list is a
  dotted edge marked `not in spec`, and a call it lists that the code does
  not make is an edge marked `missing`.  opts :graph or :machine draws
  that graph or machine of the spec as a mermaid stateDiagram-v2."
  ([ns-sym] (mermaid ns-sym {}))
  ([ns-sym opts]
   (require ns-sym)
   (cond
     (:graph opts)
     (graph-diagram (or (first (filter #(= (:graph opts) (first %)) (:graphs (get @registry ns-sym))))
                        (fail! "`" ns-sym "` has no graph `" (:graph opts) "`")))

     (:machine opts)
     (let [m (:machine opts)
           [_ spec-m] (or (first (filter #(= m (first %)) (:machines (get @registry ns-sym))))
                          (fail! "`" ns-sym "` has no machine `" m "`"))]
       (state-diagram spec-m))

     :else
   (let [e (get @registry ns-sym)
         target (if e (or (:target opts) (:target e)) ns-sym)
         graph (call-graph target)
         declared (into {} (map (fn [[f gs]] [f (set gs)])) (when e (:calls e)))
         edges (concat
                 (for [[f gs] (sort-by (comp str key) graph), g (sort-by str gs)]
                   (if (and (contains? declared f) (not (contains? (declared f) g)))
                     [f "-.->|not in spec|" g]
                     [f "-->" g]))
                 (for [[f gs] (sort-by (comp str key) declared)
                       g (sort-by str gs)
                       :when (and (contains? graph f) (not (contains? (get graph f) g)))]
                   [f "--x|missing|" g]))
         nodes (sort-by str (distinct (concat (keys graph) (mapcat (fn [[f _ g]] [f g]) edges))))]
     (str "flowchart LR"
          (apply str (for [n nodes] (str "\n  " (mermaid-id n) "[\"" n "\"]")))
          (apply str (for [[f arrow g] edges]
                       (str "\n  " (mermaid-id f) " " arrow " " (mermaid-id g)))))))))

(defn- tenv-of [data]
  (into {} (map (fn [f] (let [d (dt/parse f)] [(:name d) (dt/env d)]))) data))

(defn- refines-of
  "name -> refinement for the spec's own refinements, and those of the
  specs it builds on, its own first."
  [e]
  (into {} (map (juxt :name identity)) (concat (::uses-refines e) (:refines e))))

(defn- erase
  "A type (or a signature, or a data form) with each refinement replaced
  by its base type."
  [t refines]
  (cond
    (and (symbol? t) (contains? refines (symbol (name t))))
    (erase (:base (get refines (symbol (name t)))) refines)
    (seq? t) (apply list (map #(erase % refines) t))
    (vector? t) (mapv #(erase % refines) t)
    (map? t) (into {} (map (fn [[k v]] [k (erase v refines)])) t)
    :else t))

(defn- unbang
  "t with each ! type as the type it adds NaN to."
  [t]
  (walk/postwalk #(get '{Any! Any Double! Double Float! Float} % %) t))

(defn- sig-str [{:keys [params ret]}]
  (str "[" (str/join " " (map pr-str params)) (when (seq params) " ") "-> " (pr-str ret) "]"))

(defn- calls-str [gs]
  (cond
    (map? gs) (str (when (seq (:through gs)) (str "\n    goes through: " (str/join ", " (:through gs))))
                   (when (seq (:not gs)) (str "\n    never reaches: " (str/join ", " (:not gs)))))
    (seq gs) (str "\n    calls exactly: " (str/join ", " gs))
    :else "\n    calls nothing outside clojure.core"))

(def ^:private elicit-asks
  [[:empty "What should each give for an empty collection or string: nothing, a default, or a refusal?"]
   [:zero-and-negative "What should each do at zero, and with a negative number where one can arrive?"]
   [:absent "When an optional value is missing, what should each do: skip it, use a default, or refuse?"]
   [:precision "How precise must each be, how does it round, and in what units?"]
   [:whole-life (str "Can what happens here be undone, cancelled, repeated, paused, or expire?"
                     " Each is a step the graph should have, or a question to record.")]])

(defn- elicit*
  "The decisions a spec's types raise, as [{:class :ask :fns|:graphs}]."
  [e]
  (let [refs (refines-of e)
        base #(plain (erase % refs))
        coll? #(or (= 'String %) (kind/index-type? %)
                   (and (seq? %) (contains? '#{List Vec Set Map} (first %))))
        opt? #(or (kind/opt-type? %) (and (kind/record-type? %) (some kind/opt-type? (vals %))))
        float? #(contains? '#{Float Double Float! Double!} %)
        ;; a type and every type inside it: (List Int) raises the sign of
        ;; its elements, a record the decisions of its keys
        parts (fn parts [t]
                (cons t (cond (kind/record-type? t) (mapcat parts (vals t))
                              (kind/index-type? t) (parts (:of (kind/index-parts t)))
                              (seq? t) (mapcat parts (rest t))
                              :else nil)))
        fns-where (fn [pred ret?]
                    (vec (sort (for [[f {:keys [params ret]}] (:anns e)
                                     :when (some pred (mapcat (comp parts base) (cond-> params ret? (conj ret))))]
                                 f))))
        by {:empty (fns-where coll? false)
            :zero-and-negative (fns-where #(contains? '#{Int Nat} %) false)
            :absent (fns-where opt? false)
            :precision (fns-where float? true)}
        graphs (vec (sort (map first (:graphs e))))]
    (vec (for [[k ask] elicit-asks
               :let [fs (get by k)]
               :when (if (= :whole-life k) (seq graphs) (seq fs))]
           (if (= :whole-life k)
             {:class k :ask ask :graphs graphs}
             {:class k :ask ask :fns fs})))))

(defn elicit
  "What to ask the spec's owner before the plan is confirmed: the
  decisions its types raise, which the code will make one way or another
  whether anyone chose it.  [{:class :ask :fns [f ...]}] per kind of
  decision, and :graphs for what a run's whole life may hold.  Each answer
  is a law, a state or a step, or a `question` until someone knows."
  [spec-ns]
  (require spec-ns)
  (elicit* (or (get @registry spec-ns) (fail! "`" spec-ns "` is not a spec namespace"))))

(defn- plan-type
  "Type t as the plan shows it: a refinement with its base and predicate."
  [refs t]
  (if-let [r (get refs (plain t))]
    (str (pr-str t) ", a " (pr-str (:base r)) " where " (pr-str (:pred r)))
    (pr-str t)))

(defn- plan-step
  "One step of a graph, as a line of the plan."
  [{:keys [from key tos guard else by own-when]}]
  (str "\n    " from " -" key "-> "
       (str/join " or " (map str tos))
       (when guard
         (str (when by (str " by " (str/join " or " (sort-by str by))))
              (when (or own-when (not by))
                (str " when " (pr-str (or own-when guard))))
              (if (= :keep else)
                ", else it stays"
                (str ", else to " else))))))

(defn- plan-graph-orders
  "Graph m's :never and :before orders, a line each."
  [m]
  (apply str (for [[k label] [[:never "never"] [:before "only through"]]
                   [a b] (get m k)]
               (if (= k :never)
                 (str "\n  " a " never leads to " b)
                 (str "\n  " b " is reached only through " a)))))

(defn- plan-graph-roles
  "Each role of graph m, and the steps it may take."
  [m]
  (let [steps (for [[from es] (:edges m), [[f] tos] es
                    :when (and (map? tos) (:by tos))
                    r (sort-by str (:by tos))]
                [r (str f " from " (name from))])]
    (when (seq steps)
      (str "\n  who may do what"
           (apply str (for [[r ss] (sort-by (comp str key) (group-by first steps))]
                        (str "\n    " r "  " (str/join ", " (map second ss)))))))))

(defn- plan-graph
  "Graph g of the plan: its start, states, steps, orders, final states and roles."
  [refs [gname m :as g]]
  (let [w (+ 2 (apply max 0 (map (comp count str) (keys (:states m)))))]
    (str "\n\ngraph `" gname "`"
         (when-let [st (:start m)] (str "\n  start: " (pr-str st)))
         "\n  states"
         (apply str (for [[s t] (:states m)]
                      (str "\n    " (format (str "%-" w "s") (str s)) (plan-type refs t))))
         "\n  steps"
         (apply str (map plan-step (graph-edges g)))
         (plan-graph-orders m)
         (when (seq (:final m))
           (str "\n  final: " (str/join ", " (map str (:final m)))))
         (plan-graph-roles m))))

(defn- plan-flows
  "The flows of fn f, a line each."
  [flows f]
  (apply str (for [[_ ps chains] (get flows f), c chains]
               (str "\n    flow: "
                    (str/join " -> " (map #(if (= :result %) "result" (str %)) c))))))

(defn- plan-loop-specs
  "The loop specs of fn f in spec e, with their invariants and measures."
  [e f]
  (apply str
         (for [{:keys [bindings opts]} (filter #(= f (:fn %)) (:loop-specs e))]
           (str "\n    loop-spec " f " " (pr-str bindings)
                (when-let [i (:invariant opts)] (str "\n      invariant: " (pr-str (nth i 2))))
                "\n      decreases: " (if-let [d (:decreases opts)] (pr-str d) "read off the loop guard")))))

(defn- plan-fn
  "Signed fn f of spec e: its signature, contract, loop specs, laws, flows and calls."
  [e flows calls f sig]
  (let [ls (for [{:keys [name prop]} (:laws e)
                 :when (contains? (set (filter symbol? (tree-seq coll? seq prop))) f)]
             name)]
    (str "\n  " f "  " (sig-str sig)
         (when-let [c (get-in e [:contracts f :requires])] (str "\n    requires: " (pr-str (nth c 2))))
         (when-let [c (get-in e [:contracts f :ensures])] (str "\n    ensures: " (pr-str (nth c 2))))
         (when-let [d (get-in e [:contracts f :decreases])] (str "\n    decreases: " (pr-str d)))
         (plan-loop-specs e f)
         (if (seq ls)
           (str "\n    laws: " (str/join ", " ls))
           "\n    laws: none")
         (plan-flows flows f)
         (when-let [gs (get calls f)] (calls-str gs)))))

(defn- plan-fns
  "The signed fns of spec e, sorted by name."
  [e flows calls]
  (when (seq (:anns e))
    (str "\n\nfns"
         (apply str
                (for [[f sig] (sort-by (comp str key) (:anns e))]
                  (plan-fn e flows calls f sig))))))

(defn- plan-recommends
  "The tests spec e recommends."
  [e]
  (when (seq (:recommends e))
    (str "\n\nrecommends"
         (apply str
                (for [[f {:keys [params test]}] (sort-by (comp str key) (:recommends e))]
                  (str "\n  " f " " (pr-str params) " " (pr-str test)))))))

(defn- plan-outside-wiring
  "The flows and calls spec e gives fns it does not sign."
  [e flows calls]
  (let [outside (sort-by str (remove (set (keys (:anns e)))
                                     (distinct (concat (keys calls) (keys flows)))))]
    (when (seq outside)
      (str "\n\nwiring outside the signed fns"
           (apply str (for [f outside]
                        (str "\n  " f
                             (plan-flows flows f)
                             (when-let [gs (get calls f)] (calls-str gs)))))))))

(defn- plan-assumes
  "What spec e assumes of code writ does not check."
  [e]
  (when (or (seq (:assumes e)) (seq (:assumptions e)))
    (str "\n\nassumes, of code writ does not check"
         (apply str (for [[q sig] (sort-by (comp str key) (:assumes e))]
                      (str "\n  " q "  " (sig-str sig))))
         (apply str (for [{:keys [name prop]} (:assumptions e)]
                      (str "\n  " name ": " (pr-str prop)))))))

(defn- plan-questions
  "Spec e's open questions."
  [e]
  (when (seq (:questions e))
    (str "\n\nopen questions"
         (apply str (for [{:keys [id text blocking]} (:questions e)]
                      (str "\n  " id (when blocking " (blocking)") ": " text))))))

(defn- plan-machines
  "Each machine of spec e and its transitions."
  [e]
  (apply str (for [[mname m] (:machines e)]
               (str "\n\nmachine `" mname "`: " (:step m) " steps it from " (pr-str (:start m))
                    (apply str (for [[st evs] (:transitions m), [ev to] evs]
                                 (str "\n  " (pr-str st) " -" (pr-str ev) "-> " (pr-str to))))))))

(defn- plan-asks
  "What to ask spec e's owner before the code decides."
  [e]
  (when-let [asks (seq (elicit* e))]
    (str "\n\nask the spec's owner, before the code decides"
         (apply str (for [{:keys [ask fns graphs]} asks]
                      (str "\n  " ask "\n    " (str/join ", " (or fns graphs))))))))

(defn plan
  "The spec as a plan a person can read and confirm, from the spec alone:
  each graph's states and steps, each signed fn with the laws that name
  it, its flows and its call set, and each machine.  Nothing is checked,
  and the target need not exist yet."
  [spec-ns]
  (require spec-ns)
  (let [e (or (get @registry spec-ns) (fail! "`" spec-ns "` is not a spec namespace"))
        refs (refines-of e)
        flows (group-by first (:flows e))
        calls (into {} (:calls e))]
    (str "plan: " spec-ns " for " (:target e)
         (when (= :proved (:require e)) " (every law must be proved)")
         (apply str (map #(plan-graph refs %) (:graphs e)))
         (plan-fns e flows calls)
         (plan-recommends e)
         (plan-outside-wiring e flows calls)
         (plan-assumes e)
         (plan-questions e)
         (plan-machines e)
         (plan-asks e))))

(defn- erase-data
  "A data form with refinements in its field types erased; the type's and
  constructors' own names are left as they are."
  [f refs]
  (let [[h nm & more] f
        [params ctors] (if (vector? (first more)) [(first more) (rest more)] [nil more])]
    (apply list (concat [h nm] (when params [params])
                        (for [c ctors]
                          (if (seq? c) (apply list (first c) (map #(erase % refs) (rest c))) c))))))

(defn- guard
  "The form saying value `x` meets the refinements inside type `t`, or
  nil when `t` has none."
  [t x refs spec-ns]
  (let [t (plain t)]
    (cond
      (and (symbol? t) (contains? refs t))
      (let [r (get refs t)
            g (guard (:base r) x refs spec-ns)
            ;; a refinement that only names its base guards nothing of its own
            p (when-not (true? (:pred r)) (list (symbol (str (or (:spec-ns r) spec-ns)) (str (:pred-name r))) x))]
        (cond (and g p) (list 'and g p) g g :else p))
      (and (seq? t) (= 'Tuple (first t)))
      (let [gs (vec (keep-indexed (fn [i ct] (guard ct (list 'nth x i) refs spec-ns)) (rest t)))]
        (when (seq gs) (if (next gs) (cons 'and gs) (first gs))))
      (and (seq? t) (contains? '#{List Vec} (first t)))
      (let [el (symbol (str x "-el"))]
        (when-let [g (guard (second t) el refs spec-ns)]
          (list 'every? (list 'fn [el] g) x)))
      :else nil)))

(def ^:private int-window 2000)

(defn- literals
  "The scalars a form mentions: its literals, the values of the constants
  it names, and the same for the spec's own fns it calls, so a generator
  can favour the values a predicate singles out."
  [form spec-ns bodies]
  (loop [todo (conj clojure.lang.PersistentQueue/EMPTY form), seen #{}, out #{}]
    (if-let [f (peek todo)]
      (let [xs (tree-seq coll? seq f)
            called (for [x xs :when (and (symbol? x) (contains? bodies (symbol (name x)))
                                         (not (contains? seen (symbol (name x)))))]
                     (symbol (name x)))
            consts (for [x xs :when (symbol? x)
                         :let [v (try (ns-resolve (the-ns spec-ns) x) (catch Throwable _ nil))]
                         :when (and (var? v) (bound? v))
                         :let [c @v]
                         :when (or (number? c) (keyword? c) (string? c))]
                     c)
            lits (concat consts (filter #(or (number? %) (keyword? %) (string? %)) xs))]
        (recur (into (pop todo) (map bodies called)) (into seen called) (into out lits)))
      out)))

(defn- bias-of
  "Per scalar type, the values to favour when generating: the literals,
  and each integer's neighbours, where a bound is decided."
  [lits]
  (let [ints (filter integer? lits)
        near (set (mapcat (fn [n] [(dec n) n (inc n)]) (conj ints 0)))]
    {'Int near
     'Nat (set (filter #(>= % 0) near))
     'Keyword (set (filter keyword? lits))
     'String (set (filter string? lits))}))

(declare lib-pairs)

(defn- bare-keyword?
  "x is a keyword with no namespace."
  [x]
  (and (keyword? x) (nil? (namespace x))))

(defn- keyword-field-read
  "The key form x reads, (:status j) or (get j :status), else nil."
  [x]
  (cond (and (seq? x) (bare-keyword? (first x)) (= 2 (count x))) (first x)
        (and (seq? x) (= 'get (first x)) (= 3 (count x)) (bare-keyword? (nth x 2))) (nth x 2)))

(defn- compared-keyword-pairs
  "[key keyword] for each field read form f compares with a keyword:
  (= :ready (:status j))."
  [f]
  (when (contains? '#{= not= identical?} (first f))
    (let [xs (rest f)]
      (for [a xs b xs :let [k (keyword-field-read a)] :when (and k (bare-keyword? b))] [k b]))))

(defn- case-keyword-pairs
  "[key keyword] for each keyword a case on a field read tests: (case
  (:status j) :done ...)."
  [f]
  (when (= 'case (first f))
    (when-let [k (keyword-field-read (second f))]
      (for [c (take-nth 2 (drop 2 f)) v (if (seq? c) c [c]) :when (bare-keyword? v)] [k v]))))

(defn- member-keyword-pairs
  "[key keyword] for each keyword of a set form f tests a field read
  against: (contains? #{:a :b} (:status j)), (#{:a :b} (:status j))."
  [f]
  (cond
    (and (contains? '#{contains? get} (first f)) (set? (second f)) (keyword-field-read (nth f 2 nil)))
    (for [v (second f) :when (bare-keyword? v)] [(keyword-field-read (nth f 2)) v])
    (and (set? (first f)) (keyword-field-read (second f)))
    (for [v (first f) :when (bare-keyword? v)] [(keyword-field-read (second f)) v])))

(defn- assoc-keyword-pairs
  "[key keyword] for each keyword an assoc form f sets a key to."
  [f]
  (when (= 'assoc (first f))
    (for [[k v] (partition 2 (drop 2 f)) :when (and (bare-keyword? k) (bare-keyword? v))] [k v])))

(defn- keyword-field-pairs
  "[key keyword] for each keyword form f sets or tests a key's value
  against.  The kinds of form are told apart by their heads, so at most
  one of them gives pairs."
  [f]
  (cond
    (map? f) (for [[k v] f :when (and (bare-keyword? k) (bare-keyword? v))] [k v])
    (seq? f) (concat (compared-keyword-pairs f)
                     (case-keyword-pairs f)
                     (member-keyword-pairs f)
                     (assoc-keyword-pairs f))))

(defn- field-literals
  "Per map key, the keywords forms set or test that key's value against:
  (= :ready (:status j)), (case (:status j) :done ...), (assoc j :status
  :dead), {:status :ready}.  A record's Keyword field is drawn mostly from
  these, so a job is now and then :ready rather than one of every keyword
  the code names."
  [forms]
  (reduce (fn [m [k v]] (update m k (fnil conj #{}) v))
          {}
          (mapcat keyword-field-pairs (tree-seq coll? seq forms))))

(defn- compared-fields
  "Per name, the map keys forms compare it against: (< now (:expires l))
  gives now #{:expires}.  A law's scalar of that name is drawn near
  that field of a record, the case the comparison decides."
  [forms]
  (let [field (fn [x] (cond (and (seq? x) (keyword? (first x)) (= 2 (count x))) (first x)
                            (and (seq? x) (= 'get (first x)) (= 3 (count x)) (keyword? (nth x 2))) (nth x 2)))
        pairs (fn [f]
                (when (and (seq? f) (contains? '#{< <= > >= = not= == compare} (first f)))
                  (let [xs (rest f)]
                    (for [a xs b xs
                          :let [k (field b)]
                          :when (and (symbol? a) (nil? (namespace a)) k)]
                      [a k]))))]
    (reduce (fn [m [a k]] (update m a (fnil conj #{}) k))
            {}
            (mapcat pairs (tree-seq coll? seq forms)))))

(defn- code-seeds
  "Per scalar type, the values a target's code mentions -- its own and that
  of the project namespaces it requires, where the prover reads it too: its
  keyword literals and its integer literals with their neighbours.  A law
  generates these now and then, so a branch on `(= :normal reason)` or
  `(< n 3)` is reached even when the type is as wide as Keyword or Any.
  Strings are left out: a namespace's strings are mostly its docs."
  [target]
  (try
    (let [forms (remove #(head? % "ns") (mapcat second (lib-pairs target)))
          xs (tree-seq coll? seq forms)
          kws (set (filter #(and (keyword? %) (nil? (namespace %))) xs))
          ints (set (filter #(and (integer? %) (<= -1000000000 % 1000000000)) xs))
          near (set (mapcat (fn [n] [(dec n) n (inc n)]) ints))]
      {'Keyword kws
       'Int near
       'Nat (set (filter #(>= % 0) near))
       'Any (into kws near)
       ::fields (field-literals forms)
       ::compares (compared-fields forms)})
    (catch Throwable _ {})))

(def ^:private filter-size
  "The largest size a filtered generator draws at.  test.check's such-that
  grows the size by one each time its predicate refuses a value, so 5000
  refusals would draw vectors 5000 long."
  200)

(defn- starved-error [nm what]
  (ex-info (str "writ could not generate a value of refinement `" nm
                "`: its predicate rejected " what ". Refine its parts"
                " (a refined field, a narrower base type) so values are built"
                " to fit rather than filtered, or give it {:build f}, a fn of"
                " the spec that makes any value of its base one of it.")
           {:writ/error true}))

(def ^:private sizable
  "The size from which a filter's candidates count toward its starving."
  20)

(defn- filtered
  "gen/such-that, as test.check has it -- each refused candidate the next
  one drawn a size larger -- but no larger than filter-size.  A
  refinement's filter (opts from such-that-opts) also starves when fewer
  than one in 200 of its candidates of size 20 or more meet it, after 1000
  of them: the values it finds are the few small ones a random draw
  happens on, such as a receipt with no items, and a law tested on them
  tests little."
  [pred g {:keys [max-tries ex-fn] :as opts}]
  (let [nm (::name opts)
        big (atom [0 0])]
    (gen/->Generator
      (fn [rnd size]
        (loop [rnd rnd, size size, k 0]
          (when (>= k max-tries)
            (throw (ex-fn {:pred pred :gen g :max-tries max-tries})))
          (let [[r1 r2] (random/split rnd)
                sz (min size filter-size)
                tree ((:gen g) r1 sz)
                ok (pred (rose/root tree))]
            (when (and nm (>= sz sizable))
              (let [[t h] (swap! big (fn [[t h]] [(inc t) (if ok (inc h) h)]))]
                (when (and (>= t 1000) (< (* 200 h) t))
                  (throw (starved-error nm (str "all but " h " of the " t " candidates of size "
                                                sizable " or more"))))))
            (if ok
              (rose/filter pred tree)
              (recur r2 (inc size) (inc k)))))))))

(defn- such-that-opts
  "How hard to look for a value of a refinement.  A value can be rare --
  a tag and an exact score together -- so it tries many times, and says
  which refinement starved if it still finds none."
  [nm]
  {:max-tries 5000
   ::name nm
   :ex-fn (fn [_] (starved-error nm "5000 candidates in a row"))})

(defn- pred-conjuncts
  "The conjuncts of predicate form f on var x, read through the spec's
  one-line helpers, (unpaid? o) as its body, up to 4 deep."
  [x helpers f depth]
  (cond
    (and (seq? f) (= 'and (first f))) (mapcat #(pred-conjuncts x helpers % depth) (rest f))
    (and (seq? f) (symbol? (first f)) (= [x] (vec (rest f))) (< depth 4))
    (if-let [[[p] body] (let [h (get helpers (symbol (name (first f))))]
                          (when (= 1 (count (first h))) h))]
      (pred-conjuncts x helpers (walk/postwalk-replace {p x} body) (inc depth))
      [f])
    :else [f]))

(defn- pinned-place
  "The place in var x's value form f reads: [:key k] for (:k x) or (get x
  :k), [:pos i] for (first x), (second x) or (nth x i), else nil."
  [x f]
  (when (and (seq? f) (= x (second f)))
    (let [[h _ b] f n (count f)]
      (cond (and (keyword? h) (= 2 n)) [:key h]
            (and (= 'get h) (keyword? b) (= 3 n)) [:key b]
            (and (= 'first h) (= 2 n)) [:pos 0]
            (and (= 'second h) (= 2 n)) [:pos 1]
            (and (= 'nth h) (nat-int? b) (= 3 n)) [:pos b]))))

(defn- pinnable-literal?
  "v is a literal a conjunct can pin a place to."
  [v]
  (or (keyword? v) (number? v) (string? v) (nil? v) (boolean? v)))

(defn- equality-pin
  "What (= a b) pins, given the places pa and pb that a and b read."
  [pa pb a b]
  (cond
    (and pa (pinnable-literal? b)) [:const pa b]
    (and (pinnable-literal? a) pb) [:const pb a]
    (and pa pb) [:copy pa pb]))

(defn- conjunct-pin
  "What conjunct f pins of var x's value: [:const place v] or [:copy to
  from], else nil."
  [x f]
  (let [[h a b] f n (count f)]
    (cond
      (and (= '= h) (= 3 n)) (equality-pin (pinned-place x a) (pinned-place x b) a b)
      (and (contains? '#{zero? nil? true? false?} h) (= 2 n) (pinned-place x a))
      [:const (pinned-place x a) (case h zero? 0 nil? nil true? true false? false)])))

(defn- place-get
  "The value at place [kind k] of v."
  [v [kind k]]
  (if (= :key kind) (get v k) (nth v k nil)))

(defn- place-put
  "v with y at place [kind k], or v itself when it has no such place."
  [v [kind k] y]
  (cond (and (= :key kind) (map? v)) (assoc v k y)
        (and (= :pos kind) (vector? v) (< k (count v))) (assoc v k y)
        :else v))

(defn- fitting
  "A fn that sets the fields of a refinement's value that its predicate
  pins, or nil when it pins none: a conjunct (= :placed (:status o)) sets
  :status, (zero? (:paid o)) sets :paid to 0, (= (:paid o) (:total o))
  gives :paid the value of :total, and a tuple's (first t), (second t)
  and (nth t i) are positions.  The spec's one-line helpers are read
  through, (unpaid? o) as its body.  A value a random one of the base
  rarely meets is then built rather than filtered for; the predicate
  still judges it."
  [r tenv]
  (let [x (:var r)
        form (or (:pred-form r) (when-not (fn? (:pred r)) (:pred r)))
        sets (for [f (pred-conjuncts x (::helpers tenv {}) form 0)
                   :when (seq? f)
                   :let [s (conjunct-pin x f)]
                   :when s]
               s)]
    (when (seq sets)
      ;; the constants first, then the copies, so a copy of a set
      ;; field takes its set value
      (let [ordered (concat (filter #(= :const (first %)) sets) (filter #(= :copy (first %)) sets))]
        (fn [v]
          (if (or (map? v) (vector? v))
            (reduce (fn [v [kind to from]]
                      (place-put v to (if (= :const kind) from (place-get v from))))
                    v ordered)
            v))))))

(defn- window-values
  "The values of integer base b in the window around 0 that meet pred."
  [b pred tenv]
  (filterv #(and (conforms? b % tenv) (try (pred %) (catch Throwable _ false)))
           (range (- int-window) (inc int-window))))

(defn- finite-window
  "The values of an integer refinement, when they all lie inside the
  window: none at its edges, so none past them."
  [ok]
  (when (and (seq ok) (not= (first ok) (- int-window)) (not= (peek ok) int-window))
    ok))

(defn- window-anchor
  "A value of integer base b meeting pred past the window: the spec's own
  numbers first, where such a range starts, then powers of ten and two."
  [b pred tenv]
  (let [cands (concat (::spec-ints tenv)
                      (for [k (range 3 19), sgn [1 -1], d [0 1 -1]] (+ d (* sgn (long (Math/pow 10 k)))))
                      (for [k (range 11 62), sgn [1 -1]] (* sgn (bit-shift-left 1 k))))]
    (first (filter #(try (and (conforms? b % tenv) (pred %)) (catch Throwable _ false)) cands))))

(defn- beyond-window-gen
  "Values of integer refinement nm with none near 0: a range past the
  window, such as (<= 5000 q).  Its values are found from one that is in
  it and drawn around it."
  [nm b pred tenv]
  (let [anchor (window-anchor b pred tenv)]
    (if-not anchor
      (fail! "refinement `" nm "` has no value between " (- int-window) " and " int-window
             ", nor at any number the spec names or any power of ten or two")
      (gen/frequency [[1 (gen/return anchor)]
                      [3 (filtered #(try (and (conforms? b % tenv) (pred %)) (catch Throwable _ false))
                                   (gen/fmap #(+ anchor %) gen/small-integer)
                                   (such-that-opts nm))]]))))

(defn- window-range-gen
  "Values of an integer refinement whose values ok all lie inside the window."
  [ok tenv]
  (let [lo (first ok) hi (peek ok)
        spread (if (= (count ok) (inc (- hi lo)))
                 ;; near either bound first, as test.check's sizes
                 ;; grow: the edges of a range are where code breaks
                 (gen/sized (fn [size]
                              (gen/one-of [(gen/choose lo (min hi (+ lo size)))
                                           (gen/choose (max lo (- hi size)) hi)])))
                 (gen/elements ok))
        ;; the bounds, and the spec's own numbers, where the code
        ;; decides things: a wall, a paddle's column, a cap
        ok-set (set ok)
        edges (vec (sort (filter ok-set (concat [(first ok) (peek ok)]
                                                (get-in tenv [::spec-ints] [])))))]
    (gen/frequency [[3 spread] [1 (gen/elements edges)]])))

(defn- int-refine-gen
  "Values of refinement r of integer base b: found once across a window
  and generated in its range, so a narrow range is never starved."
  [{:keys [name] :as r} b pred tenv]
  (let [ok (or (::window r) (window-values b pred tenv))]
    (cond
      (empty? ok) (beyond-window-gen name b pred tenv)
      (or (= (first ok) (- int-window)) (= (peek ok) int-window))
      (filtered pred (type->gen b tenv) (such-that-opts name))
      :else (window-range-gen ok tenv))))

(defn- index-refine-gen
  "Values of refinement nm of an index base, built a record at a time,
  each kept only when the index with it still meets pred, so a rule
  across the records -- no two bookings clash -- is met rather than
  filtered for.  A predicate that dropping a record can break is still
  filtered for, from what was built."
  [nm base pred tenv]
  (let [{k :key r :of u :unique} (kind/index-parts base)
        ok? #(try (boolean (pred %)) (catch Throwable _ false))
        built (gen/fmap (fn [rs]
                          (reduce (fn [m x]
                                    (let [m2 (assoc m (get x k) x)]
                                      (if (or (contains? m (get x k))
                                              (some (fn [f] (some #(= (get x f) (get % f)) (vals m))) u)
                                              (not (ok? m2)))
                                        m
                                        m2)))
                                  {} rs))
                        (index-records r k tenv))]
    (filtered ok? built (such-that-opts nm))))

(defn- refine-gen
  "Values of a refinement.  An integer one is found once across a window
  and generated in its range, so a narrow range is never starved; any
  other is its base's values, favouring the literals its predicate
  mentions, that satisfy the predicate."
  [{:keys [name base] :as r} pred tenv]
  (let [b (plain base)]
    (cond
      (contains? '#{Int Nat} b) (int-refine-gen r b pred tenv)
      (and (kind/index-type? base) (not (data-decl base tenv))) (index-refine-gen name base pred tenv)
      :else
      (let [g (type->gen base (assoc tenv ::bias (::bias-of-refine tenv)))]
        (if-let [fit (fitting r tenv)]
          ;; set as the predicate pins it, and still judged by it and
          ;; by the base, whose own rule a set field may break
          (filtered #(and (conforms? base % tenv) (pred %)) (gen/fmap fit g) (such-that-opts name))
          (filtered pred g (such-that-opts name)))))))

(defn- int-leaves
  "Paths to the integers inside v, through maps and vectors: their
  values, never a map's keys."
  [v path]
  (cond
    (integer? v) [path]
    (map? v) (mapcat (fn [[k x]] (int-leaves x (conj path k))) v)
    (vector? v) (mapcat (fn [i x] (int-leaves x (conj path i))) (range) v)
    :else []))

(defn- at-boundaries
  "Values of g, and a third of the time with one integer inside set to a
  number the code or the spec compares against, or one either side of it:
  the inputs that tell `<` from `<=`.  A refinement's own generator never
  sees the law's seeds, and a value its :build makes is moved off them,
  so they are put back here.  A change that takes the value out of the
  refinement is undone."
  [g nums ok?]
  (if (empty? nums)
    g
    (gen/frequency
      [[2 g]
       [1 (gen/bind g (fn [v]
                        (let [paths (vec (int-leaves v []))]
                          (if (empty? paths)
                            (gen/return v)
                            (gen/fmap (fn [[p n]] (let [v2 (if (seq p) (assoc-in v p n) n)] (if (ok? v2) v2 v)))
                                      (gen/tuple (gen/elements paths) (gen/elements nums)))))))]])))

(defn- holds-keywords?
  "Whether a Keyword or an Any sits anywhere inside type t, through the
  refinements it names: the values a law's keyword seeds can change."
  [t tenv]
  (letfn [(walk [t seen]
            (let [t (plain t)
                  r (refinement t tenv)]
              (cond
                (contains? seen t) false
                r (walk (:base r) (conj seen t))
                (contains? '#{Keyword Any} t) true
                (map? t) (some #(walk % (conj seen t)) (concat (keys t) (vals t)))
                (coll? t) (some #(walk % (conj seen t)) t)
                :else false)))]
    (boolean (walk t #{}))))

(defn- remembering-starved
  "Generator g, which once it starves -- its filter finds no value -- fails
  every draw after with the same error at once, rather than looking as
  hard again for each law."
  [g]
  (let [starved (atom nil)]
    (gen/->Generator
      (fn [rnd size]
        (if-let [e @starved]
          (throw e)
          (try ((:gen g) rnd size)
               (catch clojure.lang.ExceptionInfo e
                 (when (:writ/error (ex-data e)) (reset! starved e))
                 (throw e))))))))

(defn- built-refine-gen
  "Values of refinement nm built by b, the spec's own fn or one of a spec
  it builds on, by alias, from values of its base, then checked by pred."
  [{nm :name b :build :as r} pred spec-ns tenv]
  (let [build (some-> (ns-resolve (the-ns spec-ns) b) deref)]
    (when-not (fn? build)
      (fail! "refinement `" nm "` is built by `" b "`, which is not a fn of the spec"))
    (filtered #(try (boolean (pred %)) (catch Throwable _ false))
              (gen/fmap build (type->gen (:base r) tenv))
              {:max-tries 100
               :ex-fn (fn [_] (ex-info (str "the :build of refinement `" nm "`, `" b
                                            "`, makes values its predicate rejects")
                                       {:writ/error true}))})))

(defn- refinement-tenv
  "tenv with refinement r of spec-ns added, and its generators.  bodies,
  spec-ints and boundary-nums are delays of what type-env-of finds once
  for all the spec's refinements."
  [spec-ns bodies spec-ints boundary-nums tenv {:keys [name pred-name] :as r}]
  (let [pred (deref (ns-resolve (the-ns spec-ns) pred-name))
        ;; an integer refinement's values near 0, found once:
        ;; its generator draws from them, and when they are
        ;; all of its values, a collection keyed by it is sized by them
        window (when (contains? '#{Int Nat} (plain (:base r)))
                 (window-values (plain (:base r)) pred tenv))
        tenv (assoc-in tenv [::refines name] (cond-> (assoc r :pred pred :pred-form (:pred r)
                                                            :spec-ns spec-ns)
                                               window (assoc :window (finite-window window))))
        bias (bias-of (literals (:pred r) spec-ns @bodies))
        ;; a law's draws favour the literals of the code it
        ;; runs, inside a refined value too: a job's :status
        ;; is now and then the :ready the code tests for
        gen-for (fn [seeds]
                  (let [tenv (cond-> tenv (seq seeds) (assoc ::seeds seeds))
                        ok? #(try (and (conforms? (:base r) % tenv) (boolean (pred %)))
                                  (catch Throwable _ false))
                        g (if (:build r)
                            ;; built by the spec's own fn, then checked
                            (built-refine-gen r pred spec-ns tenv)
                            (refine-gen (cond-> r window (assoc ::window window))
                                        pred (assoc tenv ::bias-of-refine bias ::spec-ints @spec-ints)))]
                    (remembering-starved (at-boundaries g @boundary-nums ok?))))]
    (let [g (gen-for nil)]
      (update-in tenv [::refines name] assoc
                 :gen g
                 ;; one generator where seeds change nothing:
                 ;; its count of refused candidates, which
                 ;; tells a starved refinement, is kept whole
                 :gen-for (if (holds-keywords? (:base r) tenv)
                            (memoize gen-for)
                            (constantly g))))))

(defn- type-env-of
  "The data types and refinements of a spec entry.  Refinements sit under
  ::refines, apart from the data the prover and the static check read."
  [{:keys [data refines laws] :as e} spec-ns]
  (let [bodies (delay (into {} (for [f (book/read-forms (source-url spec-ns))
                                     :when (and (seq? f) (contains? '#{defn defn-} (first f)))]
                                 [(second f) f])))
        spec-ints (delay (let [ns (filter integer? (literals (concat (map :prop laws) (map :pred refines)
                                                                     (vals @bodies))
                                                             spec-ns @bodies))]
                           (vec (sort (distinct (mapcat (fn [n] [(dec n) n (inc n)]) ns))))))
        ;; the numbers the code and the spec mention, with their neighbours
        boundary-nums (delay (vec (sort (into (set @spec-ints)
                                              (get (code-seeds (:target e)) 'Int)))))]
    (reduce #(refinement-tenv spec-ns bodies spec-ints boundary-nums %1 %2)
            ;; the spec's one-line fns, which a refinement built to fit
            ;; reads its predicate through
            ;; the types of the specs it builds on, under its own
            (merge-with #(if (map? %1) (merge %1 %2) %2)
                        (or (::uses-tenv e) {})
                        (cond-> (tenv-of data) (seq refines) (assoc ::helpers (one-line-helpers spec-ns))))
            refines)))

(defn type-env
  "The types a spec declares, for `sample` and `conforms?`."
  [spec-ns]
  (require spec-ns)
  (type-env-of (get @registry spec-ns) spec-ns))

;; --- why a value is not of its type ----------------------------------------------

(defn- one-line-helpers
  "name -> [params body] for the spec's defns of one expression."
  [spec-ns]
  (try
    (into {} (for [f (book/read-forms (source-url spec-ns))
                   :when (and (seq? f) (contains? '#{defn defn-} (first f)))
                   :let [{:keys [name params body]} (defn-parts f)]
                   :when (and (vector? params) (every? symbol? params) (not-any? #{'&} params)
                              (= 1 (count body)))]
               [name [params (first body)]]))
    (catch Throwable _ {})))

(declare broken-rule)

(defn- run-rule
  "Form f run in spec-ns with env binding its names: {:ok value}, or
  {:thrown message}."
  [spec-ns f env]
  (try (let [ks (vec (keys env))]
         {:ok (apply (binding [*ns* (the-ns spec-ns)] (eval (list 'fn ks f)))
                     (map env ks))})
       (catch Throwable e {:thrown (or (ex-message e) (str e))})))

(defn- rule-holds?
  "Form f runs in spec-ns, with env, to a truthy value."
  [spec-ns f env]
  (let [r (run-rule spec-ns f env)]
    (and (contains? r :ok) (boolean (:ok r)))))

(defn- single-arg-fn-body
  "[param body] of a fn form of one param and one body expression, else nil."
  [f]
  (when (and (seq? f) (contains? '#{fn fn*} (first f)) (vector? (second f))
             (= 1 (count (second f))) (= 3 (count f)))
    [(first (second f)) (nth f 2)]))

(defn- element-key
  "The key x sits under in the map coll-form, or (vals m), runs to, else nil."
  [spec-ns env coll-form x]
  (let [c (:ok (run-rule spec-ns (if (and (seq? coll-form) (= 'vals (first coll-form))) (second coll-form) coll-form) env))]
    (when (map? c) (first (keep (fn [[k v]] (when (or (= v x) (= [k v] x)) k)) c)))))

(defn- first-breaking
  "The first element of xs that breaks (every? pf xs), or that (not-any?
  pf xs) finds, as h says.  A pf that throws breaks every?."
  [h pf xs]
  (first (filter #(let [b (try (boolean (pf %)) (catch Throwable _ (= 'every? h)))]
                    (if (= 'every? h) (not b) b))
                 (seq xs))))

(defn- quantifier-breach
  "Where (every? f coll) or (not-any? f coll), form, breaks: the element
  that breaks it, then inside f's body for every?."
  [spec-ns helpers form env depth]
  (let [[h f coll] form
        pf (:ok (run-rule spec-ns f env))
        xs (:ok (run-rule spec-ns coll env))
        bad (when (and (ifn? pf) (seqable? xs))
              (first-breaking h pf xs))]
    (when (some? bad)
      (let [[y] (single-arg-fn-body f)
            at {:at (if (and (seq? coll) (= 'vals (first coll))) (second coll) coll)
                :key (element-key spec-ns env coll bad) :elem bad :as y}]
        (if-let [[y body] (single-arg-fn-body f)]
          (let [env2 (assoc env y bad)]
            (if (= 'every? h)
              (cons at (or (broken-rule spec-ns helpers body env2 (inc depth)) [{:rule body :env env2}]))
              [at {:rule body :env env2 :holds true}]))
          [at {:rule (list f bad) :env env :holds (= 'not-any? h)}])))))

(defn- broken-rule
  "Where in predicate form, with env binding its names, the value breaks
  it: [{:rule form :at note} ...] from the outside in, ending at the
  clause that is false.  A spec helper of one expression is read through,
  `and` to the clause that fails, `every?` and `not-any?` to the element
  that breaks them.  nil when it holds or cannot be followed."
  [spec-ns helpers form env depth]
  (when (and (< depth 8) (seq? form))
    (let [h (first form)]
      (cond
        (and (contains? helpers h) (= (count (first (get helpers h))) (count (rest form))))
        (let [[params body] (get helpers h)]
          (broken-rule spec-ns helpers (walk/postwalk-replace (zipmap params (rest form)) body) env (inc depth)))

        (= 'and h)
        (some (fn [c] (when-not (rule-holds? spec-ns c env)
                        (or (broken-rule spec-ns helpers c env (inc depth)) [{:rule c :env env}])))
              (rest form))

        (and (contains? '#{every? not-any?} h) (= 3 (count form)))
        (quantifier-breach spec-ns helpers form env depth)

        :else nil))))

(defn- shown-value
  "x printed, cut to 160 characters."
  [x]
  (let [s (pr-str x)] (if (> (count s) 160) (str (subs s 0 157) "...") s)))

(defn- rule-part-value
  "Form f run in spec-ns with env, printed, or what it threw."
  [spec-ns f env]
  (try (let [ks (vec (keys env))]
         (pr-str (apply (binding [*ns* (the-ns spec-ns)] (eval (list 'fn ks f)))
                        (map env ks))))
       (catch Throwable e (str "threw: " (ex-message e)))))

(defn- broken-rule-text
  "What broken-rule's steps say: the clause that is false, where in the
  value, and what its parts are."
  [spec-ns steps]
  (let [{:keys [rule env holds]} (last steps)]
    (str "it breaks " (pr-str rule) (when holds ", which must not hold")
         (apply str (for [{:keys [at key elem as]} (butlast steps) :when at]
                      (str ", at " (pr-str at) (when (some? key) (str " key " (pr-str key)))
                           ", " (if as (str as " = ") "the element ") (shown-value elem))))
         (apply str (for [a (rest rule)
                          :when (and (seq? a) (not (contains? '#{fn fn*} (first a))))]
                      (str ", " (pr-str a) " => " (rule-part-value spec-ns a env)))))))

(defn- why-not
  "Which rule of its refinement v breaks, when t is one: the clause that
  is false, where in v, and what its parts are.  nil otherwise."
  [t v tenv]
  (let [t (plain t)]
    (when-let [{:keys [base pred-form var spec-ns]} (refinement t tenv)]
      (cond
        (not (conforms? base v tenv)) (why-not base v tenv)
        (and pred-form spec-ns)
        (when-let [steps (seq (broken-rule spec-ns (one-line-helpers spec-ns) pred-form {var v} 0))]
          (broken-rule-text spec-ns steps))))))

;; --- instrument --------------------------------------------------------------

(def ^:private originals (atom {}))

(defn- arg-names [v n]
  (let [al (first (filter #(= n (count (take-while (fn [p] (not= '& p)) %)))
                          (:arglists (meta v))))]
    (vec (or al (map #(symbol (str "arg" %)) (range n))))))

(defn- check-args!
  "Fail unless each of args meets its param type in sig, as conformers
  oks check them, and the args together meet requires."
  [nm sig oks argn requires args]
  (doseq [[i t ok? a] (map vector (range) (:params sig) oks args)]
    (when-not (ok? a)
      (fail! "`" nm "` argument " (inc i) " (" (nth argn i (str "arg" i)) ") expects "
             (pr-str t) ", got " (pr-str a))))
  (when (and requires (not ((:f requires) args)))
    (fail! "`" nm "` requires " (pr-str (:test requires)) ", but is called with " (pr-str (vec args)))))

(defn- check-result!
  "Fail unless r, returned for args, meets sig's return type, as ret?
  checks it, and ensures."
  [nm sig tenv ret? ensures args r]
  (when-not (ret? r)
    (fail! "`" nm "` returns " (pr-str (:ret sig)) ", but returned " (pr-str r)
           " for arguments " (pr-str (vec args))
           (when-let [w (try (why-not (:ret sig) r tenv) (catch Throwable _ nil))]
             (str ": " w))))
  (when (and ensures (not ((:f ensures) (concat args [r]))))
    (fail! "`" nm "` returns " (pr-str r) " for arguments " (pr-str (vec args))
           ", which breaks its :ensures " (pr-str (:test ensures)))))

(defn- checked
  ([nm f sig tenv argn] (checked nm f sig tenv argn nil))
  ([nm f sig tenv argn {:keys [requires ensures assumed]}]
   (let [;; the signature's checks, compiled at the first call
         params? (delay (mapv #(conformer % tenv) (:params sig)))
         ret? (delay (conformer (:ret sig) tenv))]
   (fn [& args]
     (if (and assumed (not *in-code*))
       ;; writ's own call, or the dependency calling itself
       (apply f args)
       (do
         (check-args! nm sig @params? argn requires args)
         ;; a target fn runs as code, whoever called it; an assumed fn
         ;; runs as the dependency's own
         (let [r (binding [*in-code* (not assumed)] (apply f args))]
           (check-result! nm sig tenv @ret? ensures args r)
           r)))))))

(defn- default-proof-ns [spec-ns]
  (let [n (name spec-ns)]
    (symbol (if (str/ends-with? n "-spec")
              (str (subs n 0 (- (count n) 5)) "-proof")
              (str n "-proof")))))

(defn- ns-resource [ns-sym]
  (let [base (-> (name ns-sym) (str/replace "-" "_") (str/replace "." "/"))]
    (or (io/resource (str base ".clj")) (io/resource (str base ".cljc")))))

(defn- proof-entry
  "The proof namespace of a spec: opts :proof names it (false for none),
  or it is found by name; nil when there is none."
  [spec-ns proof]
  (let [p (if (some? proof) proof (default-proof-ns spec-ns))]
    (when (and p (or (some? proof) (ns-resource p)))
      (require p)
      (let [pe (or (get @proofs p)
                   (fail! "`" p "` is not a proof namespace: it has no `(proof-of " spec-ns ")` form"))]
        (when-not (= spec-ns (:proves pe))
          (fail! "`" p "` proves `" (:proves pe) "`, not `" spec-ns "`"))
        (assoc pe :ns p)))))

(declare unwritten? erase refines-of)

(defn- components-of
  "The signed fns of the specs e :uses, each a component the spec builds
  on: {qualified-fn {:sig :requires :spec}}.  Its signature in base
  types, since a refinement is the used spec's to check; its :requires
  read as that spec reads it, against its own target and helpers."
  [e]
  (into {}
        (for [dep (:uses e)
              :let [_ (require dep)
                    de (get @registry dep)
                    dt (:target de)]
              :when (and de (not (unwritten? dt)))
              :let [_ (require dt)
                    refs (refines-of de)]
              [nm sig] (:anns de)
              :let [q (symbol (str dt) (str nm))
                    rq (get-in de [:contracts nm :requires])]]
          [q {:sig (erase sig refs)
              :spec dep
              :requires (when rq
                          (let [form (qualify rq (set (second rq)) (set (keys (ns-publics (the-ns dt))))
                                              (set (keys (ns-interns (the-ns dep)))) dt dep)]
                            {:test (nth rq 2)
                             :form form
                             :f (let [g (binding [*ns* (the-ns dep)] (eval form))] #(apply g %))}))}])))

(declare call-graph arg-var)

(defn- component-laws
  "A law per signed fn of the target that calls, itself or through the
  target's own fns, a component's fn with a :requires: that it never
  throws, the :requires broken among the ways to throw.  Tested, a broken
  :requires fails where the call is made; proved, every call meets it."
  [e]
  (let [cs (::components e)
        guarded (set (keep (fn [[q c]] (when (:requires c) q)) cs))
        target (:target e)]
    (when (seq guarded)
      (let [g (try (call-graph target) (catch Throwable _ {}))
            reach (fn [f] (loop [todo [f], seen #{}]
                            (if-let [x (first todo)]
                              (if (contains? seen x)
                                (recur (rest todo) seen)
                                (recur (concat (rest todo) (get g x)) (conj seen x)))
                              seen)))]
        (vec (for [[f {:keys [params]}] (sort-by (comp str key) (:anns e))
                   :let [hit (sort-by str (filter guarded (reach f)))]
                   :when (seq hit)
                   :let [avs (reduce (fn [acc [i t]] (conj acc (arg-var t i (set acc)))) [] (map-indexed vector params))]]
               {:name (symbol (str f ":keeps-requires"))
                :oid (str "requires." f)
                :prop (list 'forall (vec (interleave avs params)) (list 'vector? [(apply list f avs)]))
                :explain (str "`" f "` calls " (str/join ", " (map #(str "`" % "`") hit))
                              ", and must meet each one's :requires")
                :total true
                :guard-law true}))))))

(defn- with-uses
  "e with the types of the specs it builds on, which may be named in it:
  their refinements, read in their own namespaces, under its own."
  [e]
  (let [deps (keep #(do (require %) (when-let [de (get @registry %)] [% de])) (:uses e))
        own (set (map :name (:refines e)))]
    (cond-> e
      (seq deps) (assoc ::uses-refines (vec (for [[d de] deps, r (:refines de)
                                                 :when (not (contains? own (:name r)))]
                                             ;; read in its own spec: its predicate
                                             ;; may name that spec's helpers
                                             (assoc r :spec-ns d)))
                        ;; their data types, which the target's code takes
                        ;; apart too, for its static check
                        ::uses-data (vec (distinct (mapcat (comp :data second) deps)))
                        ::uses-tenv (reduce (fn [acc [d de]]
                                              (merge-with #(if (map? %1) (merge %1 %2) %2)
                                                          acc (type-env-of de d)))
                                            {} deps)))))

(defn- entry
  ([spec-ns target] (entry spec-ns target nil))
  ([spec-ns target proof]
   (require spec-ns)
   (let [e (get @registry spec-ns)]
     (when-not e
       (fail! "`" spec-ns "` is not a spec namespace: it has no `(spec target-ns)` form"))
     (let [e (assoc (if target (assoc e :target target) e) ::ns spec-ns)]
       (require (:target e))
       ;; a component the spec builds on is taken at its own spec: its fns
       ;; typed by their signatures, checked against their :requires where
       ;; the code calls them, and left to that spec's proved laws in the
       ;; proofs here, not unfolded
       (let [cs (components-of e)
             e (cond-> (with-uses e)
                 (seq cs) (assoc ::components cs
                                 :assumes (merge (into {} (for [[q c] cs] [q (:sig c)])) (:assumes e))))]
         (assoc e ::proof (proof-entry spec-ns proof)))))))

(defn- assumed-var
  "The var of an assumed fn, its namespace loaded, or nil.  A host member
  has no var: its value, when it resolves."
  [q]
  (try (if (l/host-member? q) (eval q) (requiring-resolve q)) (catch Throwable _ nil)))

(defn- recommended-vars [e]
  (for [[nm {:keys [params test]}] (:recommends e)
        :let [v (get (ns-interns (the-ns (::ns e))) nm)]]
    (do
      (when-not (and v (fn? @v))
        (fail! "recommends " nm " names an unknown or non-function spec helper"))
      (when-not (and (= 1 (count (:arglists (meta v))))
                     (= (count params) (count (first (:arglists (meta v)))))
                     (not-any? #{'&} (first (:arglists (meta v)))))
        (fail! "recommends " nm " requires a helper with a single fixed arity of "
               (count params) " argument(s)"))
      (let [q (qualify (list 'fn params test) (set params) (set (keys (ns-publics (the-ns (:target e)))))
                       (set (keys (ns-interns (the-ns (::ns e))))) (:target e) (::ns e))
            pred (binding [*ns* (the-ns (::ns e))] (eval q))]
        [v nm params test pred]))))

(defn- recommended [nm params test pred f]
  (fn [& args]
    (when-not (= (count args) (count params))
      (fail! "recommends " nm " expects " (count params) " argument(s), but was called with "
             (pr-str (vec args))))
    (let [r (apply f args)
          ok (try
               (apply pred args)
               (catch Throwable e
                 (throw (ex-info (str "recommends " nm " predicate " (pr-str test)
                                      " threw for arguments " (pr-str (vec args))
                                      ": " (ex-message e))
                                 {:writ/error true :recommends nm :args (vec args) :predicate test}
                                 e))))]
      (when-not ok
        (fail! "recommends " nm " " (pr-str test) ", but was called with " (pr-str (vec args))))
      r)))

(defn- wrap!
  "Wrap signed and recommended fns not already wrapped; returns newly wrapped vars."
  [{:keys [target anns assumes] :as e}]
  (let [tenv (type-env-of e (::ns e))
        recs (vec (recommended-vars e))]
    (vec (concat
           (for [[nm sig] anns
                 :let [v (ns-resolve (the-ns target) nm)]
                 :when (and v (not (contains? @originals v)))]
             (let [f @v
                   ;; an ann's :requires and :ensures, read as the spec reads a
                   ;; law: its names are the target's fns, then the spec's own
                   compile (fn [form]
                             (when form
                               (let [q (qualify form (set (second form)) (set (keys (ns-publics (the-ns target))))
                                                (set (keys (ns-interns (the-ns (::ns e))))) target (::ns e))]
                                 {:test (nth form 2)
                                  :f (let [g (binding [*ns* (the-ns (::ns e))] (eval q))]
                                       #(apply g %))})))
                   c (get (:contracts e) nm)]
               (swap! originals assoc v f)
               (alter-var-root v (constantly (checked nm f sig tenv (arg-names v (count (:params sig)))
                                                      {:requires (compile (:requires c))
                                                       :ensures (compile (:ensures c))})))
               v))
           (for [[q sig] assumes
                 :let [v (assumed-var q)]
                 :when (and (var? v) (fn? @v) (not (contains? @originals v)))]
             (let [f @v]
               (swap! originals assoc v f)
               (alter-var-root v (constantly (checked q f sig tenv (arg-names v (count (:params sig)))
                                                      {:assumed true
                                                       :requires (get-in e [::components q :requires])})))
               v))
           (for [[v nm params test pred] recs
                 :when (not (contains? @originals v))]
             (let [f @v]
               (swap! originals assoc v f)
               (alter-var-root v (constantly (recommended nm params test pred f)))
               v))))))

(defn- unwrap! [vars]
  (doseq [v vars :when (contains? @originals v)]
    (alter-var-root v (constantly (get @originals v)))
    (swap! originals dissoc v)))

(defn instrument
  "Wrap every fn the spec signs with runtime checks and every helper with a
  recommendation. Undo with `unstrument`."
  ([spec-ns] (instrument spec-ns nil))
  ([spec-ns target]
   (let [e (entry spec-ns target)]
     (wrap! e)
     (:target e))))

(defn unstrument
  "Restore the fns `instrument` wrapped."
  ([spec-ns] (unstrument spec-ns nil))
  ([spec-ns target]
   (let [{:keys [target anns] :as e} (entry spec-ns target)]
     (unwrap! (concat
                (keep #(ns-resolve (the-ns target) %) (keys anns))
                (keep #(ns-resolve (the-ns (::ns e)) %) (keys (:recommends e)))))
     target)))

;; --- check ---------------------------------------------------------------------

(defn- format-failure [{:keys [law counterexample detail original trial seed error prover-bug proof explain found-by]}]
  (let [pad (apply max 0 (map (comp count str) (keys counterexample)))]
    (str (when prover-bug
           (str "writ bug: law `" law "` was proved (" proof ") but a test refutes it; "
                "please report this with the seed below.\n"))
         "law `" law "` fails"
         (if (seq counterexample)
           (str " for\n"
                (str/join "\n" (map (fn [[k v]] (str "  " k (apply str (repeat (- pad (count (str k))) " "))
                                                     " = " (pr-str v)))
                                    (sort-by (comp str key) counterexample))))
           "")
         "\n"
         (when explain (str "  " explain "\n"))
         (str/join "\n" (map (fn [[t v]] (str "  " (pr-str t) " => " v)) detail))
         (when error (str "  " error))
         (when (and original (not= original counterexample))
           (str "\n  (shrunk from " (pr-str original) ", failing on test " trial ")"))
         (case found-by
           :solver "\n  (found by the solver, when no test did, and confirmed by running the code)"
           :tie (str "\n  (found at an input where the order of tied items decides the result,"
                     " when no random test made such a tie)")
           (when seed (str "\n  (replay with {:seed " seed "})"))))))

(defn- format-stuck
  "Where a failed proof search got stuck, for a report: the goal it could
  not close, in which induction case, and the facts it had.  A lemma that
  proves the goal from those facts would close it."
  [stuck]
  (let [one (fn [{:keys [case goal facts]}]
              (str "\n  stuck" (when (seq case) (str " in " (str/join ", within " (reverse case))))
                   " on\n      " goal
                   (when (seq facts)
                     (str "\n    given\n" (str/join "\n" (map #(str "      " %) facts))))))]
    (str (apply str (map one (take 2 stuck)))
         (when (seq stuck)
           "\n  A lemma that proves such a goal from what it is given would close it."))))

(defn- unqualify-form
  "form with each namespace-qualified symbol shown by its name."
  [form]
  (walk/postwalk #(if (and (symbol? %) (namespace %)) (symbol (name %)) %) form))

(def ^:private thin-tests
  "Fewer trials than this meeting a law's hypothesis is a thin test."
  50)

(defn- abbreviated [x]
  (let [s (pr-str x)]
    (if (> (count s) 160) (str (subs s 0 157) "...") s)))

(defn quantifier-profile-text [law p]
  (let [qs (take 5 (reverse (sort-by :count (:quantifiers p))))]
    (str "\n  law `" law "` instantiation profile: " (:total p 0) " instantiations in "
         (:rounds p 0) " rounds"
         (when (:saturated p)
           "; stopped with instances pending at the cap: simplify the quantified test or its instantiation shape")
         (apply str
                (for [q qs]
                  (str "\n    " (:count q) " instantiations, generation " (:generation q)
                       ", view " (abbreviated (:view q)) ", fn " (abbreviated (:fn q))
                       (when (seq (:examples q)) (str ", keys " (abbreviated (:examples q))))
                       (when (:numeric-loop-warning q)
                         (str "; successive integer keys: review the instantiation shape for a matching loop"
                              " (a warning, not a verdict)"))))))))

(defn- report-head
  "The report's first line, and the problems the baseline already had."
  [{:keys [ok target spec baseline-problems]}]
  (str "writ.spec: " spec " against " target (if ok ": ok" ": FAILED")
       (when (seq baseline-problems) (str "\n\n" (str/join "\n" baseline-problems) "\n"))))

(defn- report-reuse
  "How many proved lemmas were on hand to reuse, and which were quarantined."
  [{:keys [reuse]}]
  (when reuse
    (str "\n  lemma reuse: " (:indexed reuse) " indexed, " (:candidates reuse)
         " candidates across " (:lookups reuse) " lookups"
         (apply str (for [{:keys [name message]} (:quarantined reuse)]
                      (str "\n  quarantined `" name "`: " message))))))

(defn- report-least-held
  "The fewest inputs that met a hypothesis among tested laws ts, if known."
  [ts]
  (some->> (seq (keep #(or (:held %) (some-> (:trials %) (- (or (:discarded %) 0)))) ts)) (apply min)))

(defn- report-tested-laws
  "The laws that were tested and not proved, after the proof count."
  [proof laws]
  (when-let [ts (seq (filter #(= :test (:evidence %)) laws))]
    (str (if (= :proved (:require proof))
           (str "; tested, not proved: " (str/join ", " (map :law ts)))
           ;; proof not asked: tested is what the spec wants
           (str "; tested (the spec asks for no proof): " (str/join ", " (map :law ts))))
         (when-let [n (report-least-held ts)]
           (str " (each on at least " n " inputs that met its hypothesis)")))))

(defn- report-proof-count
  "How many laws were proved, and how many of those for every input."
  [{:keys [proof laws]}]
  (when (and proof (pos? (:laws proof)))
    (str "\n  " (:proved proof) " of " (:laws proof) " laws proved"
         (when (and (:general proof) (pos? (:proved proof)))
           (str " (" (:general proof) " for every input, "
                (- (:proved proof) (:general proof)) " on particular values)"))
         (when (= :proved (:require proof)) " (the spec requires proof)")
         (report-tested-laws proof laws))))

(defn- report-profiles
  "The quantifier instantiation profile of each law that has one."
  [{:keys [laws]}]
  (apply str (for [{l :law p :profile} laws :when p]
               (quantifier-profile-text l p))))

(defn- report-silent-laws
  "Each law that, on its own, tells no wrong answer from the right one."
  [silent]
  (apply str (for [{:keys [law fns]} silent]
               (str "\n  law `" law "` tells none of " (str/join ", " (map #(str "`" % "`'s") fns))
                    " stand-ins from the real fn: on its own it holds of a constant or a"
                    " truncated answer too. Say what the result must be"))))

(defn- report-one-sided
  "Each clause a test saw come out one way only, so it tests one side of it."
  [laws]
  (apply str (for [{:keys [law one-sided trials evidence]} laws
                   :when (= :test evidence)
                   [a side] one-sided]
               (str "\n  law `" law "`: " (pr-str a) " was never " side " in " trials
                    " trials, nor at an input the solver found. A clause that never turns"
                    " tests one side only: build inputs that turn it, or drop it if it always holds"))))

(defn- report-thin-tests
  "Each tested law whose hypothesis seldom held, so its test says little."
  [laws]
  (apply str (for [{:keys [law held trials evidence]} laws
                   :when (and (= :test evidence) held trials (< held thin-tests))]
               (str "\n  law `" law "` is thinly tested: its hypothesis held in " held " of "
                    trials " trials. Build inputs that meet it: a refinement, or values"
                    " picked from the ones the law is about"))))

(defn- report-law-notes
  "What the spec's own laws leave untried: for whoever owns the spec."
  [{:keys [laws silent]}]
  (let [notes (str (report-silent-laws silent)
                   (report-one-sided laws)
                   (report-thin-tests laws))]
    (when (seq notes)
      (str "\n  notes on the spec's laws, for whoever owns the spec (not failures of the code):"
           notes))))

(defn- report-open-questions
  "The spec's open questions that block nothing."
  [{:keys [questions]}]
  (apply str (for [{:keys [id text blocking]} questions :when (not blocking)]
               (str "\n  open question `" id "`: " text))))

(defn- report-assumes
  "What every proof here rests on: the assumptions tested but not proved."
  [{assumed ::assumed}]
  (when-let [as (seq (remove :component assumed))]
    (str "\n  assumes, tested but not proved: "
         (str/join ", " (for [{f :fn sig :sig a :assumption} as]
                          (if f (str f " " (sig-str sig)) (str a)))))))

(defn- report-uses
  "Each spec this one uses: the laws it cites from it and the ones it skips."
  [{:keys [uses] assumed ::assumed}]
  (apply str (for [{d :spec n :imported sk :skipped} uses
                   :let [fs (keep #(when (= d (:component %)) (:fn %)) assumed)]]
               (str "\n  uses " d ": " n (if (= 1 n) " proved law" " proved laws") " to cite"
                    (when (seq fs)
                      (str "; its fns " (str/join ", " (map #(str "`" (name %) "`") fs))
                           " are taken at that spec: typed, held to their :requires where the code"
                           " calls them, and not unfolded in proofs here"))
                    (apply str (for [[l why] sk]
                                 (str "\n    law `" l "` of " d " is not imported, being unproved: " why)))))))

(defn- report-proved
  "Each lemma and law proved, and how."
  [{:keys [lemmas laws]}]
  (str (apply str (for [{l :lemma p :proof st :status} lemmas :when (= :proved st)]
                    (str "\n  lemma `" l "` proved " p)))
       (apply str (for [{l :law p :proof st :status u :assumptions-used} laws :when (= :proved st)]
                    (str "\n  law `" l "` proved " p
                         (when (seq u) (str "; assumes " (str/join ", " u))))))))

(defn- report-only-tested
  "Each law the spec lets off proof, and why."
  [{:keys [laws]}]
  (apply str (for [{l :law b :because st :status} laws :when b]
               (if (= :proved st)
                 (str "\n  law `" l "` is marked {:require :tested}, but it is now proved;"
                      " drop the marker so a regression is caught")
                 (str "\n  law `" l "` is only tested: " b)))))

(defn- report-explained-stuck
  "Where each tested law's proof search got stuck, when asked to explain."
  [{:keys [laws] explain ::explain}]
  (when explain
    (apply str (for [{l :law st :status stuck :stuck} laws :when (and (= :tested st) (seq stuck))]
                 (str "\n  law `" l "`'s proof search" (subs (format-stuck stuck) 2))))))

(defn- report-rejected
  "The impostors each fn's laws rejected, when the check passed."
  [{:keys [ok rejected]}]
  (when ok
    (apply str (for [{f :fn n :laws imps :rejected} rejected]
                 (str "\n  `" f "`: " n (if (= 1 n) " law, " " laws, ")
                      (count imps) " impostors rejected ("
                      (str/join ", " (for [[k c] (sort-by key (frequencies (map :kind imps)))]
                                       (str c " " (name k))))
                      ")")))))

(defn- report-call-shape
  "What the spec says a fn calls: layers gs as a map, or the exact fns."
  [gs]
  (cond
    (map? gs) (str/join "; " (concat
                               (when (seq (:through gs))
                                 [(str "goes through " (str/join ", " (:through gs)))])
                               (when (seq (:not gs))
                                 [(str "never reaches " (str/join ", " (:not gs)))])))
    (seq gs) (str "calls exactly " (str/join ", " gs))
    :else "calls nothing outside clojure.core"))

(defn- report-calls-checked
  "The call graph checked of each fn, when the check passed."
  [{:keys [ok calls]}]
  (when ok
    (apply str (for [{f :fn gs :calls} calls]
                 (str "\n  `" f "` " (report-call-shape gs))))))

(defn- report-flows-checked
  "Each flow checked, when the check passed."
  [{:keys [ok flows]}]
  (when ok
    (apply str (for [{f :fn cs :chains} flows, c cs]
                 (str "\n  flow of `" f "`: " c)))))

(defn- report-machines-checked
  "How many transitions of each machine were checked, when the check passed."
  [{:keys [ok machines]}]
  (when ok
    (apply str (for [{m :machine n :states k :events} machines]
                 (str "\n  machine `" m "`: " (* n k) " transitions checked")))))

(defn- report-graph-ok
  "What was checked of graph g, which passed."
  [{g :graph n :edges u ::unproved m ::obligations k ::steps run-n :runs held ::held}]
  (let [m (or m 0) u (or u 0) k (or k 0)
        edges (fn [k] (str k (if (= 1 k) " edge" " edges")))
        flow (- n m)]
    (str "\n  graph `" g "`: "
         (when run-n (str run-n " runs walked, "))
         (cond (zero? m) (str (edges n) ", data flow checked against the signatures")
               (zero? u) (str (edges m) " proved")
               :else (str (- m u) " of " (edges m) " proved"))
         (when (pos? k)
           (str ", each of " (if (= 1 m) "its " "their ") k (if (= 1 k) " step" " steps")
                " taken"))
         (when (and (pos? m) (pos? flow))
           (str ", " flow " more checked against the signatures"))
         (when (seq held)
           (str ", holding the invariant of " (str/join " and " (map pr-str held)))))))

(defn- report-graphs-ok
  "What was checked of each graph that passed."
  [{:keys [graphs]}]
  (apply str (for [{st :status :as g} graphs
                   :when (= :ok st)]
               (report-graph-ok g))))

(defn- report-static-error
  "The static check's error, when it failed."
  [{:keys [static]}]
  (when-not (:ok static) (str "\n\n" (:error static))))

(defn- report-failed-assumptions
  "Each assumption the code it is about does not meet."
  [{assumed ::assumed}]
  (apply str (for [{a :assumption why :why st :status :as r} assumed :when (= :failed st)]
               (str "\n\n"
                    (or why
                        (str/replace-first (format-failure (assoc r :law a))
                                           (str "law `" a "` fails")
                                           (str "assumption `" a "` does not hold of the code it is about")))
                    (when-not why
                      "\n  An assumption is a claim about code the spec does not check; fix the claim.")))))

(defn- report-problems
  "The check's problems, each in a paragraph of its own."
  [{:keys [problems]}]
  (apply str (map #(str "\n\n" %) problems)))

(defn- report-contradictions
  "Each pair of laws no code can meet together."
  [{contras ::contradictions}]
  (apply str (for [{[a b] :laws at :at c :call} contras]
               (str "\n\nlaws `" a "` and `" b "` cannot both hold: at "
                    (str/join ", " (for [[x v] at] (str x " = " (pr-str v))))
                    ", no value of " (pr-str (unqualify-form c)) " meets both, so no code passes them"
                    " together (the solver shows it, and its certificate is checked)."
                    "\n  Fixing the code cannot help; the spec's owner must say which law is meant."))))

(defn- report-blocking-questions
  "The spec's open questions that block the next piece of work."
  [{:keys [questions]}]
  (apply str (for [{:keys [id text blocking]} questions :when blocking]
               (str "\n\nthe spec is not finished: open question `" id "` blocks the next piece of work"
                    "\n  " text
                    "\n  Ask the spec's owner. Write the answer into the spec as laws or states,"
                    " then remove the question."))))

(defn- report-ambiguous
  "Each name both the spec and the target define."
  [{:keys [target] ambiguous ::ambiguous}]
  (apply str (for [{n :name :keys [where whose]} ambiguous]
               (str "\n\n`" n "` is defined by " where " and by " target
                    ", so a law cannot tell which one it means."
                    "\n  A law judges the code with the spec's own helpers, never the code's:"
                    "\n  rename " whose " `" n "`."))))

(defn- report-graph-missing
  "How to start a spec that declares no state graph."
  [{:keys [spec graph-missing]}]
  (when graph-missing
    (str "\n\n`" spec "` declares no state graph. A spec starts from the problem's states"
         " and the steps between them:"
         "\n  (graph name {:states {state Type ...} :edges {state {[fn ArgType ...] #{state ...}}}})"
         "\n  Its states are types, refinements most often; each edge is a fn, proved to take"
         "\n  its state into one of the states it names. A transition table can be a"
         "\n  `machine` instead.")))

(defn- report-failed-runs
  "The runs of graph g that broke it."
  [g runs-failed]
  (when (seq runs-failed)
    (str "\n\ngraph `" g "` breaks on its runs"
         (apply str (for [rf runs-failed]
                      (str "\n  " (:reason rf)
                           (when (:path rf)
                             (str "\n    walked " (str/join " -> " (map pr-str (:path rf)))))
                           "\n    (replay with {:seed " (:seed rf) "})"))))))

(defn- report-graph-failures
  "Each graph's errors, broken rules and failed runs."
  [{:keys [graphs]}]
  (apply str (for [{g :graph :keys [errors rules runs-failed]} graphs]
               (str (apply str (map #(str "\n\n" %) errors))
                    (when (seq rules)
                      (str "\n\ngraph `" g "` breaks its own rules"
                           (apply str (map #(str "\n  " %) rules))))
                    (report-failed-runs g runs-failed)))))

(defn- report-machine-failures
  "Each machine whose step does not follow its table, or whose table is broken."
  [{:keys [machines]}]
  (apply str (for [{m :machine st :status :keys [shown errors step]} machines
                   :when (= :failed st)]
               (str (when (seq shown)
                      (str "\n\nmachine `" m "`: `" step "` does not follow its table"
                           (apply str (map #(str "\n  " %) shown))))
                    (when (seq errors)
                      (str "\n\nmachine `" m "`: the table breaks its own constraints"
                           (apply str (map #(str "\n  " %) errors))))))))

(defn- report-layer-breach
  "How fn f's calls go around the layers the spec gives it."
  [f unreached reached]
  (str "\n\nthe call graph of `" f "` is not the one the spec gives"
       (apply str (for [g unreached]
                    (str "\n  `" f "` does not reach `" g "`, which the spec says it goes through")))
       (apply str (for [p reached]
                    (str "\n  `" f "` reaches `" (peek p) "`, which the spec says it never does: "
                         (str/join " -> " (cons f (rest p))))))
       "\n  Call through the layers the spec names instead of around them."))

(defn- report-call-mismatch
  "How fn f's calls differ from the exact calls gs the spec gives it."
  [f gs missing extra]
  (str "\n\nthe call graph of `" f "` is not the one the spec gives"
       (apply str (for [g missing]
                    (str "\n  `" f "` does not call `" g
                         "`, which the spec says it calls")))
       (apply str (for [g extra]
                    (str "\n  `" f "` calls `" g
                         "`, which the spec does not list")))
       "\n  the spec says `" f "` calls "
       (if (seq gs) (str "exactly " (str/join ", " gs)) "nothing outside clojure.core")
       ". Call through the layers the spec names instead of around them."))

(defn- report-call-failures
  "Each fn whose call graph is not the one the spec gives."
  [{:keys [calls]}]
  (apply str (for [{f :fn gs :calls :keys [error missing extra unreached reached]} calls
                   :when (or error (seq missing) (seq extra) (seq unreached) (seq reached))]
               (cond
                 error (str "\n\n" error)
                 (map? gs) (report-layer-breach f unreached reached)
                 :else (report-call-mismatch f gs missing extra)))))

(defn- report-flow-failures
  "Each fn whose flow is not the one the spec gives."
  [{:keys [flows]}]
  (apply str (for [{f :fn :keys [errors]} flows :when (seq errors)]
               (str "\n\nthe flow of `" f "` is not the one the spec gives"
                    (apply str (map #(str "\n  " %) errors))
                    "\n  Pass each step what the step before it returns; the spec names the path"
                    " the data takes."))))

(defn- report-breach-match
  "The match of a type breach in failed law r's detail: the target fn
  that returned a value outside its type, and that type."
  [r]
  (some (fn [[_ v]] (when (string? v)
                      (re-find #"Writ: `([^`]+)` returns ([^,]+), but returned" v)))
        (:detail r)))

(defn- report-failed-laws
  "Each failed law.  A target fn that returned a value outside its type is
  the fault to fix first: every law that ran into it fails because of it,
  so it is said once, with one of them, and the rest named after it."
  [{:keys [laws]}]
  (let [failed (filter #(= :failed (:status %)) laws)
        breach (fn [r] (second (report-breach-match r)))
        by-fn (group-by breach failed)]
    (str (apply str (for [[f rs] (sort-by (comp str key) (dissoc by-fn nil))
                          :let [ret (some #(nth (report-breach-match %) 2) rs)]]
                      (str "\n\n`" f "` returns values outside " ret ": fix it first; laws that fail"
                           " because of it: " (str/join ", " (sort (map (comp str :law) rs)))
                           "\n" (format-failure (first (sort-by (comp count pr-str :counterexample) rs))))))
         (apply str (map #(str "\n\n" (format-failure %)) (get by-fn nil))))))

(defn- report-lemma-failures
  "Each lemma that failed its tests, then each that holds but is not proved."
  [{:keys [lemmas]}]
  (str (apply str (for [{l :lemma :as lr} lemmas :when (= :failed (:status lr))]
                    (str "\n\n" (str/replace-first (format-failure (assoc lr :law l)) "law `" "lemma `")
                         "\n  A lemma must hold: it is a law about the code, written to help prove the spec.")))
       (apply str (for [{l :lemma why :unproved st :status} lemmas :when (#{:unproved :tested} st)]
                    (str "\n\nlemma `" l "` holds in its tests but is not proved"
                         "\n  the prover: " (or why "no proof found")
                         "\n  A lemma must be proved before a law may cite it: give it a hint,"
                         "\n  or a lemma of its own.")))))

(defn- report-unproved-termination
  "Each termination law not proved, and how to prove it."
  [{:keys [laws]}]
  (apply str (for [{l :law why :unproved st :status stuck :stuck term :termination} laws
                   :when (and term (= :unproved st))
                   :let [f (first (str/split (str l) #":"))]]
               (str "\n\nlaw `" l "` (termination) is not proved, and termination must be"
                    "\n  proved; testing cannot stand in for it"
                    "\n  the prover: " (or why "no proof found")
                    (format-stuck stuck)
                    "\n  State the fact it needs as a lemma in the proof namespace and cite it:"
                    "\n  (decreases-via " f " {:use [the-lemma]})   ; every call of `" f "`"
                    "\n  (hint " l " {:use [the-lemma]})   ; this call only"
                    "\n  or choose a :decreases measure in the linear fragment the solver proves directly."))))

(defn- report-unproved-law
  "Law l, tested but required to be proved, and how to prove it or say why not."
  [{l :law why :unproved need :require stuck :stuck g :graph}]
  ;; a graph's law is let off proof in the graph, by its state and step
  (let [[_ state step] (when g (str/split (str l) #":"))
        step (some-> step (str/replace #"[.#].*$" ""))]
    (str "\n\nlaw `" l "` is tested, not proved, and the "
         (if need "law" "spec") " requires proof"
         "\n  the prover: " (or why "no proof found")
         (format-stuck stuck)
         "\n  Prove it: state it in terms the prover models, or state the lemma"
         "\n  it needs as a law of its own.  If it cannot be proved yet, say why"
         (if (and g state step)
           (str " in the graph, and every report will show it:"
                "\n  (graph " g " {... :tested {[:" state " " step "] \"...\"}})")
           (str "\n  on the law, and every report will show it:"
                "\n  (law " l " {:require :tested :because \"...\"} ...)")))))

(defn- report-unproved-laws
  "Each law other than termination that is tested but required to be proved."
  [{:keys [laws]}]
  (apply str (for [{st :status term :termination :as r} laws
                   :when (and (= :unproved st) (not term))]
               (report-unproved-law r))))

(defn- report-suggestions
  "The hint or lemma suggested for each lemma and law, or why there is none."
  [{:keys [lemmas laws]}]
  (apply str (for [{sg :suggestion :as x} (concat lemmas laws) :when sg]
               (str "\n\n" (if (:lemma x) (str "lemma `" (:lemma x)) (str "law `" (:law x))) "` "
                    (cond
                      (:hint sg) (str "is proved with this hint in the proof namespace:\n  "
                                      (pr-str (:hint sg)))
                      (:lemma sg) (str "is proved with this lemma in the proof namespace; it passes"
                                       " its tests and the prover proves it:\n  " (pr-str (:lemma sg)))
                      :else (str "has no suggestion: " (:none sg)))))))

(defn- report-vacuous
  "Each law that says nothing of what the code does."
  [{:keys [laws]}]
  (apply str (map #(str "\n\nlaw `" (:law %) "` is vacuous: " (:why %)
                        ". A law must say what the code does.")
                  (filter #(= :vacuous (:status %)) laws))))

(defn- report-gaps
  "Each fn the spec does not pin down, and the stand-ins that pass its laws."
  [{:keys [gaps]}]
  (apply str (map (fn [{f :fn [s & more] :survivors}]
                    (str "\n\nthe spec does not pin down `" f "`: every law still holds when it "
                         s
                         (when (seq more)
                           (apply str (map #(str "\n  or when it " %) more)))
                         "\n  State what `" f "` must do, so that a law rejects this."))
                  gaps)))

(defn- report-off-graph
  "The fns no graph or machine steps through, when the check passed."
  [{:keys [ok off-graph]}]
  (when (and ok (seq off-graph))
    (str "\n  not a step of any graph or machine: " (str/join ", " off-graph))))

(defn- report-unspecified
  "Each public fn the spec gives no signature."
  [{:keys [unspecified]}]
  (apply str (for [f unspecified]
               (str "\n\n`" f "` is public, but the spec gives it no signature, so nothing"
                    " checks it.\n  Sign it with `ann` if the plan has it; if it is a helper,"
                    " make it private with defn-."))))

(defn format-report
  "The report as text for an agent or a person: what failed and why."
  [report]
  (str (report-head report)
       (report-reuse report)
       (report-proof-count report)
       (report-profiles report)
       (report-law-notes report)
       (report-open-questions report)
       (report-assumes report)
       (report-uses report)
       (report-proved report)
       (report-only-tested report)
       (report-explained-stuck report)
       (report-rejected report)
       (report-calls-checked report)
       (report-flows-checked report)
       (report-machines-checked report)
       (report-graphs-ok report)
       (report-static-error report)
       (report-failed-assumptions report)
       (report-problems report)
       (report-contradictions report)
       (report-blocking-questions report)
       (report-ambiguous report)
       (report-graph-missing report)
       (report-graph-failures report)
       (report-machine-failures report)
       (report-call-failures report)
       (report-flow-failures report)
       (report-failed-laws report)
       (report-lemma-failures report)
       (report-unproved-termination report)
       (report-unproved-laws report)
       (report-suggestions report)
       (report-vacuous report)
       (report-gaps report)
       (report-off-graph report)
       (report-unspecified report)))

(def ^:private writ-sources
  "The sources a proof depends on, beside the code and the spec: writ's
  own translation, prover and solver."
  ["writ/lower.clj" "writ/types.clj" "writ/norm.clj" "writ/data.clj" "writ/spec.clj"
   "writ/prove.clj" "writ/prove/term.clj" "writ/prove/rewrite.clj"
   "writ/prove/rewrite/rules.clj" "writ/prove/rewrite/linear.clj" "writ/prove/rewrite/known.clj"
   "writ/prove/rewrite/maps.clj" "writ/prove/translate.clj"
   "writ/prove/scheme.clj" "writ/prove/check.clj" "writ/prove/smt.clj" "writ/prove/symbolic.clj"
   "writ/prove/symbolic/value.clj" "writ/prove/symbolic/coll.clj" "writ/prove/symbolic/fns.clj"
   "writ/prove/symbolic/evaluate.clj"
   "writ/solve.clj" "writ/solve/pre.clj" "writ/solve/search.clj" "writ/solve/simplex.clj" "writ/solve/lra.clj" "writ/rng.clj"
   "writ/solve/cdcl.clj" "writ/solve/cert.clj" "writ/work.clj"])

(def ^:private writ-version
  "Which writ made a cache: each source by name, length and hash.  A cache
  holds it, and a key the contracts are kept by, so it is short."
  (delay (pr-str (mapv (fn [src]
                         (let [text (or (some-> (io/resource src) slurp) "")]
                           [src (count text) (hash text)]))
                       writ-sources))))

(defn- spit-whole!
  "Write text to file f whole: to a file of its own first, then renamed
  over f, so two checks writing one cache at once leave one of their
  files, never the two run together, and a reader never sees half of one."
  [f text]
  (let [f (io/file f)
        parent (or (.getParentFile f) (io/file "."))
        tmp (io/file parent (str (.getName f) "." (java.util.UUID/randomUUID) ".tmp"))]
    (try (spit tmp text)
         (when-not (.renameTo tmp f)
           (throw (ex-info (str "could not write " f) {})))
         (finally (when (.exists tmp) (.delete tmp))))))

(defn- cache-file
  "One file per spec and target: a spec checked against several
  implementations keeps a cache for each."
  [dir [spec-ns target]]
  (io/file dir (str spec-ns "--" target ".edn")))

(defn- traces-file
  "The traces of a cache, in a file of their own: most of its bytes, read
  for cached-success replay as well as cache misses."
  [dir [spec-ns target]]
  (io/file dir (str spec-ns "--" target ".traces.edn")))

(defn- read-cache
  "The map in cache file f, when it was made by this writ, else nil."
  [f version]
  (try (when (.exists f)
         (let [c (edn/read-string (slurp f))]
           (when (= version (:version c)) c)))
       (catch Throwable _ nil)))

(defn- load-proofs
  "The proof cache for a spec and target, when it was made by this writ:
  {:laws {key result}}, or empty.  A law's key holds everything its proof
  can rest on -- the law, its hint, the lemmas it may cite, and the
  definitions it reaches, whole -- so a result is never taken for a
  different law or different code."
  [dir spec-ns version]
  {:laws (or (:laws (read-cache (cache-file dir spec-ns) version)) {})})

(defn- load-traces
  "The cached traces of a spec and target, {law trace}, or empty.  A trace
  is only a candidate: the checker replays it against the code as it is
  now."
  [dir spec-ns version]
  (or (:traces (read-cache (traces-file dir spec-ns) version)) {}))

(defn- save-proofs!
  "Keep the laws' results, and the traces when they were read or added."
  [dir spec-ns version cache traces]
  (try (.mkdirs (io/file dir))
       (spit-whole! (cache-file dir spec-ns) (pr-str (assoc cache :version version)))
       (when traces
         (spit-whole! (traces-file dir spec-ns) (pr-str {:version version :traces traces})))
       (catch Throwable _ nil)))

(defn- canonical-names
  "t with the names translation makes up -- loop definitions and their
  locals, numbered as they were made -- renumbered in the order they
  appear in t, so editing an earlier fn does not change a later one's."
  [t]
  (let [made? #(and (symbol? %) (re-find #"(%|\$loop)\d+$" (name %)))
        order (distinct (filter made? (tree-seq coll? seq t)))
        ren (zipmap order (map-indexed (fn [i s] (symbol (str "n%" i))) order))]
    (walk/postwalk #(if (made? %) (get ren % %) %) t)))

(defn- reach
  "The definitions law prop reaches, each once, in the order a walk from
  the prop meets them, and the plain data of the names it refers to: all
  its proof can read of the code."
  [ds prop]
  (let [syms (filter symbol? (tree-seq coll? seq prop))
        calls (fn [d] (keep #(when (and (vector? %) (contains? #{:app :dfn} (first %))) (second %))
                            (tree-seq coll? seq (:body d))))]
    (loop [todo (vec (filter #(contains? ds %) syms)), seen #{}, out []]
      (if-let [f (first todo)]
        (if (contains? seen f)
          (recur (subvec todo 1) seen out)
          (recur (into (subvec todo 1) (calls (get ds f))) (conj seen f) (conj out [f (get ds f)])))
        [(canonical-names out)
         (vec (for [x (distinct syms)
                    :when (and (namespace x) (not (contains? ds x)))
                    :let [v (try (resolve x) (catch Throwable _ nil))]
                    :when (and (var? v) (bound? v) (not (fn? @v)))]
                [x @v]))]))))

(defn- cached-contracts
  "The contracts proved for target, keyed on the same writ, code, signatures
  and data. Cached rules are never taken as evidence: their traces are
  replayed, or the contracts are proved again when a trace is absent or wrong."
  [dir target key prove]
  (let [f (when dir (io/file dir (str "contracts--" target ".edn")))
        traces (try (when (and f (.exists f))
                      (let [c (edn/read-string (slurp f))]
                        (when (= key (:key c)) (:traces c))))
                    (catch Throwable _ nil))
        result (prove {:traces traces})
        data (assoc result :key key)]
    ;; kept only when it reads back as itself
    (when f
      (try (let [text (pr-str data)]
             (when (= data (edn/read-string text))
               (.mkdirs (io/file dir))
               (spit-whole! f text)))
           (catch Throwable _ nil)))
    result))

(defn- completed
  "A solver's values for bindings bs, a record it gave only the keys its
  formula reads filled from a value of the record's type.  What it fills
  is checked like the rest, by the type and by running the law."
  [ctx bs cex]
  (when cex
    (merge cex
           (into {} (for [[x t] bs
                          :let [v (get cex x)]
                          :when (and (map? v) (not (conforms? t v (:tenv ctx))))
                          :let [g (try (gen/generate (type->gen t (:tenv ctx)) 0 (hash v))
                                       (catch Throwable _ nil))]
                          :when (map? g)]
                      [x (merge g v)])))))

(defn- refuted
  "The law's failure at the counterexample the solver found, confirmed by
  running the law there; nil when there is none, running it holds, or it
  is no value of the law's types.  The prover reads a refinement inside a
  record as its base type, so its model may pick a value the refinement
  rules out, a role no user has: a law says nothing there."
  [ctx r cex]
  (when cex
    (let [[bs body] (leading-foralls (:prop r))
          vars (mapv first bs)
          cex (completed ctx bs cex)]
      (when (and (every? #(contains? cex %) vars)
                 (every? (fn [[x t]] (conforms? t (get cex x) (:tenv ctx))) bs))
        (let [res (try (holds (assoc ctx :vars vars) body cex)
                       (catch Throwable _ nil))]
          (when (= :fail (:result res))
            (-> r
                (dissoc :unproved :trials :discarded)
                (assoc :status :failed :counterexample (select-keys cex vars)
                       :detail (:detail res) :found-by :solver))))))))

(defn- refine->defn
  "A refine form read as the defn of its predicate, which it defines."
  [f]
  (if (head? f "refine")
    (let [[_ nm [v _] pred] f]
      (list 'defn (symbol (str nm "?")) [v] pred))
    f))

(defn- erase-law
  "A law for the prover: each binder of a refined type ranges over the
  base type instead, with the refinement as a hypothesis."
  [prop refs spec-ns]
  (let [[bs body] (leading-foralls prop)
        gs (vec (keep (fn [[x t]] (guard t x refs spec-ns)) bs))]
    ;; a refinement with nothing to guard, (refine Account [a {...}] true), is
    ;; still erased: the prover reads base types, a refinement's name it does not
    (reduce (fn [acc [x t]] (list 'forall [x (erase t refs)] acc))
            (if (empty? gs) body (list '=> (if (next gs) (cons 'and gs) (first gs)) body))
            (reverse bs))))

(defn- thrown? [r]
  (or (:error r) (some (fn [[_ v]] (str/starts-with? (str v) "threw:")) (:detail r))))

(def ^:private alpha= proposition/alpha=)

(defn- assumed-names
  "name -> qualified name for the assumed fns, as a namespace with these
  aliases and refers names them: alias-qualified, referred, or in full."
  [{:keys [aliases refers] :as names} assumed]
  (merge (into {} (for [q assumed] [q q]))
         ;; a clojure.core fn the prover does not model, by its plain name
         ;; where the namespace reads it as core's; one it models keeps its
         ;; model
         (into {} (for [q assumed
                        :when (and (= "clojure.core" (namespace q))
                                   (not (contains? writ.prove.translate/core-fns (symbol (name q))))
                                   (core-name? names (symbol (name q))))]
                    [(symbol (name q)) q]))
         (into {} (for [[a lib] aliases, q assumed :when (= (str lib) (namespace q))]
                    [(symbol (str a) (name q)) q]))
         (into {} (for [[r q] refers :when (contains? assumed q)] [r q]))
         (into {} (for [q assumed :when (l/host-member? q)]
                    [(symbol (str "java.lang." (namespace q)) (name q)) q]))))

(defn- project-lib?
  "lib is a project namespace, not clojure's or jolt's."
  [lib]
  (not (re-find #"^(clojure|jolt)\." (str lib))))

(defn- defn-names-in
  "The names lib's source defines with defn or defn-, empty when it has
  no source on the classpath."
  [lib]
  (set (for [f (try (book/read-forms (source-url lib)) (catch Throwable _ nil))
             :when (and (seq? f) (contains? '#{defn defn-} (first f)))]
         (second f))))

(defn- lib-ref-map
  "Each alias-qualified or referred name a namespace with names uses, and
  each name it may give an assumed fn, to the fn it names."
  [{:keys [aliases refers] :as names} assumed]
  (merge
    (into {} (for [[a lib] aliases :when (project-lib? lib)
                   f (defn-names-in lib)]
               [(symbol (str a) (str f)) (symbol (str lib) (str f))]))
    (into {} (for [[r q] refers :when (project-lib? (symbol (namespace q)))] [r q]))
    (assumed-names names assumed)))

(defn- ns-lib-pair
  "{:pair [n forms refers] :deps [lib ...]} for namespace n, deps the
  project namespaces it requires, or nil when n has no source with an ns
  form."
  [n assumed]
  (let [forms (try (book/read-forms (source-url n)) (catch Throwable _ nil))
        nsf (first (filter #(head? % "ns") forms))]
    (when nsf
      (let [{:keys [aliases refers] :as names} (ns-names nsf)
            libs (distinct (concat (vals aliases) (map (comp symbol namespace) (vals refers))))]
        ;; an assumed fn has no definition here, whatever its source
        ;; says: a component is read through its spec, not its code
        {:deps (filter project-lib? libs)
         :pair [n (vec (remove #(and (seq? %) (contains? '#{defn defn-} (first %))
                                     (contains? assumed (symbol (str n) (str (second %)))))
                               forms))
                (lib-ref-map names assumed)]}))))

(defn- lib-pairs
  "The target and the project namespaces it requires, transitively, as
  prover pairs [ns forms refers]: refers maps each alias-qualified or
  referred name a namespace uses to the fn it names.  A required namespace
  whose source is not on the classpath -- clojure.core's, jolt's, a
  library's jar -- is left out, and a call into it stays outside, unless
  the spec assumes it: an assumed fn, named any way a namespace may name
  it, is a call the prover keeps, with no definition to unfold."
  ([target] (lib-pairs target #{}))
  ([target assumed]
  (loop [todo [target], seen #{}, out []]
    (if-let [n (first todo)]
      (let [p (when-not (contains? seen n) (ns-lib-pair n assumed))]
        (if p
          (recur (concat (rest todo) (:deps p)) (conj seen n) (conj out (:pair p)))
          (recur (rest todo) (conj seen n) out)))
      out))))

(defn- hint-candidates
  "Hints to try on a law over variables vs, cheapest first: induction on
  each, then with one or all of the others free in the hypothesis, each
  strategy on its own, and more fuel.  A hint's :use is kept."
  [vs hint]
  (let [keep-use #(merge (select-keys hint [:use]) %)]
    (distinct
      (map keep-use
           (concat (for [v vs] {:induct v})
                   (for [v vs, w vs :when (not= v w)] {:induct v :vary [w]})
                   (for [v vs :when (< 2 (count vs))] {:induct v :vary (vec (remove #{v} vs))})
                   [{:strategy :symbolic} {:strategy :induction} {:strategy :rewriting}]
                   [{:fuel 80000}])))))

(defn- candidate-lemma-form
  "A lemma candidate as a forall form: its goal under its hypotheses."
  [{:keys [bindings hyps goal]}]
  (list 'forall (vec (mapcat identity bindings))
        (if (seq hyps) (list '=> (if (next hyps) (cons 'and hyps) (first hyps)) goal) goal)))

(defn- stuck-lemma
  "A lemma for law r from raw, the goals its proof search got stuck on:
  the first candidate that passes its tests, is proved, and proves r,
  before spent? says the budget is gone.  prove counts each attempt."
  [r lemmas raw ctx rets prove spent?]
  (let [cands (take 8 (prover/lemma-candidates raw rets))
        named (symbol (str (:law r) "-needs"))]
    (first
      (for [c cands
            :while (not (spent?))
            :let [form (candidate-lemma-form c)
                  prop (desugar form)
                  t (test-law ctx {:name named :prop prop} {:trials 100 :seed 1 :max-size 30})]
            :when (contains? #{:tested :evaluated} (:status t))
            :when (:proved (prove {:prop prop :lemma true :law named} lemmas nil))
            :when (:proved (prove r (conj lemmas {:name named :prop prop}) nil))]
        form))))

(defn- suggest-proof
  "For a law that is tested and not proved, a hint that proves it, or a
  lemma: {:hint (hint ...)} or {:lemma (lemma ...)}, or {:none why}.  A
  lemma comes from the goals the search got stuck on; it is offered only
  once it has passed its tests, been proved itself, and proved the law.
  Nothing is added to the spec: the proof namespace stays the record."
  [r lemmas attempt** ctx rets hint
   {:keys [budget reuse-context reuse-index reuse] :or {budget 40 reuse true}}]
  (let [vs (mapv first (first (leading-foralls (:prop r))))
        tries (atom 0)
        spent? #(>= @tries budget)
        prove #(do (swap! tries inc) (attempt** %1 %2 nil %3))
        by-name (into {} (map (juxt :name identity)) lemmas)
        reuse-index (when reuse
                      (or reuse-index (when reuse-context (reuse/index lemmas reuse-context))))
        candidates (when reuse-index
                     (reuse/candidates reuse-index (:prop r)
                                       {:allowed-assumptions
                                        (set (mapcat :assumptions-used lemmas))}))
        ranked (mapv :name candidates)
        ranked-pool (vec (keep by-name ranked))
        try-hints (fn [pool]
                    (first (for [h (hint-candidates vs hint)
                                 :while (not (spent?))
                                 :let [pr (prove r pool h)]
                                 :when (:proved pr)]
                             [h pr])))
        ranked-result (when (seq ranked-pool) (try-hints ranked-pool))
        _ (when-not ranked-result (reset! tries 0))
        by-hint (or ranked-result (try-hints lemmas))]
    (if by-hint
      (let [[h pr] by-hint
            h (cond-> (dissoc h :use)
                (seq (:lemmas pr)) (assoc :use (vec (:lemmas pr))))]
        {:hint (list 'hint (:law r) h)
         :reuse-candidates (count ranked)})
      (let [raw (:stuck-raw (attempt** r lemmas nil))
            found (stuck-lemma r lemmas raw ctx rets prove spent?)]
        (if found
          {:lemma (list 'lemma (symbol (str (:law r) "-needs")) found)
           :reuse-candidates (count ranked)}
          {:none (if (spent?) (str "none found within " budget " attempts") "none found")
           :reuse-candidates (count ranked)})))))

(def ^:private ^:dynamic *using*
  "The specs being checked for a spec that uses them, to refuse a cycle."
  #{})

(declare check)

(defn- imports-of
  "What spec-ns imports from the specs its :uses names: {:lemmas [{:name
  :prop}] :tenv :report [{:spec :imported :skipped}]}.  Each is checked
  (from its cache when that holds); a law of one that is proved is a
  lemma here, erased and qualified as it was there, and one only tested
  is not."
  [spec-ns e opts]
  (let [deps (:uses e)]
    (when (some #(contains? (conj *using* spec-ns) %) deps)
      (fail! "`" spec-ns "` uses " (pr-str (vec (filter #(contains? (conj *using* spec-ns) %) deps)))
             ", which uses it back: specs may not use each other in a cycle"))
    (reduce (fn [acc dep]
              (let [r (binding [*using* (conj *using* spec-ns)]
                        (check dep (-> (select-keys opts [:cache :cache-dir :seed :fuel :require])
                                       ;; what this spec's laws reach in the
                                       ;; component is noted by this check
                                       (assoc :adequacy false :coverage false))))
                    proved (::proved-props r)
                    de (get @registry dep)
                    ;; a law that holds but is closed, or only witnessed, has
                    ;; nothing to instantiate: only an unproved forall is missed
                    skipped (vec (for [l (:laws r) :when (contains? #{:tested :unproved :failed} (:status l))]
                                   [(:law l) (or (:unproved l) (name (:status l)))]))]
                (-> acc
                    (update :lemmas into proved)
                    (update :tenv merge (type-env-of de dep))
                    (update :evidence into (when-let [ev (::proof-evidence r)] [ev]))
                    (update :report conj {:spec dep :imported (count proved) :skipped skipped})
                    ;; what is built on a component that fails its own spec stands on nothing
                    (cond-> (not (:ok r))
                      (update :failed conj
                              (str "the spec builds on " dep ", which fails its own check; fix it first:\n"
                                   (str/join "\n" (map #(str "    " %) (str/split-lines (str (:message r)))))))))))
            {:lemmas [] :tenv {} :evidence [] :report []}
            deps)))

(defn- proof-loops
  "The laws a loop's certificates prove, by the ensures law each
  answers: {law {:proofs :replay}}."
  [opts]
  (into {}
        (for [[f proofs] (::loop-proofs opts)
              :when (:exit proofs)]
          [(symbol (str f ":ensures"))
           {:proofs proofs :replay (get-in opts [::loop-evidence f])}])))

(defn- proof-libs+refers
  "The target's dependencies, which a spec helper or a law may call
  through the spec's own aliases: [libs spec-forms refers]."
  [opts target spec-ns assumed]
  (let [libs (lib-pairs target (set (keys (:sigs assumed))))
        spec-forms (book/read-forms (source-url spec-ns))
        {:keys [aliases] :as names} (ns-names (first (filter #(head? % "ns") spec-forms)))
        ;; a spec built on: its refinements and helpers, its
        ;; target's fns named as the assumptions here name them
        used (vec (for [d (::uses opts)
                        :let [fs (try (book/read-forms (source-url d)) (catch Throwable _ nil))]
                        :when fs]
                    [d (mapv refine->defn fs)
                     (assumed-names (ns-names (first (filter #(head? % "ns") fs)))
                                    (set (keys (:sigs assumed))))]))
        libs (into libs used)]
    [libs spec-forms
     (merge
       (into {} (for [[a lib] aliases
                      [n fs] libs :when (= n lib)
                      f fs :when (and (seq? f) (contains? '#{defn defn-} (first f)))]
                  [(symbol (str a) (str (second f))) (symbol (str lib) (str (second f)))]))
       (assumed-names names (set (keys (:sigs assumed)))))]))

(defn- plain-sig
  "A signature with its params and ret as plain types."
  [sig]
  {:params (mapv plain (:params sig)) :ret (plain (:ret sig))})

(defn- proof-definitions
  "The definitions the prover reads: the target's dependencies', the
  spec's, and a proof namespace's own."
  [{:keys [target spec-ns proof-ns sigs]} [libs spec-forms spec-refers]]
  (prover/definitions
    (cond-> (conj libs [spec-ns (mapv refine->defn spec-forms) spec-refers])
      ;; a proof namespace's own defns, reading the
      ;; target's fns it refers by their plain names --
      ;; the fns of the target checked, when a stand-in
      ;; is checked in place of the spec's own
      proof-ns (conj [proof-ns (book/read-forms (source-url proof-ns))
                      (into {} (for [[k v] (ns-refers (the-ns proof-ns))
                                     :when (contains? (set [target (:target (get @registry spec-ns))])
                                                      (ns-name (:ns (meta v))))]
                                 [k (symbol (name target) (name k))]))]))
    sigs))

(defn- proof-contracts
  "What each signed fn returns, proved from its code once (or read from
  the cache), with each assumed signature taken at its word."
  [{:keys [cache-dir target sigs tenv assumed-sigs]} ds]
  (let [evidence (cached-contracts
                  cache-dir target
                  [@writ-version (book/read-forms (source-url target)) sigs tenv]
                  (fn [options]
                    (prover/prove-contracts
                     (merge {:defs ds :tenv tenv :sigs sigs} options))))]
    (update evidence :rules into
            ;; an assumed signature is taken at its word
            (prover/contract-rules tenv assumed-sigs))))

(defn- proof-state
  "What the passes of prove-laws share: their inputs, the signatures and
  definitions the prover reads (each made when first needed), the proofs
  cached before, and the atoms the passes fill."
  [{:keys [opts target spec-ns tenv anns refs] :as in}]
  (let [assumed (::assumed opts)
        st (assoc in
                  :proof-ns (::proof-ns opts)
                  :loops (proof-loops opts)
                  :assumed assumed
                  :libs+refers (delay (proof-libs+refers opts target spec-ns assumed)))
        anns (into {} (map (fn [[k sig]] [k (erase sig refs)])) anns)
        assumed-sigs (into {} (for [[q sig] (:sigs assumed)]
                                [q (plain-sig (erase sig refs))]))
        st (assoc st
                  :anns anns
                  :assumed-sigs assumed-sigs
                  :sigs (into assumed-sigs
                              (for [[nm sig] anns]
                                [(symbol (str target) (str nm)) (plain-sig sig)])))
        st (assoc st :defs (delay (proof-definitions st @(:libs+refers st))))
        ;; what each signed fn returns, proved from its code once: the
        ;; laws' lemmas are instantiated only at terms of their types
        cache-dir (when-not (= false (:cache opts)) (or (:cache-dir opts) ".writ-cache"))
        st (assoc st :cache-dir cache-dir)
        st (assoc st :contracts (delay (proof-contracts st (first @(:defs st)))))
        assumption-contracts (into {}
                                   (for [[q sig] assumed-sigs
                                         r (prover/contract-rules tenv {q sig})]
                                     [(:name r) q]))
        ;; a proof found before, from the same law, lemmas and the code it
        ;; reaches, by the same writ, is the same proof
        cached (atom (if cache-dir (load-proofs cache-dir [spec-ns target] @writ-version) {:laws {}}))
        ;; traces are read for cached-success replay and cache misses
        traces (delay (atom (if cache-dir (load-traces cache-dir [spec-ns target] @writ-version) {})))
        defs (:defs st)]
    (assoc st
           :assumption-contracts assumption-contracts
           :cached cached
           :traces traces
           :fresh (atom false)
           ;; each law's last failed search, by law-id: {:lemmas :result}
           :searched (atom {})
           :evidence (atom [])
           ;; the definitions a law or lemma reaches, by name
           :fns-of (memoize (fn [prop] (set (map first (first (reach (first @defs) prop))))))
           :init (into (vec (::imports opts))
                       (map (fn [{:keys [name] :as lemma}]
                              (assoc lemma :assumptions-used
                                     [(str "assume." spec-ns "/" name)]))
                            (:lemmas assumed))))))

(defn- law-prover-args
  "What prover/prove-law is given to prove law r from lemmas, replaying
  replay, steered by hint or else the law's own."
  [{:keys [opts refs spec-ns sigs contracts defs tenv target libs+refers assumption-contracts
           assumed assumed-sigs ctx]}
   r lemmas replay hint]
  (let [[ds own] @defs
        hint (or hint (get (::hints opts) (:law r)))]
    {:prop (erase-law (:prop r) refs spec-ns)
     :replay replay
     :prover (:prover opts)
     :hint hint
     :fuel (or (:fuel hint) (:fuel opts))
     :total (:total r)
     :allow-vacuous (:termination r)
     :lemma (:lemma r)
     :sigs sigs :contracts (:rules @contracts)
     :defs ds :tenv tenv
     :target target :spec-ns spec-ns :own (merge own (nth @libs+refers 2))
     :assumption-contracts assumption-contracts
     :assumption-lemmas (set (map :name (:lemmas assumed)))
     ;; a lemma's types erased as the law's are, so a
     ;; refinement in both is the same base type
     :lemmas (mapv #(update % :prop erase-law refs spec-ns) lemmas)
     :rets (into {} (for [[f sig] sigs] [f (:ret sig)]))
     ;; what an assumed fn returns is taken at its word: a
     ;; component's by the spec that checks it
     :trusted-rets (into {} (for [[f sig] assumed-sigs] [f (:ret sig)]))
     :component-requires (into {} (for [[q c] (::components opts)
                                        :let [form (get-in c [:requires :form])]
                                        :when form]
                                    [q {:params (vec (second form)) :body (nth form 2)}]))
     :guards (set (for [[_ r] refs] (symbol (str spec-ns) (str (:pred-name r)))))
     ;; a law a test refuted is tried only to catch a
     ;; prover that would prove it: briefly
     :sym-budget (when (= :failed (:status r)) 500)
     ;; a law its tests passed, which the
     ;; solver's counterexample may refute
     :refutes? (when (= :tested (:status r))
                 #(some? (refuted ctx r %)))
     :counterexample-only (:counterexample-only r)
     :profile (:profile opts)}))

(defn- attempt-law
  "One search for a proof of law r; a prover that throws has not proved it."
  [st r lemmas replay & [hint]]
  (try (prover/prove-law (law-prover-args st r lemmas replay hint))
       (catch Throwable e
         {:proved false :reason (str "the prover failed: " (ex-message e))})))

(defn- merged-asked
  "What a lemma would need to change either of two failed searches."
  [pr pr2]
  (when (and (:asked pr) (:asked pr2))
    {:terms (into (:terms (:asked pr)) (:terms (:asked pr2)))
     :no-recursion (or (:no-recursion (:asked pr))
                       (:no-recursion (:asked pr2)))}))

(defn- attempt-law-total
  "A search for a proof of law r, and when a total law is not proved, one
  of its landing alone."
  [st r lemmas replay]
  ;; that a step never throws is proved only by running it
  ;; symbolically, which a recursive fn defeats; its landing is
  ;; then proved by any strategy, and the report says the rest
  ;; was tested
  (let [pr (attempt-law st r lemmas replay)]
    (if (or (:proved pr) (not (:total r)))
      pr
      (let [pr2 (attempt-law st (dissoc r :total) lemmas replay)]
        (if (:proved pr2)
          (update pr2 :summary str
                  ", and it threw on no test (that it never throws is not proved)")
          (assoc pr :asked (merged-asked pr pr2)))))))

(defn- law-proof-args
  "The prover's arguments for law r that its proof's evidence records."
  [st r lemmas]
  (select-keys (law-prover-args st r lemmas nil nil)
               [:prop :defs :tenv :own :sigs :contracts :lemmas :rets
                :trusted-rets :component-requires :guards :hint :fuel :total :allow-vacuous :lemma :target
                :spec-ns :assumption-contracts :assumption-lemmas]))

(defn- search-repeats?
  "Would law r, citing lemmas, search as its last failed search (prior,
  citing before) did: no lemma dropped and none added that it asked for."
  [{:keys [refs spec-ns] :as st} r lemmas before prior]
  (and prior (every? (set lemmas) before)
       (not (prover/lemmas-matter?
              (:asked prior)
              (map #(update % :prop erase-law refs spec-ns)
                   (remove (set before) lemmas))
              (try (law-prover-args st r lemmas nil nil)
                   (catch Throwable _ nil))))))

(defn- search-law
  "Law r's result from a search, keyed k in the cache: a cached success
  replayed, a failed search that would only repeat, or a new search."
  [{:keys [opts searched cached traces] :as st} law-id r lemmas k]
  (let [{before :lemmas prior :result} (get @searched law-id)
        cached-success? (:proved (get-in @cached [:laws k]))
        same-search? (search-repeats? st r lemmas before prior)
        profiles (when (:profile opts) (atom nil))
        pr (binding [sym/*profile* profiles]
             (cond
               cached-success? (assoc (attempt-law-total st r lemmas (get @@traces law-id)) :cached true)
               same-search? prior
               :else (attempt-law-total st r lemmas (get @@traces law-id))))]
    (cond-> pr (and profiles @profiles) (assoc :profile @profiles))))

(defn- attempt-law-cached
  "Law r's proof result citing lemmas, from the cache when it holds a
  failed search, and else searched and noted in the cache."
  [{:keys [opts tenv sigs contracts defs cached traces searched fresh] :as st} r lemmas]
  (let [law-id (pr-str [(:prop r) (get (::hints opts) (:law r)) (:total r)])
        k (pr-str [(:prop r) (get (::hints opts) (:law r)) (:total r) lemmas (:fuel opts) (:prover opts)
                   (reach (first @defs) (:prop r)) tenv sigs (:rules @contracts)])]
    (or (when-let [pr (get-in @cached [:laws k])]
          (when-not (:proved pr) (assoc pr :cached true)))
        ;; a search that failed is kept too: it can only
        ;; say "not proved", and a counterexample in it is
        ;; run on the code again before it is believed.
        ;; A cached success is only a trace candidate: the
        ;; checker must replay it on every check.
        (let [pr (search-law st law-id r lemmas k)]
          (when (and (not (:proved pr)) (:asked pr))
            (swap! searched assoc law-id {:lemmas lemmas :result pr}))
          (swap! cached assoc-in [:laws k]
                 (select-keys pr [:proved :summary :lemmas :reason :counterexample :stuck]))
          (when (:trace pr) (swap! @traces assoc law-id (:trace pr)))
          (reset! fresh true)
          pr))))

(defn- meeting-input
  "An input of law r's bindings bs that meets h, from the solver: a
  counterexample to its negation, run to confirm it; one apart from each
  input in seen."
  [{:keys [ctx] :as st} r bs h seen]
  (let [vars (mapv first bs)
        apart (for [w seen] (cons 'or (for [x vars] (list 'not= x (get w x)))))
        h* (if (seq apart) (list* 'and h apart) h)
        none (reduce (fn [p [x t]] (list 'forall [x t] p)) (list 'not h*) (reverse bs))
        cex (completed ctx bs (:counterexample (attempt-law st {:law (:law r) :prop none :counterexample-only true} [] nil)))]
    (when (and cex (every? #(contains? cex %) vars)
               (every? (fn [[x t]] (conforms? t (get cex x) (:tenv ctx))) bs)
               (= :pass (:result (try (holds (assoc ctx :vars vars) h* cex)
                                      (catch Throwable _ nil)))))
      (select-keys cex vars))))

(defn- law-hyps
  "The hypotheses of a law's body, outermost first."
  [body]
  (loop [p body, hs []]
    (if (head? p "=>") (recur (nth p 2) (conj hs (nth p 1))) hs)))

(defn- hypothesis-witness
  "Inputs that meet law r's hypotheses, found by the solver: one, and then
  others apart from it, so a stand-in that agrees with the code at one
  input is told apart at another."
  [st r]
  (let [[bs body] (leading-foralls (:prop r))
        hyps (law-hyps body)
        h (if (= 1 (count hyps)) (first hyps) (cons 'and hyps))]
    (when (seq hyps)
      (loop [seen []]
        (let [w (when (< (count seen) 3) (meeting-input st r bs h seen))]
          (if w (recur (conj seen w)) (not-empty seen)))))))

(defn- law-number
  "x as an integer when it is one, or names a var holding one."
  [x]
  (cond (integer? x) x
        (and (symbol? x) (namespace x))
        (let [v (try (some-> (resolve x) deref) (catch Throwable _ nil))]
          (when (integer? v) v))))

(defn- boundary-atoms
  "Up to three comparisons in body of a computed term over vars with a
  number: [term number]."
  [body vars]
  (let [uses-var? (fn [x] (and (coll? x) (some vars (tree-seq coll? seq x))))]
    (->> (tree-seq coll? seq body)
         (keep (fn [f]
                 (when (and (seq? f) (contains? '#{< <= > >= =} (first f)) (= 3 (count f)))
                   (let [[_ a b] f]
                     (cond (and (law-number a) (uses-var? b)) [b (law-number a)]
                           (and (law-number b) (uses-var? a)) [a (law-number b)])))))
         distinct (take 3))))

(defn- boundary-refutation
  "Law r, only tested, run where a computed term it compares with a
  number is that number or one either side: the inputs that tell < from
  <=, which a generator reaches only by chance.  Its refutation there."
  [{:keys [ctx] :as st} r]
  (let [[bs body] (leading-foralls (:prop r))
        vars (set (map first bs))
        hyps (law-hyps body)
        atoms (boundary-atoms body vars)]
    (first (for [[t c] atoms, n [(dec c) c (inc c)]
                 :let [w (meeting-input st r bs (cons 'and (conj (vec hyps) (list '= t n))) [])
                       bad (when w (refuted ctx r w))]
                 :when bad]
             (assoc bad :boundary (list '= t n))))))

(defn- turned-clauses
  "Law r with each clause the trials saw come out only one way turned the
  other by the solver: the law run there, and failing or not, the clause
  counted as seen both ways."
  [{:keys [ctx] :as st} r]
  (let [[bs body] (leading-foralls (:prop r))
        hyps (law-hyps body)
        cov (:coverage r)
        one-sided (for [a (law-atoms body (map first bs))
                        side [true false]
                        :when (zero? (get-in cov [a side] 0))]
                    [a side])]
    (loop [[[a side] & more] (take 4 one-sided), r r]
      (if-not a
        r
        (let [w (meeting-input st r bs (cons 'and (conj (vec hyps) (if side a (list 'not a)))) [])
              bad (when w (refuted ctx r w))]
          (cond
            bad (assoc bad :turned [a side])
            w (recur more (update-in r [:coverage a side] (fnil inc 0)))
            :else (recur more r)))))))

(defn- open-law?
  "Is law r still to be tried by the prover?"
  [r]
  (and (:prop r)
       (or (contains? #{:tested :failed} (:status r))
           (and (:termination r) (= :evaluated (:status r))))
       (not (:proof r)) (not (:unproved-final r))))

(defn- step-search
  "Law r's proof result from its loop's certificates, or else from a
  search citing lemmas but those same? says say the same."
  [{:keys [loops] :as st} lemmas r same?]
  (if-let [loop-proof (get loops (:law r))]
    {:proved true :replayed true :assumptions-used []
     :summary "by the loop's entry, termination, preservation, and exit certificates"
     :loop-proof loop-proof}
    (attempt-law-cached st r (vec (remove same? lemmas)))))

(defn- cited-proof
  "Proof result pr of law r, or the proved law same says the same when
  the search failed, with the assumptions of the lemmas it cites."
  [lemmas r same pr]
  (let [pr (if (or (:proved pr) (not same))
             pr
             {:proved true
              :assumptions-used (:assumptions-used same)
              :summary (str "as law `" (:name same) "`, which says the same"
                            (when (:total r)
                              ", and it threw on no test (that it never throws is not proved)"))})]
    (cond-> pr
      (:proved pr)
      (assoc :assumptions-used
             (vec (sort (into (set (:assumptions-used pr))
                              (mapcat :assumptions-used
                                      (filter #(contains? (set (:lemmas pr)) (:name %)) lemmas)))))))))

(defn- record-proof-evidence!
  "Note the evidence of law r's proof pr: its loop certificates, the law
  that says the same, or its trace."
  [{:keys [evidence refs spec-ns] :as st} lemmas r pr same? same]
  (when (:proved pr)
    (swap! evidence conj
           (cond-> (cond
                     (:loop-proof pr)
                     {:law (:law r) :kind :loop
                      :args (law-proof-args st r (vec (remove same? lemmas)))
                      :loop (:replay (:loop-proof pr))
                      :certificates (:proofs (:loop-proof pr))
                      :assumptions-used (:assumptions-used pr)}

                     (and same (not (:trace pr)))
                     {:law (:law r) :kind :alias :of (:name same)
                      :prop (erase-law (:prop r) refs spec-ns)
                      :assumptions-used (:assumptions-used same)}

                     :else
                     {:law (:law r) :kind :proof
                      :args (law-proof-args st r (vec (remove same? lemmas)))
                      :trace (:trace pr)
                      :assumptions-used (:assumptions-used pr)})
             (:termination r) (assoc :termination true)))))

(defn- proved-step
  "A tested law r the prover proved, and the lemma it becomes."
  [opts r pr]
  [(cond-> (-> r (dissoc :unproved :stuck)
               (cond-> (and (:explain opts) (:attempts pr)) (assoc :attempts (:attempts pr)))
               (assoc :status :proved :proof (:summary pr)
                      :assumptions-used (vec (:assumptions-used pr))))
     (:cached pr) (assoc :cached true)
     (:replayed pr) (assoc :replayed true)
     (seq (:lemmas pr)) (assoc :lemmas (:lemmas pr)))
   {:name (:law r) :prop (:prop r)
    :assumptions-used (vec (:assumptions-used pr))}])

(defn- witnessed-step
  "A law r no test met the hypothesis of, proved: it stands, with the
  lemma it becomes, only when the solver finds an input that meets it."
  [st r pr]
  (if-let [w (hypothesis-witness st r)]
    [(cond-> (-> r (dissoc :counterexample :detail :no-hypothesis)
                 (assoc :status :proved
                        :hypothesis-witness w
                        :proof (str (:summary pr) ", and its hypothesis held at "
                                    (str/join " and " (map pr-str w))
                                    ", which the solver found: no generated input met it")
                        :assumptions-used (vec (:assumptions-used pr))))
       (:cached pr) (assoc :cached true)
       (seq (:lemmas pr)) (assoc :lemmas (:lemmas pr)))
     {:name (:law r) :prop (:prop r)
      :assumptions-used (vec (:assumptions-used pr))}]
    [r nil]))

(defn- unproved-step
  "A tested law r the prover could not prove, with the reason."
  [opts r pr]
  [(cond-> (assoc r :unproved (:reason pr))
     (seq (:stuck pr)) (assoc :stuck (:stuck pr))
     (and (:explain opts) (:attempts pr)) (assoc :attempts (:attempts pr))
     ;; outside the model: no lemma changes that
     (str/starts-with? (str (:reason pr)) "outside")
     (assoc :unproved-final true))
   nil])

(defn- step-outcome
  "Law r after its proof result pr, and the lemma it becomes when proved."
  [{:keys [opts ctx] :as st} r pr]
  (cond
    (and (:proved pr) (= :tested (:status r)))
    (proved-step opts r pr)

    ;; a hypothesis no test met: where the solver
    ;; finds the law false, running it there says so
    (and (:no-hypothesis r) (not (:proved pr)) (refuted ctx r (:counterexample pr)))
    [(-> (refuted ctx r (:counterexample pr)) (dissoc :no-hypothesis) (assoc :unproved-final true)) nil]

    ;; a law whose hypothesis never held would be
    ;; true of every input and test nothing; the
    ;; proof stands only when the solver finds an
    ;; input that meets the hypothesis
    (and (:proved pr) (:no-hypothesis r))
    (witnessed-step st r pr)

    (and (:proved pr) (not (thrown? r)))
    [(assoc r :prover-bug true :proof (:summary pr)) nil]

    ;; refuted by the prover's own counterexample: no
    ;; later pass need try it again
    (and (= :tested (:status r)) (refuted ctx r (:counterexample pr)))
    [(assoc (refuted ctx r (:counterexample pr)) :unproved-final true) nil]

    (= :tested (:status r))
    (unproved-step opts r pr)

    :else [(assoc r :unproved-final true) nil]))

(defn- prove-step
  "One law in a pass: its result, and the lemma it becomes when it is
  proved.  It cites only the laws proved before the pass began, so the
  laws of a pass are tried at once."
  [st lemmas r]
  (if-not (open-law? r)
    [r nil]
    ;; a proved law that says the same is no proof of this one
    ;; from the code, so it is left out of the search; when
    ;; the search fails, that law is the proof
    (let [same? #(alpha= (:prop %) (:prop r))
          same (first (filter same? lemmas))
          pr (step-search st lemmas r same?)
          r (cond-> r (:profile pr) (assoc :profile (:profile pr)))
          pr (cited-proof lemmas r same pr)]
      (record-proof-evidence! st lemmas r pr same? same)
      (step-outcome st r pr))))

(defn- lemma-helps?
  "Can one of the lemmas fresh help prove law r?  A lemma is a rewrite
  rule whose left side must match a term of the proof, so one that
  reaches none of the definitions r reaches never applies; one about
  clojure.core alone might."
  [{:keys [fns-of]} fresh r]
  (let [mine (fns-of (:prop r))]
    (some (fn [l] (let [theirs (fns-of (:prop l))]
                    (or (empty? theirs) (some mine theirs))))
          fresh)))

(defn- proof-pass
  "One pass over the laws rs citing lemmas: the laws and the lemmas with
  those it proved.  A later pass tries again only the laws a lemma proved
  in the pass before it (fresh) might help: the rest would search as
  before."
  [st [rs lemmas] fresh]
  (let [steps (par-map #(if (and fresh (not (lemma-helps? st fresh %))) [% nil] (prove-step st lemmas %)) rs)]
    [(mapv first steps) (into lemmas (keep second steps))]))

(defn- run-proof-passes
  "The laws and lemmas once a pass proves nothing new.  A law proved here
  is a lemma for any law proved after it; one that is only tested, or that
  a test refutes, never is.  Passes repeat while they prove something
  new, so a law may cite one that comes later in the spec, and no proof
  can lean on itself: each cites only laws whose proofs were finished
  before it began."
  [{:keys [results init] :as st}]
  ;; the proved laws of the specs this one uses come first
  (loop [[rs lemmas] (proof-pass st [results init] nil), before (count init)]
    (let [[rs2 lemmas2] (proof-pass st [rs lemmas] (subvec lemmas before))]
      (if (= (count lemmas2) (count lemmas))
        [rs2 lemmas2]
        (recur [rs2 lemmas2] (count lemmas))))))

(defn- probe-tested-laws
  "Each law only tested, run at its boundaries and with its one-sided
  clauses turned, refuted there or with its coverage counted."
  [{:keys [opts] :as st} rs]
  (if (false? (:prove opts))
    rs
    (par-map #(or (when (and (= :tested (:status %)) (not (:lemma %)))
                    (or (try (boundary-refutation st %) (catch Throwable _ nil))
                        (try (turned-clauses st %) (catch Throwable _ nil))))
                  %)
             rs)))

(defn- suggest-for
  "Law r with a suggested lemma or hint when it is tested, unproved and
  not outside the model."
  [{:keys [opts ctx anns target] :as st} lemmas suggest-options reuse-index r]
  (if (and (= :tested (:status r)) (:unproved r)
           (not (str/starts-with? (str (:unproved r)) "outside")))
    (let [sg (suggest-proof r lemmas (partial attempt-law st) ctx
                            (into {} (for [[nm sig] anns]
                                       [(symbol (str target) (str nm)) (plain (:ret sig))]))
                            (get (::hints opts) (:law r))
                            (assoc suggest-options :reuse-index reuse-index))]
      (cond-> r sg (assoc :suggestion sg)))
    r))

(defn- suggest-proofs
  "The laws rs, each unproved one with a suggestion when :suggest is on,
  and a summary of the lemmas reused: {:final :reuse}."
  [{:keys [opts defs tenv libs+refers] :as st} rs lemmas]
  (let [suggest-options (if (map? (:suggest opts)) (:suggest opts) {})
        reuse-context {:defs (first @defs) :tenv tenv
                       :own (merge (second @defs) (nth @libs+refers 2))}
        reuse-index (when (and (:suggest opts)
                               (not (false? (:reuse suggest-options))))
                      (reuse/index lemmas reuse-context))
        final (if (:suggest opts)
                (mapv #(suggest-for st lemmas suggest-options reuse-index %) rs)
                rs)
        suggestions (keep :suggestion final)]
    {:final final
     :reuse (when (:suggest opts)
              {:indexed (count (:entries reuse-index))
               :lookups (count suggestions)
               :candidates (reduce + 0 (map :reuse-candidates suggestions))
               :quarantined (vec (:quarantined reuse-index))})}))

(defn- proof-evidence
  "The evidence of the proofs: the context they share, once, and each
  law's own."
  [{:keys [opts evidence contracts assumed]} final]
  (let [context-keys [:defs :tenv :own :sigs :contracts :rets
                      :trusted-rets :component-requires :guards :target
                      :spec-ns :assumption-contracts :assumption-lemmas]
        context (some-> (first (filter :args @evidence))
                        :args (select-keys context-keys)
                        (update :tenv dissoc ::refines))
        laws (mapv (fn [entry]
                     (if (:args entry)
                       (update entry :args #(apply dissoc % context-keys))
                       entry))
                   @evidence)]
    {:context context
     :contracts @contracts
     :laws laws
     :dependencies (vec (::import-evidence opts))
     :assumptions assumed
     :runtime-evidence
     (vec (for [r final
                :when (contains? #{:evaluated :witnessed} (:status r))]
            (select-keys r [:law :lemma :status :witness])))}))

(defn- finish-proofs
  "The report of the passes' laws rs and lemmas: the proofs saved to the
  cache when any is new, the tested laws probed, suggestions made, and
  the evidence."
  [{:keys [cache-dir fresh cached traces spec-ns target] :as st} [rs lemmas]]
  (when (and cache-dir @fresh)
    (save-proofs! cache-dir [spec-ns target] @writ-version @cached
                  (when (realized? traces) @@traces)))
  (let [rs (probe-tested-laws st (mapv #(dissoc % :unproved-final) rs))
        {:keys [final reuse]} (suggest-proofs st rs lemmas)]
    {:results final
     :reuse reuse
     :evidence (proof-evidence st final)}))

(defn- prove-laws
  "Try to prove each law that ran.  A tested law the prover proves becomes
  :proved; a law it cannot prove keeps :tested with the reason.  A law
  that is proved yet refuted by a value (not a throw) is a writ bug.
  Takes {:results :opts :target :spec-ns :tenv :anns :refs :ctx}."
  [{:keys [results opts] :as in}]
  (if (= false (:prove opts))
    {:results results :evidence nil}
    (let [st (proof-state in)]
      (finish-proofs st (run-proof-passes st)))))

(defn- validate-law-names! [laws]
  (doseq [[name entries] (group-by :name laws)
          :when (< 1 (count entries))]
    (fail! "law `" name "` is defined more than once; user and generated law names must be unique"))
  nil)

(def ^:private evidence-of
  {:proved :proof, :evaluated :proof, :witnessed :proof, :tested :test})

(defn- require-evidence
  "Mark each law with the evidence it got (:proof or :test) and what it
  needed.  A law that needs proof and was only tested is :unproved."
  [results laws level]
  (let [opts (into {} (map (juxt :name :opts)) laws)]
    (mapv (fn [r]
            (let [o (get opts (:law r))
                  need (or (:require o) level)
                  ev (if (and (:termination r) (contains? #{:evaluated :witnessed} (:status r)))
                       :test
                       (evidence-of (:status r)))
                  r (cond-> (merge r (select-keys o [:require :because]))
                      ev (assoc :evidence ev))]
              (if (and (= :proved need) (= :test ev))
                (assoc r :status :unproved)
                r)))
          results)))

(defn- proof-coverage [results level]
  {:require level
   :proved (count (filter #(= :proof (:evidence %)) results))
   ;; of those, the ones about every input: a closed law, run on the values
   ;; it names, is an example however it was proved
   :general (count (filter #(and (= :proof (:evidence %)) (::general %)) results))
   :tested (count (filter #(= :test (:evidence %)) results))
   :laws (count results)})

(defn- step-fns
  "The fns a spec's graphs and machines name as steps."
  [e]
  (-> (set (map :step (map second (:machines e))))
      (into (mapcat #(map :f (graph-edges %)) (:graphs e)))
      (into (for [[f _ chains] (:flows e), x (cons f (apply concat chains)) :when (symbol? x)] x))))

(defn- ambiguous-names
  "Names a law could read two ways: a public of the target that the spec,
  or its proof namespace, also defines.  A law's free name resolves to
  the target first, so the spec's helper would silently be replaced by
  the code it is meant to judge."
  [e spec-ns]
  (let [target (:target e)
        publics (set (keys (ns-publics (the-ns target))))
        by (fn [where whose nss]
             (for [n (sort (filter publics nss))] {:name n :where where :whose whose}))]
    (vec (concat (by "the spec" "the spec's" (keys (ns-interns (the-ns spec-ns))))
                 (when-let [p (:ns (::proof e))]
                   (by (str "the proof namespace " p) "the proof namespace's" (keys (proof-own p))))))))

;; --- obligations and records ------------------------------------------------------

;; --- laws that contradict ---------------------------------------------------------

(defn- calls-of
  "The distinct calls in form to fns in the set fs."
  [form fs]
  (set (filter #(and (seq? %) (contains? fs (first %))) (tree-seq coll? seq form))))

(defn- has-term? [form t] (some #(= t %) (tree-seq coll? seq form)))

(defn- linear-term
  "The writ.solve term for the op named op over the terms ts (all? when
  none is nil), or nil when it is not linear arithmetic."
  [op ts all?]
  (case op
    "+" (when all? (into [:+] ts))
    "-" (when all? (if (next ts) (into [:-] ts) [:neg (first ts)]))
    "inc" (when all? [:+ (first ts) 1])
    "dec" (when all? [:- (first ts) 1])
    "*" (when (and all? (= 2 (count ts)))
          (let [[a b] ts]
            (cond (int? a) [:* a b] (int? b) [:* b a])))
    nil))

(defn- ->formula
  "form as a writ.solve formula (or term, with `term?`) over the variable
  y standing for the call c: each part without c is evaluated by ev, so
  what is left is linear arithmetic and logic around c.  nil when some
  part is outside that."
  [form c ev term?]
  (letfn [(t [f]
            (cond
              (= f c) 'y
              (not (has-term? f c)) (let [v (ev f)] (when (int? v) v))
              (and (seq? f) (symbol? (first f)))
              (let [[op & xs] f, ts (map t xs), all? (every? some? ts)]
                (linear-term (name (first f)) ts all?))
              :else nil))
          (p [f]
            (cond
              (not (has-term? f c)) (boolean (ev f))
              (and (seq? f) (symbol? (first f)))
              (let [op (name (first f)), xs (rest f)]
                (case op
                  ("and" "or") (let [ps (map p xs)] (when (every? some? ps) (into [(keyword op)] ps)))
                  "not" (when-let [q (p (first xs))] [:not q])
                  "=>" (let [[a b] (map p xs)] (when (and (some? a) (some? b)) [:=> a b]))
                  ("=" "<" "<=" ">" ">=" "not=")
                  (let [ts (map t xs)]
                    (when (and (every? some? ts) (< 1 (count ts)))
                      (if (= "not=" op) [:not (into [:=] ts)] (into [(keyword op)] ts))))
                  nil))
              :else nil))]
    (if term? (t form) (p form))))

(defn- law-call-shape
  "Law {:name :prop} as {:name :binders :body :call} when its body makes
  just one call to a fn in signed, or nil."
  [signed {:keys [name prop]}]
  (let [[bs body] (leading-foralls (desugar prop))
        cs (calls-of body signed)]
    (when (and (seq bs) (= 1 (count cs))
               (= 1 (count (set (map first cs)))))
      {:name name :binders bs :body body :call (first cs)})))

(defn- contradiction-pairs
  "Pairs [a b] of law shapes, a failing, b about the same fn and calling
  it on exactly its own binders."
  [shapes status]
  (for [a shapes :when (= :failed (status (:name a)))
        b shapes :when (and (not= (:name a) (:name b))
                            (= (first (:call a)) (first (:call b))))
        :let [bargs (rest (:call b)) bvars (set (map first (:binders b)))]
        :when (and (= (count bargs) (count (rest (:call a))))
                   (every? bvars bargs) (apply distinct? bargs)
                   (= bvars (set bargs)))]
    [a b]))

(defn- at-values
  "form with each binder of bs replaced by the quoted value in vals."
  [form bs vals]
  (reduce (fn [f [[x] v]] (subst-var f x (list 'quote v)))
          form (map vector bs vals)))

(defn- results-contradict?
  "Do laws a and b, a at the values vals and b at the argument values
  argv of a's call, ask for results of that one call no Int (or Nat, by
  ret) meets, by the solver's checked certificate?"
  [ev ret a b vals argv]
  ;; one call, f of the argument values, stands in both laws
  (let [c (apply list (first (:call a)) (map #(list 'quote %) argv))
        body-a (walk/prewalk-replace {(at-values (:call a) (:binders a) vals) c}
                                     (at-values (:body a) (:binders a) vals))
        body-b (at-values (:body b) (map vector (rest (:call b))) argv)
        safe-ev #(try (ev %) (catch Throwable _ ::none))
        fa (->formula body-a c safe-ev false)
        fb (->formula body-b c safe-ev false)]
    (when (and (some? fa) (some? fb))
      (let [form [:and fa fb (if (= 'Nat ret) [:>= 'y 0] true)]
            res (try (solve/check form {'y :int} {:budget 2000}) (catch Throwable _ nil))]
        (and (= :unsat (:result res))
             (try (solve/verify form {'y :int} (:certificate res)) (catch Throwable _ false)))))))

(defn- contradiction-values
  "The i-th generated values of law a's binders when laws a and b
  contradict there, or nil."
  [ev gen-of seed ret a b i]
  (let [vals (mapv (fn [[_ t] j] (gen/generate (gen-of t) (min 30 (* 2 i)) (+ seed (* 97 i) j)))
                   (:binders a) (range))
        argv (try (mapv ev (rest (at-values (:call a) (:binders a) vals)))
                  (catch Throwable _ nil))]
    (when (and argv (results-contradict? ev ret a b vals argv))
      vals)))

(defn- contradictions
  "Pairs of laws no code could satisfy together.  For a failing law and
  another law about the same fn, each saying what one call of it returns,
  the call is replaced by an unknown result at generated inputs, every
  other part evaluated, and the solver asked whether any result meets
  both.  A pair is reported only with the solver's certificate that none
  does, checked, so it is never a guess from samples."
  [laws results signed ev gen-of rets seed]
  (let [status (into {} (map (juxt :law :status)) results)
        shapes (keep #(law-call-shape signed %) laws)
        order (into {} (map-indexed (fn [i l] [(:name l) i])) laws)
        found (for [[a b] (contradiction-pairs shapes status)
                    :let [ret (get rets (first (:call a)))]
                    :when (contains? '#{Int Nat} ret)
                    i (range 30)
                    :let [vals (contradiction-values ev gen-of seed ret a b i)]
                    :when vals]
                {:laws (mapv :name (sort-by #(order (:name %)) [a b]))
                 :at (zipmap (map first (:binders a)) vals)
                 :failing (:name a)
                 :call (:call a)})]
    (vec (vals (reduce (fn [m c] (if (contains? m (:laws c)) m (assoc m (:laws c) c))) (sorted-map) found)))))


(defn- names-in [form]
  (set (filter symbol? (tree-seq coll? seq form))))

(defn- graph-law-obligations
  "The obligations of graph g that its laws and its edges set."
  [e refs law-oids fns-of [gname :as g]]
  (concat
    (for [{:keys [name oid prop explain]} (graph-obligations g refs (:invariants e) (:contracts e))]
      {:id oid :kind (keyword (first (str/split oid #"\."))) :of gname :law name
       :fns (fns-of prop) :text explain})
    ;; an edge into plain types has no law: it is data flow, checked
    ;; against the signatures
    (for [{:keys [from f]} (graph-edges g)
          :let [id (str "edge." gname "." (name from) "." f)]
          :when (not (contains? law-oids id))]
      {:id id :kind :edge :of gname :fns (fns-of [f])
       :text (str "a " f " from " (name from) " gives a value of its targets' type")})))

(defn- graph-shape-obligations
  "The obligations of graph g that its start, final states, orderings,
  invariants and runs set."
  [e [gname m :as g]]
  (concat
    (when (:start m)
      [{:id (str "reach." gname) :kind :reach :of gname :fns #{}
        :text "every state is reached from the start"}])
    (when (vector? (:start m))
      [{:id (str "start." gname) :kind :start :of gname :fns #{}
        :text (str "the start " (pr-str (second (:start m))) " is in " (pr-str (first (:start m))))}])
    (when (and (:start m) (seq (:final m)))
      [{:id (str "final." gname) :kind :final :of gname :fns #{}
        :text (str "a final state (" (str/join ", " (map pr-str (:final m)))
                   ") is reached from every state, and every state it leaves is left")}])
    (for [[a b] (:never m)]
      {:id (str "never." gname "." (name a) "." (name b)) :kind :never :of gname :fns #{}
       :text (str (pr-str a) " never leads to " (pr-str b))})
    (for [[a b] (:before m)]
      {:id (str "before." gname "." (name a) "." (name b)) :kind :before :of gname :fns #{}
       :text (str (pr-str b) " is reached only through " (pr-str a))})
    (for [[g' st _ pred] (:invariants e) :when (= g' gname)]
      {:id (str "invariant." gname "." (name st)) :kind :invariant :of gname
       :fns #{} :text (pr-str pred)})
    (when (:runs m)
      [{:id (str "runs." gname) :kind :runs :of gname
        :fns (into (sorted-set) (map :f (graph-edges g)))
        :text (str (:runs m) " runs from the start keep to the graph and reach every final state")}])))

(defn- obligations*
  "Every obligation of a registry entry, each {:id :kind :of :fns :text},
  and :law for one a law of the check decides."
  [e]
  (let [refs (refines-of e)
        signed (set (keys (:anns e)))
        fns-of (fn [form] (into (sorted-set) (filter signed) (names-in form)))
        glaws (concat (ensures-laws e) (mapcat #(graph-obligations % refs (:invariants e) (:contracts e)) (:graphs e)))
        law-oids (set (keep :oid glaws))]
    (vec (concat
           (for [{:keys [name prop]} (:laws e)]
             {:id (str "law." name) :kind :law :of name :law name :fns (fns-of prop) :text (pr-str prop)})
           (for [[f sig] (sort-by (comp str key) (:anns e))]
             {:id (str "signature." f) :kind :signature :of f :fns #{f} :text (sig-str sig)})
           (for [{:keys [name oid prop explain]} (ensures-laws e)]
             {:id oid :kind :ensures :of name :law name :fns (fns-of prop) :text explain})
           (for [g (:graphs e)
                 o (concat (graph-law-obligations e refs law-oids fns-of g)
                           (graph-shape-obligations e g))]
             o)
           (for [f (distinct (map first (:flows e)))]
             {:id (str "flow." f) :kind :flow :of f :fns #{f} :text (str "the path data takes through " f)})
           (for [[f gs] (:calls e)]
             {:id (str "calls." f) :kind :calls :of f :fns #{f} :text (pr-str gs)})
           (for [[mname m] (:machines e)]
             {:id (str "machine." mname) :kind :machine :of mname :fns #{(:step m)}
              :text (str (:step m) " steps by the table")})
           (for [{:keys [id text blocking]} (:questions e)]
             {:id (str "question." id) :kind :question :of id :fns #{} :text text :blocking blocking})
           (for [[q sig] (sort-by (comp str key) (:assumes e))]
             {:id (str "assume." q) :kind :assumption :of q :fns #{} :text (sig-str sig)})
           (for [{:keys [name prop]} (:assumptions e)]
             {:id (str "assume." name) :kind :assumption :of name :fns #{} :text (pr-str prop)})))))

(defn obligations
  "Every obligation the spec sets, from the spec alone, as data an agent
  can track: [{:id :kind :of :fns :text} ...].  An id reads kind.subject:
  law.name, signature.f, edge.graph.state.f, step.graph.state.f.target,
  guard.graph.state.f (and .n for each clause), refused.graph.state.f,
  frame.graph.state.f, ensures.f,
  invariant.graph.state, reach.graph, start.graph, final.graph,
  never.graph.a.b, before.graph.a.b, runs.graph, flow.f, calls.f,
  machine.m, question.q, assume.ns/f and assume.name.  :fns are the
  signed fns it names.  The target
  need not exist."
  [spec-ns]
  (require spec-ns)
  (obligations* (or (get @registry spec-ns) (fail! "`" spec-ns "` is not a spec namespace"))))

(defn- obligation-status
  "What a check's report says of each obligation: :met, :failed,
  :unproved (it needs proof, and is only tested) or, for a question,
  :open or :blocking."
  [os {:keys [laws static graphs flows calls machines assumptions]}]
  (let [by-law (into {} (map (juxt :law :status)) laws)
        graph-ok (into {} (map (juxt :graph #(= :ok (:status %)))) graphs)
        ok-of (fn [rs k] (into {} (map (juxt k #(= :ok (:status %)))) rs))
        flow-ok (ok-of flows :fn) call-ok (ok-of calls :fn) machine-ok (ok-of machines :machine)
        held (into {} (map (juxt #(or (:fn %) (:assumption %)) #(= :held (:status %)))) assumptions)
        met #(if % :met :failed)]
    (vec (for [{:keys [id kind of law blocking]} os]
           (cond-> {:id id
                    :status (cond
                              law (case (get by-law law)
                                    (:proved :tested :evaluated :witnessed) :met
                                    :unproved :unproved
                                    :failed)
                              (= :question kind) (if blocking :blocking :open)
                              (= :assumption kind) (met (get held of))
                              (= :signature kind) (met (:ok static))
                              (= :flow kind) (met (get flow-ok of))
                              (= :calls kind) (met (get call-ok of))
                              (= :machine kind) (met (get machine-ok of))
                              :else (met (get graph-ok of)))}
                   law (assoc :law law))))))

(defn- source-hash [ns-sym]
  (try (hash/sha256 (slurp (source-url ns-sym))) (catch Throwable _ nil)))

(defn- record-of
  "What a check found, as the record `attest` compares: the sources by
  their hashes, each law as written with the evidence it needs and got,
  each question and each obligation's status.  Nothing that varies from
  run to run with the same seed, such as the proof cache, is in it."
  [e spec-ns laws r level]
  (let [written (into {} (map (juxt :name :prop)) laws)]
    {:spec spec-ns
     :target (:target e)
     :ok (:ok r)
     :hashes (cond-> {:spec (source-hash spec-ns) :target (source-hash (:target e))}
               (:ns (::proof e)) (assoc :proof (source-hash (:ns (::proof e)))))
     :laws (vec (for [{:keys [law status evidence because] :as res} (:laws r)]
                  (cond-> {:law law :prop (get written law) :status status
                           :require (or (:require res) level)}
                    evidence (assoc :evidence evidence)
                    because (assoc :because because)
                    true (assoc :assumptions-used (vec (:assumptions-used res))))))
     :questions (mapv #(select-keys % [:id :text :blocking]) (:questions r))
     ;; what the proofs rest on, as written
     :assumptions (let [props (into {} (map (juxt :name :prop)) (:assumptions e))]
                    (vec (for [a (:assumptions r)]
                           (if (:fn a)
                             {:fn (:fn a) :sig (:sig a)}
                             {:assumption (:assumption a) :prop (get props (:assumption a))}))))
     :obligations (:obligations r)
     ;; each signature and refinement as written, so one loosened shows
     :anns (into (sorted-map) (for [[f sig] (:anns e)]
                                [f (cond-> {:params (:params sig) :ret (:ret sig)}
                                     (get (:contracts e) f) (assoc :contract (get (:contracts e) f)))]))
     :refines (into (sorted-map) (for [{:keys [name base pred]} (:refines e)]
                                   [name {:base base :pred pred}]))}))

(declare check)

(defn- as-record
  "A record from what `attest` is given: a record, a path to one, or a
  spec namespace, checked afresh so its record says what is true now."
  [x]
  (cond
    (map? x) x
    (string? x) (edn/read-string (slurp x))
    ;; a check that stops at its static rules checks no law
    (symbol? x) (or (::record (check x {}))
                    {:spec x :ok false :laws [] :questions [] :obligations []})
    :else (fail! "`attest` compares records: a record, a path to one, or a spec namespace, had "
                 (pr-str x))))

(defn- law-weakenings
  "The laws of record old that record new has dropped, restated, or holds
  to less, or with less evidence, than old did."
  [old now]
  (let [rank {:proved 2 :tested 1}
        ev-rank {:proof 2 :test 1}]
    (for [{:keys [law prop require evidence]} (:laws old)
          :let [n (get now law)
                what (cond
                       (nil? n) :removed
                       (not= prop (:prop n)) :restated
                       (< (rank (:require n) 0) (rank require 0)) :require-lowered
                       (< (ev-rank (:evidence n) 0) (ev-rank evidence 0)) :evidence-dropped)]
          :when what]
      (cond-> {:law law :what what}
        (= :restated what) (assoc :was prop :now (:prop n))))))

(defn- assumptions-used-weakenings
  "The laws of record old that rest, in the later record, on assumptions
  they did not rest on."
  [old now]
  (for [{:keys [law assumptions-used]} (:laws old)
        :let [n (get now law)
              before (set assumptions-used)
              after (set (:assumptions-used n))
              what (when (and n (not= before after))
                     (if (set/subset? before after)
                       :assumptions-added
                       :assumptions-changed))]
        :when what]
    (cond-> {:law law :what what}
      (= :assumptions-changed what)
      (assoc :was assumptions-used :now (:assumptions-used n)))))

(defn- obligation-weakenings
  "The obligations of record old, other than its laws, questions and
  assumptions, that record new no longer has."
  [old new law-ids]
  (let [ids (set (map :id (:obligations new)))]
    (for [{:keys [id law]} (:obligations old)
          :when (and (not (contains? ids id)) (not (contains? law-ids id))
                     ;; a law's own obligation is reported as the law
                     (not law)
                     (not (str/starts-with? id "question."))
                     ;; assuming less is no weakening
                     (not (str/starts-with? id "assume.")))]
      {:obligation id :what :removed})))

(defn- assumption-weakenings
  "What record new assumes that record old did not, or assumes otherwise:
  when both records say which assumptions each law used, only those a law
  of new uses."
  [old new profiles?]
  (let [used-assumptions (set (mapcat :assumptions-used (:laws new)))
        assumption-id (fn [a]
                        (if (:fn a)
                          (str "assume." (:fn a))
                          (str "assume." (:spec new) "/" (:assumption a))))
        key-of #(or (:fn %) (:assumption %))
        before (into {} (map (juxt key-of identity)) (:assumptions old))]
    (for [a (:assumptions new)
          :let [k (key-of a) o (get before k)]
          :when (and (not= o a)
                     (or (not profiles?)
                         (contains? used-assumptions (assumption-id a))))]
      (cond-> {:what (if o :restated :added)}
        (:fn a) (assoc :fn k)
        (:assumption a) (assoc :assumption k)))))

(defn- question-weakenings
  "The questions of record old that blocked and no longer do."
  [old new]
  (let [now-blocking (into {} (map (juxt :id :blocking)) (:questions new))]
    (for [{:keys [id blocking]} (:questions old)
          :when (and blocking (false? (get now-blocking id)))]
      {:question id :what :no-longer-blocking})))

(defn- written-weakenings
  "The signatures and refinements of record old that record new has
  dropped or written otherwise."
  [old new]
  (concat
    (for [[f sig] (:anns old)
          :let [n (get (:anns new) f)]
          :when (not= sig n)]
      (cond-> {:ann f :what (if n :changed :removed) :was sig}
        n (assoc :now n)))
    (for [[nm r] (:refines old)
          :let [n (get (:refines new) nm)]
          :when (not= r n)]
      (cond-> {:refinement nm :what (if n :changed :removed) :was r}
        n (assoc :now n)))))

(defn attest
  "Compare an earlier record of a spec with a later one: {:ok :weakened
  [...]}.  Each argument is a record, a path to one (as check :record
  writes it) or a spec namespace, checked afresh -- never a report taken
  on trust.  The later spec is weaker when a law is gone (:removed) or
  written differently (:restated), needs less evidence than it did
  (:require-lowered) or has less (:evidence-dropped), when another
  obligation is gone, when a blocking question stopped being one
  (:no-longer-blocking), when it assumes something it did not, or assumes
  it differently (an :assumption or :fn :added or :restated), or when
  what passed then fails now (:claimed-pass).  Changing the code is not weakening the spec; a
  restated law the spec's owner agreed to is accepted by taking a new
  record."
  [old new]
  (let [old (as-record old)
        new (as-record new)
        now (into {} (map (juxt :law identity)) (:laws new))
        law-ids (set (map #(str "law." (:law %)) (concat (:laws old) (:laws new))))
        profiled? (fn [record]
                    (every? #(contains? % :assumptions-used) (:laws record)))
        profiles? (and (profiled? old) (profiled? new))
        weakened
        (vec (concat
               (when (and (:ok old) (not (:ok new)))
                 [{:what :claimed-pass
                   :why "the earlier record passed, but the check fails now"}])
               (law-weakenings old now)
               (when profiles?
                 (assumptions-used-weakenings old now))
               (obligation-weakenings old new law-ids)
               ;; every proof rests on what the spec assumes: more of it, or
               ;; other of it, is a weaker spec
               (assumption-weakenings old new profiles?)
               (question-weakenings old new)
               ;; a signature or a refinement gone, or written otherwise:
               ;; looser, as far as writ can tell, until its owner agrees
               (written-weakenings old new)))]
    {:ok (empty? weakened) :weakened weakened}))

(defn- weakening-text
  "One line of what attest found weaker."
  [{:keys [law obligation question fn assumption ann refinement what was now]}]
  (str (cond law (str "law `" law "`")
             obligation (str "obligation " obligation)
             question (str "question `" question "`")
             ann (str "the ann of `" ann "`")
             refinement (str "refinement `" refinement "`")
             fn (str "the assumed signature of `" fn "`")
             assumption (str "assumption `" assumption "`")
             :else "the check")
       " is " (str/replace (name what) "-" " ")
       (when (and was now) (str ": was " (pr-str was) ", now " (pr-str now)))))

(declare reachable-from)

(defn- assumed-sig-result
  "What the spec's assumed signature sig of fn q came to: it fails when q
  is the target's own fn or does not resolve."
  [e target [q sig]]
  (cond
    (= (namespace q) (str target))
    {:fn q :sig sig :status :failed
     :why (str "the spec assumes a signature for `" q "`, the target's own fn: give it one with"
               " `ann`, and say what it does with laws, which are checked")}
    (nil? (assumed-var q))
    {:fn q :sig sig :status :failed
     :why (str "the spec assumes a signature for `" q "`, which does not resolve: require"
               " its namespace in the spec, and name it through an alias")}
    :else (cond-> {:fn q :sig sig :status :held}
            (get-in e [::components q]) (assoc :component (get-in e [::components q :spec])))))

(defn- target-call-path
  "How qualified prop qp reaches a fn of target: [f] when it calls f
  itself, or the calls from one of the spec's helpers to it, through the
  project fns in graph (a delay); nil when it does not."
  [qp target graph]
  (let [of-target? #(and (symbol? %) (= (namespace %) (str target)))
        syms (filter symbol? (tree-seq coll? seq qp))]
    (or (some #(when (of-target? %) [%]) syms)
        (some (fn [h] (when (contains? @graph h)
                        (some #(reach-path @graph h %)
                              (filter of-target? (reachable-from @graph h)))))
              syms))))

(defn- assumption-law-result
  "What the spec's assumption law {:name :prop} came to, under env
  {:ctx :publics :interns :target :spec-ns :graph :trials :seed :max-size}:
  it fails when it calls the target, or when its trials fail."
  [{:keys [ctx publics interns target spec-ns graph trials seed max-size]} {:keys [name prop]}]
  (try
    (let [p (desugar prop)
          _ (lw/check-prop-shape! p)
          qp (qualify p #{} publics interns target spec-ns)
          ;; directly, or through the spec's helpers and the
          ;; project fns they call
          path (target-call-path qp target graph)]
      (if path
        {:assumption name :status :failed
         :why (str "assumption `" name "` calls `" (clojure.core/name (peek path)) "`, a fn of " target
                   (when (next path)
                     (str ", through " (str/join " -> " (cons (clojure.core/name (first path)) (rest path)))))
                   ": an assumption is about code writ does not check, and the target is"
                   " checked. Say what it does with a law")}
        (let [r (test-law ctx {:name name :prop qp} {:trials trials :seed seed :max-size max-size})]
          (if (= :failed (:status r))
            (assoc r :assumption name)
            {:assumption name :status :held :prop qp :evidence (:status r)}))))
    (catch Throwable ex
      {:assumption name :status :failed :why (str "assumption `" name "`: " (or (ex-message ex) (str ex)))})))

(defn- assumption-results
  "What each assumption came to, run while the assumed fns are wrapped:
  a signature needs its fn to resolve, outside the target; a law about
  them must not call the target, and is tested against the real fns.
  Each {:fn q :sig} or {:assumption name}, with :status :held or :failed
  and, when it failed, :why or a law's failure.  A law that held carries
  :prop, qualified, for the prover to cite."
  [e ctx publics interns target spec-ns {:keys [trials seed max-size]}]
  (let [forms-of #(book/read-forms (source-url %))
        graph (delay (try (wide-graph spec-ns (forms-of spec-ns) forms-of) (catch Throwable _ {})))
        env {:ctx ctx :publics publics :interns interns :target target :spec-ns spec-ns
             :graph graph :trials trials :seed seed :max-size max-size}]
    (vec (concat
           (for [qs (sort-by (comp str key) (:assumes e))]
             (assumed-sig-result e target qs))
           (for [a (:assumptions e)]
             (assumption-law-result env a))))))

;; --- more trials for a law that is only tested --------------------------------------

(def ^:private more-trials-default
  "The trials a law the prover could not prove gets beyond its first
  run.  A count, not a time: a law gets the same trials on any machine."
  {:trials 900})

(defn- more-trials?
  "Does law r get more trials: it is only tested, or no trial met its
  hypothesis?"
  [r opts]
  (let [{extra :trials} (merge more-trials-default (when (map? (:more-trials opts)) (:more-trials opts)))]
    (and (or (= :tested (:status r)) (and (= :failed (:status r)) (:no-hypothesis r)))
         (not (:lemma r)) (:prop r) (not (false? (:more-trials opts))) (pos? extra))))

(defn- law-atoms-of [r]
  (let [[bs body] (leading-foralls (:prop r))] (law-atoms body (map first bs))))

(defn- merge-coverage
  "Two clause coverages, {atom {side count}}, added together."
  [a b]
  (merge-with (partial merge-with +) a b))

(defn- clauses-covered?
  "Has each of atoms been seen both ways often enough, in ran trials of
  which held met the hypothesis, that more trials of the same would say
  little more?"
  [atoms cov ran held]
  (and (seq atoms) (>= ran 300) (>= held thin-tests)
       (every? #(and (<= 5 (get-in cov [% true] 0)) (<= 5 (get-in cov [% false] 0)))
               atoms)))

(defn- trial-batch
  "A hundred further trials of law r, with seed base + k."
  [ctx r opts base k]
  (try (test-law ctx {:name (:law r) :prop (:prop r)}
                 {:trials 100 :seed (+ base k) :max-size (or (:max-size opts) 50)})
       ;; as the first run: a law that cannot be run fails with the reason
       (catch Throwable ex
         {:status :failed :counterexample {} :detail [] :seed (+ base k)
          :error (or (ex-message ex) (str ex))})))

(defn- batch-held
  "The trials of batch t whose hypothesis held."
  [t]
  (if (:no-hypothesis t) 0 (- (or (:trials t) 100) (or (:discarded t) 0))))

(defn- extra-trials
  "Law r's further trials, a hundred at a time with the seeds after its
  own, until it has had :trials more, or its clauses have each been seen
  both ways often enough.  {:ran :held :coverage}, counting those trials
  alone, or {:failure t :after-trials n} at the first that fails."
  [ctx r opts]
  (let [{extra :trials} (merge more-trials-default
                               (when (map? (:more-trials opts)) (:more-trials opts)))
        starved? (= :failed (:status r))
        base (or (:seed r) 0)
        first-run (or (:trials r) (:trials opts) 100)
        atoms (law-atoms-of r)
        held0 (if starved? 0 (- first-run (or (:discarded r) 0)))]
    (loop [k 1, ran 0, held 0, cov {}]
      (if (or (> (* 100 k) extra)
              (clauses-covered? atoms (merge-coverage (or (:coverage r) {}) cov)
                                (+ first-run ran) (+ held0 held)))
        {:ran ran :held held :coverage cov}
        (let [t (trial-batch ctx r opts base k)]
          (if (and (= :failed (:status t)) (not (:no-hypothesis t)))
            {:failure t :after-trials (+ first-run ran)}
            (recur (inc k) (+ ran 100)
                   (+ held (batch-held t))
                   (merge-coverage cov (:coverage t)))))))))

(defn- with-extra-trials
  "Law r with its further trials x counted in.  A failure among them is
  the law's result, with the seed that replays it.  :held counts the
  trials whose hypothesis held."
  [r x opts]
  (if-let [t (:failure x)]
    (merge (dissoc r :unproved :stuck :trials :discarded :no-hypothesis)
           (select-keys t [:status :counterexample :original :trial :seed :detail :error])
           {:after-trials (:after-trials x)})
    (let [starved? (= :failed (:status r))
          first-run (or (:trials r) (:trials opts) 100)
          ran (+ first-run (:ran x))
          held (+ (if starved? 0 (- first-run (or (:discarded r) 0))) (:held x))
          cov (merge-with (partial merge-with +) (or (:coverage r) {}) (:coverage x))]
      (cond
        (not starved?) (assoc r :trials ran :discarded (- ran held) :held held :coverage cov
                              :one-sided (vec (for [a (law-atoms-of r), side [false true]
                                                    :when (zero? (get-in cov [a side] 0))]
                                                [a side])))
        (pos? held) (-> r (dissoc :counterexample :detail :no-hypothesis)
                        (assoc :status :tested :trials ran :discarded (- ran held) :held held
                               :coverage cov))
        :else r))))

(defn- trials-file
  "The further trials of a spec's laws on a target, in a file of their own."
  [dir [spec-ns target]]
  (io/file dir (str spec-ns "--" target ".trials.edn")))

(defn- code-of
  "Every source a law's trials can run: the project namespaces the spec,
  its target and its proof namespace require, transitively, each by name
  and hash.  A library's source is in a jar of a fixed version."
  [spec-ns target proof-ns]
  (pr-str (vec (sort-by first
                        (for [n (distinct (mapcat #(map first (lib-pairs %)) (remove nil? [spec-ns target proof-ns])))]
                          [n (hash (try (slurp (source-url n)) (catch Throwable _ "")))])))))

(defn- kept-coverage
  "The clause coverage of kept trials d, [[i side n] ...] by each clause's
  place in the law, read back by atoms, the law's clauses."
  [d atoms]
  (reduce (fn [m [i side n]] (assoc-in m [(nth atoms i) side] n))
          {} (:coverage d)))

(defn- stored-coverage
  "The clause coverage of further trials x, written by each clause's place
  idx in the law, for the cache."
  [x idx]
  (vec (for [[a sides] (:coverage x), [side n] sides]
         [(idx a) side n])))

(defn- law-more-trials
  "Law r with its further trials counted in, kept ones read from st's
  :kept and noted in its :used, fresh ones run and noted in its :fresh,
  when it gets them; r itself when it does not."
  [{:keys [ctx opts dir kept code fresh used]} r]
  (if-not (more-trials? r opts)
    r
    (let [k (when dir
              (pr-str [@code (:prop r) (:status r)
                       (select-keys opts [:more-trials :max-size :trials])]))
          atoms (law-atoms-of r)
          idx (zipmap atoms (range))
          d (get kept k)
          x (if d
              (do (swap! used assoc k d)
                  (assoc d :coverage (kept-coverage d atoms)))
              (let [x (extra-trials ctx r opts)]
                (when (and k (not (:failure x)) (every? #(contains? idx %) (keys (:coverage x))))
                  (swap! fresh assoc k (assoc x :coverage (stored-coverage x idx))))
                x))]
      (with-extra-trials r x opts))))

(defn- more-trials
  "A law that is only tested runs again, a hundred trials at a time
  with the seeds after its own, until it has had :trials more.  So does
  one whose hypothesis no trial met, where the solver found no input
  either: a rare hypothesis is met in more trials.
  Over the results rs, a law's further trials kept in the
  cache by the law, the options, writ and the code they ran.  Kept, they
  are counted in with the law's first trials of this run, and not run
  again: like a proof, they hold of the code until it changes.  Only
  trials that passed are kept; a failure is reported, and run again.
  The clauses each saw, which a law's forms -- a regex among them --
  could not be written as, are kept by their place in the law."
  [ctx rs opts spec-ns target proof-ns version]
  (let [dir (when-not (= false (:cache opts)) (or (:cache-dir opts) ".writ-cache"))
        f (when dir (trials-file dir [spec-ns target]))
        kept (or (when f (:trials (read-cache f version))) {})
        code (delay (code-of spec-ns target proof-ns))
        fresh (atom {})
        used (atom {})
        st {:ctx ctx :opts opts :dir dir :kept kept :code code :fresh fresh :used used}
        out (par-map #(law-more-trials st %) rs)]
    (when (and f (seq @fresh))
      (try (.mkdirs (io/file dir))
           ;; only what this run read or made: an entry for old code is dropped
           (spit-whole! f (pr-str {:version version :trials (merge @used @fresh)}))
           (catch Throwable _ nil)))
    out))

(defn- reachable-from
  "Every fn of graph g that f reaches through calls."
  [g f]
  (loop [todo (conj clojure.lang.PersistentQueue/EMPTY f), seen #{}]
    (if-let [x (peek todo)]
      (recur (into (pop todo) (remove seen (get g x))) (into seen (get g x)))
      seen)))

(declare check*)

;; --- the spec alone, before the code ----------------------------------------------

(def ^:private ^:dynamic *stub-miss*
  "An atom set when a stand-in for unwritten code is asked what no example
  of its fn says."
  nil)

(defn- stub-fn
  "A stand-in for fn nm, which the target does not define yet: it answers
  at the arguments its examples give, from table (an atom), and nowhere
  else."
  [nm table]
  (fn [& args]
    (let [k (vec args)]
      (if (contains? @table k)
        (get @table k)
        (do (some-> *stub-miss* (reset! true))
            (throw (ex-info (str "`" nm "` is not written yet") {::no-code true})))))))

(defn- example-value
  "Example x's arguments and result, read by ev: nil when reading them
  asks unwritten code what no example says yet, {:error} when they cannot
  be read."
  [ev {:keys [args out]}]
  (binding [*stub-miss* (atom false)]
    (try {:args (mapv ev args) :out (ev out)}
         (catch Throwable ex
           (when-not (::no-code (ex-data ex))
             {:error (or (ex-message ex) (str ex))})))))

(defn- example-pass
  "One pass over the examples todo: [read unread].  Each example read
  gives its fn's stand-in, in tables, its answer there."
  [ev tables problem! todo]
  (reduce (fn [[ok left] {f :fn :keys [args] :as x}]
            (let [v (example-value ev x)]
              (cond (nil? v) [ok (conj left x)]
                    (:error v) (do (problem! (str "example " (pr-str (list* f args))
                                                  " cannot be read: " (:error v)))
                                   [ok left])
                    ;; a fn with no signature has no stand-in: said below
                    :else (do (some-> (get tables f) (swap! assoc (:args v) (:out v)))
                              [(conj ok (merge x v)) left]))))
          [[] []] todo))

(defn- example-values
  "The examples' values, an example whose arguments call the target read
  once the examples it calls have their answers."
  [ev tables problem! examples]
  (loop [todo examples, done [], pass 0]
    (let [[ok left] (example-pass ev tables problem! todo)]
      (if (and (seq left) (seq ok) (< pass 5))
        (recur left (into done ok) (inc pass))
        (do (doseq [{f :fn :keys [args]} left]
              (problem! (str "example " (pr-str (list* f args))
                             " calls the target at arguments no other example gives")))
            (into done ok))))))

(defn- spec-types
  "Each type the spec names: in its signatures, its graphs' states and
  its laws' variables."
  [e anns laws]
  (distinct (concat (mapcat (fn [[_ s]] (conj (:params s) (:ret s))) anns)
                    (vals (into {} (mapcat (comp :states second) (:graphs e))))
                    (for [{:keys [prop]} laws
                          [_ t] (first (leading-foralls (desugar prop)))]
                      t))))

(defn- check-type-draws!
  "Each of types makes values that fit it, or is a problem."
  [ctx tenv seed types problem!]
  (let [drawn (atom 0)]
    (doseq [t types]
      (try
        (dotimes [i 20]
          (let [v (draw ctx t i (+ seed i))]
            (swap! drawn inc)
            (when-not (conforms? t v tenv)
              (throw (ex-info (str "type `" (pr-str t) "` made " (pr-str v) ", which does not fit it") {})))))
        (catch Throwable ex
          (problem! (str "cannot make values of `" (pr-str t) "`: " (or (ex-message ex) (str ex)))))))))

(defn- check-example-values!
  "Example call's arguments args fit params, its result out fits ret, and
  args meet f's :requires, or each that does not is a problem."
  [e tenv ev problem! {f :fn :keys [args out params ret call]}]
  (doseq [[t a i] (map vector params args (range)) :when (not (conforms? t a tenv))]
    (problem! (str "example " call ": argument " (inc i) ", " (pr-str a) ", is not a " (pr-str t))))
  (when-not (conforms? ret out tenv)
    (problem! (str "example " call ": the result " (pr-str out) " is not a " (pr-str ret))))
  (when-let [rq (get-in e [:contracts f :requires])]
    (when-not (try (apply (ev rq) args) (catch Throwable _ false))
      (problem! (str "example " call " breaks `" f "`'s :requires " (pr-str (nth rq 2)))))))

(defn- check-example-fit!
  "Example x fits its fn's signature and :requires, or is a problem."
  [e anns tenv ev problem! {f :fn :keys [args] :as x}]
  (let [{:keys [params ret]} (get anns f)
        call (pr-str (list* f args))]
    (cond
      (nil? params) (problem! (str "example " call ": the spec gives `" f "` no signature"))
      (not= (count params) (count args))
      (problem! (str "example " call " passes " (count args) " argument(s), but `" f "` takes " (count params)))
      :else
      (check-example-values! e tenv ev problem! (assoc x :params params :ret ret :call call)))))

(defn- note-example-run!
  "Note what law nm's run r at example (f args), with its variables env,
  came to: a contradiction of the example, said once, or that it ran."
  [{:keys [tables checked problem!]} nm f args env r]
  (if (= :fail (:result r))
    (when-not (contains? @checked [nm f args])
      (swap! checked conj [nm f args])
      (problem! (str "law `" nm "` contradicts the example " (pr-str (list* f args)) " => "
                     (pr-str (get @(get tables f) (vec args)))
                     (apply str (for [[t v] (:detail r)]
                                  (str "\n    " (pr-str (unqualify-form t)) " => " v)))
                     (str "\n    at " (pr-str (into (sorted-map) env))))))
    (swap! checked conj [::ran nm])))

(defn- run-law-at-examples!
  "Law nm, qualified as qp, run at the arguments of each example of a fn
  it calls on its own variables, its other variables drawn, wherever the
  stand-ins answer."
  [{:keys [ctx tenv seed target ex-vals] :as v} nm qp]
  (let [[bs body] (leading-foralls qp)
        vars (mapv first bs)]
    (doseq [{f :fn :keys [args]} ex-vals
            :let [qnm (symbol (str target) (str f))]
            site (pin-sites qp qnm (count args))
            :let [pinned (site args)]
            :when (and pinned (every? (fn [[v x]] (conforms? (get (into {} bs) v) x tenv)) pinned))
            i (range 10)
            :let [env (merge (into {} (for [[j [v t]] (map-indexed vector bs)
                                            :when (not (contains? pinned v))]
                                        [v (draw ctx t (mod i 30) (+ seed i (* 7919 j)))]))
                             pinned)
                  miss (atom false)
                  r (binding [*stub-miss* miss] (holds (assoc ctx :vars vars) body env))]
            :when (not @miss)]
      (note-example-run! v nm f args env r))))

(defn- vet-law!
  "Law {:name :prop} calls the target, and agrees with the examples it
  can run at, or is a problem."
  [{:keys [publics interns target spec-ns problem!] :as v} {:keys [name prop]}]
  (let [qp (try (qualify (desugar prop) #{} publics interns target spec-ns) (catch Throwable _ nil))]
    (cond
      (nil? qp) nil
      (not (calls-target? qp target))
      (problem! (str "law `" name "` is vacuous: it calls no fn of " target))
      :else
      (run-law-at-examples! v name qp))))

(defn- vet-report
  "The report of a spec checked alone: the problems ps found, and what
  was read and run."
  [spec-ns target ps checked ex-vals types]
  (let [ran (count (filter #(and (vector? %) (= ::ran (first %))) checked))
        r {:ok false :no-code true :spec-ok (empty? ps) :spec spec-ns :target target
           :problems ps :laws [] :examples (count ex-vals) :types (count types)}]
    (assoc r :message
           (str "writ.spec: " spec-ns " against " target ": no implementation yet"
                "\n  the spec alone: " (count types) " types make values that fit them, "
                (count ex-vals) " examples read, " ran " laws run at the examples' arguments"
                (if (empty? ps)
                  (str "\n  nothing in the spec contradicts itself that this could find; write "
                       target " next")
                  (str "\n\n" (str/join "\n\n" ps)))))))

(defn- vet
  "The spec checked alone, when its target has no source yet: what can be
  said of it before any code is written.  Each type it names is drawn and
  conforms; each example fits its fn's signature and :requires; each
  graph is wired by the signatures; each law calls the target; and each
  law that calls a fn on its own variables is run at that fn's examples,
  the target's fns answering there and nowhere else, so a law that
  contradicts an example fails now, not after the code is written.  A
  report with :ok false, since there is no code, and :no-code true."
  [spec-ns opts]
  (let [e (with-uses (assoc (get @registry spec-ns) ::ns spec-ns))
        target (or (:target opts) (:target e))
        e (assoc e :target target)
        {:keys [anns]} e
        made? (not (find-ns target))
        tns (create-ns target)
        tables (into {} (for [[nm _] anns] [nm (atom {})]))
        _ (doseq [[nm table] tables
                  :when (or made? (not (ns-resolve tns nm)))]
            (intern tns nm (stub-fn nm table)))
        wrapped (atom [])]
    (try
      (let [_ (reset! wrapped (wrap! e))
            refs (refines-of e)
            tenv (type-env-of e spec-ns)
            publics (set (keys (ns-publics tns)))
            interns (set (keys (ns-interns (the-ns spec-ns))))
            ctx {:ev (evaluator spec-ns) :tenv tenv :draws (atom {})}
            ev (fn [f] (binding [*ns* (the-ns spec-ns)] (eval f)))
            seed (or (:seed opts) 42)
            laws (-> (vec (:laws e))
                     (into (ensures-laws e))
                     (into (mapcat #(graph-obligations % refs (:invariants e) (:contracts e)) (:graphs e))))
            problems (atom [])
            problem! #(swap! problems conj %)
            ex-vals (example-values ev tables problem! (keep :example laws))
            types (spec-types e anns laws)
            v {:ctx ctx :tenv tenv :seed seed :target target :spec-ns spec-ns :ex-vals ex-vals
               :tables tables :checked (atom #{}) :problem! problem!
               :publics publics :interns interns}]
        (check-type-draws! ctx tenv seed types problem!)
        (doseq [x ex-vals] (check-example-fit! e anns tenv ev problem! x))
        ;; each graph is wired by the signatures
        (doseq [g (:graphs e), err (graph-flow-errors g anns refs)]
          (problem! err))
        ;; a guard's own laws are about the spec's test, not the code
        (doseq [law laws :when (not (or (:example law) (:guard-law law)))]
          (vet-law! v law))
        (vet-report spec-ns target @problems @(:checked v) ex-vals types))
      (finally
        (unwrap! @wrapped)
        (when made? (remove-ns target))))))

;; --- which ways the code's tests went -------------------------------------------

(def ^:private coverage
  "[target id] -> the outcomes the test with that id had, while a check of
  the target ran its laws."
  (atom {}))

(defn -cov
  "Note that test id of target came out v, and give v back."
  [target id v]
  (swap! coverage update [target id] (fnil conj #{}) (boolean v))
  v)

(def ^:private combos
  "[target id] -> the truth of each operand of an `and` or an `or`, one
  vector per evaluation, :throw for an operand that threw run on its own."
  (atom {}))

(defn -combo
  "An `and` (op :and) or `or` of the thunks fs, as Clojure evaluates it:
  the value it gives, its throws.  Each operand it would skip is run too,
  its throw caught, so the trial notes how every operand came out."
  [target id op fs]
  (let [n (count fs)
        decided (fn [v] (if (= :and op) (not v) (boolean v)))]
    (loop [i 0, outs [], result (if (= :and op) true nil), done false]
      (if (= i n)
        (do (swap! combos update [target id] (fnil conj #{}) outs)
            result)
        (if done
          (let [o (try (boolean ((nth fs i))) (catch Throwable _ :throw))]
            (recur (inc i) (conj outs o) result true))
          (let [v ((nth fs i))]
            (recur (inc i) (conj outs (boolean v)) v (decided v))))))))

(def ^:private ties
  "[target id] -> what a sort of the code saw while the laws ran: :ran,
  the times it ran on two items or more, :tied, the times two of them had
  the same key -- vector keys alike in all but their last part -- and
  :vector when its keys were vectors."
  (atom {}))

(defn- note-ties! [target id ks]
  (when (next ks)
    (swap! ties update [target id]
           (fn [m]
             (let [vec? (every? #(and (vector? %) (< 1 (count %))) ks)
                   tied (if vec?
                          (< (count (distinct (map pop ks))) (count ks))
                          (< (count (distinct ks)) (count ks)))]
               (cond-> (update m :ran (fnil inc 0))
                 vec? (assoc :vector true)
                 tied (update :tied (fnil inc 0))))))))

(def ^:dynamic *flip-ties*
  "The [target id] of the sorts a stand-in runs with their ties the other
  way round: what a wrong tie-break, or none, would do."
  #{})

(defn- tie-group
  "What two items must share to be tied: a vector key but its last part,
  any other key whole."
  [k]
  (if (and (vector? k) (< 1 (count k))) (pop k) k))

(defn -sort-by
  "(sort-by kf coll), its items' keys noted for target's sort id; under
  *flip-ties*, each run of tied items reversed."
  [target id kf coll]
  (let [ks (mapv kf coll)]
    (note-ties! target id ks)
    (let [sorted (sort-by kf coll)]
      (if (contains? *flip-ties* [target id])
        (mapcat reverse (partition-by #(tie-group (kf %)) sorted))
        sorted))))

(defn -pick-by
  "(op kf x ...), min-key or max-key, its items' keys noted; under
  *flip-ties*, the other of tied items picked."
  [target id op kf xs]
  (note-ties! target id (mapv kf xs))
  (if (contains? *flip-ties* [target id])
    (apply op kf (reverse xs))
    (apply op kf xs)))

(defn- choice-form?
  "Is f (max a b) or (min a b)?"
  [f]
  (and (seq? f) (contains? '#{max min} (first f)) (= 3 (count f))))

(defn- combo-form?
  "Is f an `and` or `or` of two or more operands, none of which recurs?"
  [f]
  ;; an operand that recurs is in the tail of the fn around it,
  ;; and a thunk would take the recur: that one is left as it is
  (and (seq? f) (contains? '#{and or} (first f)) (< 2 (count f))
       (not-any? #(= 'recur %) (tree-seq coll? seq f))))

(defn- sort-by-form?
  "Is f (sort-by kf coll)?"
  [f]
  (and (seq? f) (= 'sort-by (first f)) (= 3 (count f))))

(defn- pick-by-form?
  "Is f (min-key kf x ...) or (max-key kf x ...)?"
  [f]
  (and (seq? f) (contains? '#{min-key max-key} (first f)) (<= 3 (count f))))

(defn- apply-pick-by-form?
  "Is f (apply min-key kf xs) or (apply max-key kf xs)?"
  [f]
  (and (seq? f) (= 'apply (first f)) (contains? '#{min-key max-key} (second f)) (= 4 (count f))))

(defn- choice-as-if
  "(max a b) or (min a b) as an if, so its test is noted."
  [walk f]
  (let [x (gensym "max__") y (gensym "max__")]
    (list 'let [x (walk (nth f 1)) y (walk (nth f 2))]
          (list 'if (list (if (= 'max (first f)) '>= '<=) x y) x y))))

(defn- probed-combo
  "An `and` or `or` run by -combo, its operands noted in found."
  [walk found ids target f]
  (let [id (swap! ids inc)
        parts (vec (rest f))]
    (swap! found assoc id {:op (keyword (name (first f))) :parts parts})
    (list `-combo (list 'quote target) id (keyword (name (first f)))
          (vec (for [p parts] (list 'fn [] (walk p)))))))

(defn- probed-sort-by
  "A sort-by run by -sort-by, noted in found."
  [walk found ids target f]
  (let [id (swap! ids inc)]
    (swap! found assoc id {:op :sort-by :form f})
    (list `-sort-by (list 'quote target) id (walk (nth f 1)) (walk (nth f 2)))))

(defn- probed-pick-by
  "A min-key or max-key run by -pick-by, noted in found."
  [walk found ids target f]
  (let [id (swap! ids inc)]
    (swap! found assoc id {:op :pick-by :form f})
    (list `-pick-by (list 'quote target) id (first f) (walk (nth f 1)) (vec (map walk (drop 2 f))))))

(defn- probed-apply-pick-by
  "An (apply min-key ...) or (apply max-key ...) run by -pick-by, noted
  in found."
  [walk found ids target f]
  (let [id (swap! ids inc)]
    (swap! found assoc id {:op :pick-by :form f})
    (list `-pick-by (list 'quote target) id (second f) (walk (nth f 2)) (walk (nth f 3)))))

(defn- probe-combos
  "form with each `and` and `or` of two or more operands run by -combo:
  [form' combos], combos id -> {:op :parts}, the operands as written."
  [form target ids]
  (let [found (atom {})
        walk (fn walk [f]
               (cond
                 (and (seq? f) (= 'quote (first f))) f
                 ;; (max a b) and (min a b) choose: as an if, its test noted
                 (choice-form? f) (choice-as-if walk f)
                 (combo-form? f) (probed-combo walk found ids target f)
                 ;; a sort, and an arg-min or arg-max: whether a trial ever
                 ;; gave two items the same key, the case a tie-break decides
                 (sort-by-form? f) (probed-sort-by walk found ids target f)
                 (pick-by-form? f) (probed-pick-by walk found ids target f)
                 (apply-pick-by-form? f) (probed-apply-pick-by walk found ids target f)
                 (seq? f) (apply list (map walk f))
                 (vector? f) (mapv walk f)
                 (map? f) (into {} (map (fn [[k v]] [(walk k) (walk v)])) f)
                 :else f))]
    [(walk form) @found]))

(def ^:private tie-runs
  "Fewer runs than this with two items of one key leave a tie-break
  barely tried: where the tie falls, among which items, decides whether a
  wrong tie-break shows."
  20)

(declare related-gen reachable-fns)

(defn- tie-witnesses
  "Up to k inputs of signed fn nm at which its result changes when the
  ties of sort key go the other way round: the inputs at which a wrong
  tie-break, or none, shows.  Such inputs are rare, so they are looked
  for among many draws, the fn alone run on each.  [[param ...] [args ...]]."
  [target nm sig ctx seed key k]
  (let [v (ns-resolve (the-ns target) nm)
        real (when (var? v) @v)
        params (vec (take (count (:params sig)) (first (:arglists (meta v)))))
        bs (mapv (fn [i t] [(or (get params i) (symbol (str "arg" i))) t]) (range) (:params sig))
        gens (try (related-gen bs (:tenv ctx)) (catch Throwable _ nil))
        g (when gens (if (= (count gens) (count bs)) (apply gen/tuple gens) (first gens)))
        run (fn [f args] (try {:ok (apply f args)} (catch Throwable _ ::threw)))
        flipped (fn [& args] (binding [*flip-ties* #{key}] (apply real args)))]
    (when (and (fn? real) g)
      [(mapv first bs)
       (->> (random/split-n (random/make-random (+ seed (hash key))) 3000)
            (map-indexed (fn [i r] (vec (rose/root ((:gen g) r (mod i 30))))))
            (filter #(not= (run real %) (run flipped %)))
            distinct
            (take k)
            vec)])))

(defn- tie-sorts-of
  "The sorts in sorts that signed fn nm reaches.  The laws' trials need
  not have tied any: that they seldom do is why their ties are looked for."
  [target nm sorts]
  (let [reach (reachable-fns target nm)]
    (filter #(contains? reach (:fname %)) sorts)))

(defn- tie-flips
  "Stand-ins for signed fn nm: the real fn with the ties of a sort it
  reaches the other way round, each kept only with an input at which its
  result differs from the real fn's, where the laws that call nm are then
  run."
  [target nm sig ctx seed sorts]
  (vec (for [{:keys [key form]} (tie-sorts-of target nm sorts)
             :let [[ps ds] (tie-witnesses target nm sig ctx seed key 1)
                   d (first ds)]
             :when d]
         {:desc (str "puts tied items of " (pr-str form) " the other way round, as a wrong tie-break"
                     " would, and differs from the real fn on " (pr-str (zipmap ps d)))
          :kind :mutant
          :args d
          :make (fn [real] (fn [& args] (binding [*flip-ties* #{key}] (apply real args))))})))

(declare rejects-at-env)

(defn- tie-trials
  "Each law only tested, run as well at the inputs where the order of tied
  items decides a signed fn's result -- found by turning the ties of the
  sorts it reaches the other way round -- the law's other variables drawn
  a few times.  A random trial seldom makes such a tie where it counts, so
  a wrong tie-break would pass every other trial.  A law that fails there
  fails, with that input."
  [results ctx anns target sorts seed]
  (let [;; a map is the same value in any order, but code that leans on the
        ;; order it was built in reads it one way: each input in both
        reorder (fn [d] (walk/postwalk #(if (and (map? %) (not (record? %)) (< 1 (count %)))
                                          (into (empty %) (reverse (seq %)))
                                          %)
                                       d))
        witnesses (into {} (for [[nm sig] anns
                                 {:keys [key]} (tie-sorts-of target nm sorts)
                                 :let [[_ ds] (tie-witnesses target nm sig ctx seed key 6)]
                                 :when (seq ds)]
                             ;; not distinct: a map and its reordering are equal
                             [[nm key] (vec (mapcat (fn [d] [d (reorder d)]) ds))]))
        by-fn (reduce (fn [m [[nm _] ds]] (update m nm into ds)) {} witnesses)]
    (if (empty? by-fn)
      results
      (mapv (fn [r]
              (if-not (and (= :tested (:status r)) (:prop r))
                r
                (or (first (for [[nm ds] by-fn
                                 :let [qnm (symbol (name target) (name nm))]
                                 d ds
                                 :let [env (rejects-at-env ctx (:prop r) qnm d 5 seed)]
                                 :when env]
                             (assoc r :status :failed :counterexample (:env env) :detail (:detail env)
                                    :found-by :tie)))
                    r)))
            results))))

(defn- untied-sorts
  "The sorts, arg-mins and arg-maxes of the code that ran on two items or
  more while no trial gave two of them the same key: what decides between
  equal items -- a tie-break, or the order they came in -- no law tries."
  [target found]
  (let [seen @ties]
    (vec (for [[id {:keys [op form] fname :fn}] (sort-by key found)
               :when (contains? #{:sort-by :pick-by} op)
               :let [obs (get seen [target id])]
               :when (pos? (:ran obs 0))
               :let [vector-keys? (:vector obs)
                     tied (:tied obs 0)]
               :when (< tied tie-runs)]
           (str "`" fname "`: " (pr-str form)
                (if vector-keys?
                  " had two items alike in all but the last part of their keys "
                  " had two items with the same key ")
                (if (zero? tied) "in none" (str "in only " tied)) " of the " (:ran obs) " times it ran, so"
                (if vector-keys?
                  " its tie-break is barely tried"
                  (str " which of equal items " (if (= :sort-by op) "comes first" "it picks") " is barely tried"))
                ": build a law with two such items")))))

(defn- combo-thunk-body
  "The body of thunk th, (fn [] body) as -combo is given it, or nil."
  [th]
  (when (and (seq? th) (contains? '#{fn fn*} (first th)))
    (let [[a b] (rest th)]
      (cond (vector? a) b
            (and (seq? a) (vector? (first a))) (second a)))))

(defn- shown-test
  "Test t as the code wrote it: a local a macro bound, in denv, shown as
  what it holds, and an and or or that -combo runs as the and or or."
  [t denv]
  (walk/postwalk
    #(cond
       (and (symbol? %) (contains? denv %)) (get denv %)
       (and (seq? %) (= `-combo (first %)) (= 5 (count %)) (vector? (nth % 4)))
       (cons (symbol (name (nth % 3))) (map combo-thunk-body (nth % 4)))
       :else %)
    t))

(defn- unnoted-test?
  "Is the test t of an if whose else is b one that says nothing of the
  code: a constant, a case's last test, or a test a macro wrote?"
  [t b denv]
  (or (or (keyword? t) (true? t) (number? t) (string? t))
      ;; a case's last test, whose else is its no-match
      ;; throw: a value of a closed type always matches
      (and (seq? b) (= 'throw (first b))
           (some #(and (string? %) (str/starts-with? % "No matching clause"))
                 (tree-seq coll? seq b)))
      ;; a test a macro wrote, (chunked-seq? (seq s__25))
      ;; in a for or (seq? G__31) in a destructuring:
      ;; the code says nothing there
      (some #(and (symbol? %) (re-find #"__\d+(__auto__)?$" (name %)))
            (tree-seq coll? seq (shown-test t denv)))))

(defn- walk-let-bindings
  "A let* or loop* f walked, each local a macro bound noted in denv as
  what it holds."
  [walk f denv]
  (let [[op bs & body] f
        [bs' denv'] (reduce (fn [[out d] [b init]]
                              [(conj out b (walk init d))
                               (if (and (symbol? b) (re-find #"__" (name b)))
                                 (assoc d b (shown-test init d))
                                 d)])
                            [[] denv] (partition 2 bs))]
    (apply list op bs' (map #(walk % denv') body))))

(defn- probed-if
  "An if f walked, its test noted by -cov and in tests unless it says
  nothing of the code."
  [walk tests ids target f denv]
  (let [[_ t _ b] f]
    (if (unnoted-test? t b denv)
      (apply list 'if t (map #(walk % denv) (drop 2 f)))
      (let [id (swap! ids inc)]
        (swap! tests assoc id (shown-test t denv))
        (apply list 'if (list `-cov (list 'quote target) id (walk t denv))
               (map #(walk % denv) (drop 2 f)))))))

(defn- probe-tests
  "form, its macros expanded, with each if's test noted by -cov: [form'
  tests], tests id -> the test as written.  A test on a local that an
  `and` or `or` bound shows the expression bound."
  [form target ids]
  (let [tests (atom {})
        walk (fn walk [f denv]
               (cond
                 (and (seq? f) (= 'quote (first f))) f
                 (and (seq? f) (contains? '#{let* loop*} (first f)) (vector? (second f)))
                 (walk-let-bindings walk f denv)
                 (and (seq? f) (= 'if (first f)) (<= 3 (count f) 4))
                 (probed-if walk tests ids target f denv)
                 (seq? f) (apply list (map #(walk % denv) f))
                 (vector? f) (mapv #(walk % denv) f)
                 (map? f) (into {} (map (fn [[k v]] [(walk k denv) (walk v denv)])) f)
                 :else f))]
    [(walk form {}) @tests]))

(defn- install-probes!
  "Each defn of target replaced by itself with its tests noted: the vars
  and their fns as they were, and id -> {:fn :test}; nil when the source
  cannot be read so."
  [target]
  (try
    (let [ids (atom 0)
          tns (the-ns target)
          made (vec (for [f (book/read-forms (source-url target))
                          :when (and (seq? f) (contains? '#{defn defn-} (first f)))
                          :let [{:keys [name params body]} (defn-parts f)
                                v (ns-resolve tns name)]
                          :when (and (var? v) (fn? @v) (vector? params))
                          :let [[combined cs] (probe-combos (cons 'do body) target ids)
                                expanded (binding [*ns* tns] (walk/macroexpand-all combined))
                                [probed tests] (probe-tests expanded target ids)
                                g (binding [*ns* tns] (eval (list 'fn params probed)))]]
                      [v @v g (into {} (for [[id t] tests] [id {:fn name :test t}]))
                       (into {} (for [[id c] cs] [id (assoc c :fn name)]))]))]
      (doseq [[v _ g] made] (alter-var-root v (constantly g)))
      {:restore (mapv (fn [[v f]] [v f]) made)
       :tests (apply merge {} (map #(nth % 3) made))
       :combos (apply merge {} (map #(nth % 4) made))})
    (catch Throwable _ nil)))

(defn- nil-tested-local
  "The local operand part tests for nil -- x, (some? x), (seq x) or
  (not (nil? x)) -- or nil."
  [part]
  (cond (symbol? part) part
        (and (seq? part) (contains? '#{some? seq} (first part))) (second part)
        (and (seq? part) (= 'not (first part)) (seq? (second part))
             (= 'nil? (first (second part)))) (second (second part))
        :else nil))

(defn- guards-later?
  "Does operand i, part, guard the operands after it, parts being all of
  them: a nil test of a local they read, or (contains? m k) where they
  read k in m?"
  [part i parts]
  ;; a nil test of a local the later operands read guards them:
  ;; where it fails they cannot say anything of their own
  (let [x (nil-tested-local part)]
    (or (and (symbol? x)
             (some #(some #{x} (tree-seq coll? seq %)) (drop (inc i) parts)))
        ;; (contains? m k) guards a later read of k in m:
        ;; where k is absent the read is nil, and says
        ;; nothing of its own
        (and (seq? part) (= 'contains? (first part)) (= 3 (count part))
             (some (fn [later]
                     (let [xs (set (tree-seq coll? seq later))]
                       (and (contains? xs (nth part 1)) (contains? xs (nth part 2)))))
                   (drop (inc i) parts))))))

(defn- undecided-parts
  "The operands of the code's `and`s and `or`s that no trial saw decide it
  on their own: false while every other operand of an `and` was true, or
  true while every other of an `or` was false.  An operand counts only
  where it once came out that way with the others run cleanly, so a
  guard and what it guards, (and (some? x) (pos? (:n x))), says nothing."
  [target found]
  (let [seen @combos]
    (vec (for [[id {:keys [op parts] fname :fn}] (sort-by key found)
               :let [obs (get seen [target id])]
               :when (seq obs)
               [i part] (map-indexed vector parts)
               :let [deciding (if (= :and op) false true)
                     others (if (= :and op) true false)
                     clean (filter #(and (= deciding (nth % i)) (not-any? #{:throw} %)) obs)
                     alone (some #(every? (fn [[j o]] (or (= j i) (= o others))) (map-indexed vector %)) clean)]
               :when (and (seq clean) (not alone) (not (guards-later? part i parts)))]
           (str "`" fname "`: in " (pr-str (cons (symbol (name op)) parts)) ", " (pr-str part) " was never "
                deciding " while the others were " others
                "; each time it was " deciding ", another was too")))))

(defn- one-sided-tests
  "The tests of the code the laws took one way only, as notes."
  [target tests]
  (let [seen @coverage]
    (vec (for [[id {:keys [test] fname :fn}] (sort-by key tests)
               :let [outs (get seen [target id])]
               :when (= 1 (count outs))]
           (str "`" fname "`: " (pr-str test) " was never " (if (contains? outs true) "false" "true"))))))

(defn- unwritten?
  "Does target have no namespace loaded and no source to load it from?"
  [target]
  (and (symbol? target) (not (find-ns target)) (not (ns-resource target))))

(defn- clear-probe-notes!
  "Drop what earlier checks noted of target t's tests, operands and sorts."
  [t]
  (swap! coverage #(into {} (remove (fn [[[x] _]] (= x t))) %))
  (swap! combos #(into {} (remove (fn [[[x] _]] (= x t))) %))
  (swap! ties #(into {} (remove (fn [[[x] _]] (= x t))) %)))

(defn- install-check-probes
  "The probes of target and of each component in comps that is written,
  their earlier notes dropped, each with its :target; nil when opts turn
  :coverage off."
  [target comps opts]
  (when-not (false? (:coverage opts))
    (vec (for [t (cons target comps)
               :when (not (unwritten? t))]
           (do (require t)
               (clear-probe-notes! t)
               (assoc (install-probes! t) :target t))))))

(defn- probe-tie-sorts
  "The sorts, arg-mins and arg-maxes of target's code among probes, each
  {:key [target id] :form :fname}."
  [probes target]
  (vec (for [{t :target :keys [combos]} probes
             :when (= t target)
             [id {:keys [op form] fname :fn}] combos
             :when (contains? #{:sort-by :pick-by} op)]
         {:key [t id] :form form :fname fname})))

(defn- component-reach
  "A component's fns the target's code reaches, through its own helpers,
  qualified: what the spec's builders call is not the code's."
  [target comps]
  (let [g (merge (try (call-graph target) (catch Throwable _ {}))
                 (into {} (for [c comps
                                [f gs] (try (call-graph c) (catch Throwable _ {}))]
                            [(symbol (str c) (str f))
                             (set (map #(if (namespace %) % (symbol (str c) (str %))) gs))])))]
    (loop [todo (keys (try (call-graph target) (catch Throwable _ {}))), seen #{}]
      (if-let [x (first todo)]
        (if (contains? seen x) (recur (rest todo) seen)
            (recur (concat (rest todo) (get g x)) (conj seen x)))
        seen))))

(defn- coverage-notes
  "The cases of target's code, and of the components' code it reaches
  (reached, a delay), that report r's laws never tried, as notes."
  [probes target reached r]
  (let [only-reached (fn [t m] (into {} (filter #(contains? @reached (symbol (str t) (str (:fn (val %))))) m)))]
    (when (and (seq probes) (seq (:laws r)) (not (:no-code r)))
      (mapcat (fn [{t :target :keys [tests combos]}]
                (if (= t target)
                  (concat (one-sided-tests t tests) (undecided-parts t combos)
                          (untied-sorts t combos))
                  (map #(str/replace-first % "`" (str "`" t "/"))
                       (concat (one-sided-tests t (only-reached t tests))
                               (undecided-parts t (only-reached t combos))
                               (untied-sorts t (only-reached t combos))))))
              probes))))

(defn- with-coverage-notes
  "Report r with notes, the cases its laws never tried, said."
  [r notes]
  (cond-> r
    (seq notes)
    (-> (assoc :one-way-tests (vec notes))
        (update :message str
                "\n\n  tests of the code no law took both ways; each is a case the laws never"
                " try. If it can happen, say what the code does then:\n"
                (str/join "\n" (map #(str "    " %) (take 12 notes)))))))

(defn check
  "Check a spec namespace against its target (or opts :target).  Returns a
  report map; :ok says whether everything held and :message explains any
  failure.  opts: :target, :trials (test.check runs per law, default 100),
  :seed (default random; each law's report carries the one it used) and
  :max-size (the largest generated size, default 50), :adequacy (false
  skips the gap check; :mutants adds mutants of each fn's source to its
  stand-ins), :prove (false skips the prover), :fuel (the
  rewrites the prover may make on one attempt, default 20000) and :require
  (:proved or :tested, in place of the spec's own), :prover (knobs of
  the prover over writ.prove/default-config, for a bench to try) and
  :profile (true attaches each symbolic law's quantified-instantiation profile
  and its bounded text summary), :explain (true
  gives each law the prover tried its :attempts, and the report the
  goals a tested law's proof got stuck on) and :parallel (false runs the
  laws one at a time, on the calling thread). :bundle is a path to write
  replayable proof evidence to; writ.bundle/verify checks it without
  loading the project or searching."
  ([spec-ns] (check spec-ns {}))
  ([spec-ns opts]
   (binding [*parallel* (and *parallel* (not (false? (:parallel opts))))]
     (require spec-ns)
     (let [target (or (:target opts) (:target (get @registry spec-ns)))]
       (if (unwritten? target)
         (vet spec-ns opts)
         ;; the code's tests noted while its laws run: a test that only ever
         ;; went one way is a case no law tries
         (let [_ (require target)
               ;; the target, and each component it builds on: what this spec's
               ;; laws never make a component do is a case of the workflow too
               comps (keep #(do (require %) (:target (get @registry %))) (:uses (get @registry spec-ns)))
               probes (install-check-probes target comps opts)]
           (try
             (let [r (binding [*target-originals* (into {} (mapcat :restore probes))]
                       (check* spec-ns (assoc opts ::tie-sorts (probe-tie-sorts probes target))))
                   reached (delay (component-reach target comps))]
               (with-coverage-notes r (coverage-notes probes target reached r)))
             (finally
               (doseq [p probes, [v f] (:restore p)] (alter-var-root v (constantly f)))))))))))

(defn- check-opts!
  "Fail on a :record or :bundle in opts that is not a path."
  [opts]
  (when (and (contains? opts :record) (not (string? (:record opts))))
    (fail! "`check` :record is a path to write the report to, had: " (pr-str (:record opts))))
  (when (and (contains? opts :bundle) (not (string? (:bundle opts))))
    (fail! "`check` :bundle is a path to write replayable proof evidence to, had: " (pr-str (:bundle opts)))))

(defn- check-clock
  "A check's clock: :timed runs (f) as phase k and adds its time, and
  :timings gives each phase's time, in ms, and the total so far, for the
  report's :timings."
  []
  (let [t0 (System/nanoTime)
        clock (atom (zipmap [:static :tests :prover :more-trials :adequacy :graphs] (repeat 0)))]
    {:timed (fn [k f] (let [t (System/nanoTime)]
                        (try (f) (finally (swap! clock update k + (quot (- (System/nanoTime) t) 1000000))))))
     :timings #(assoc @clock :total (quot (- (System/nanoTime) t0) 1000000))}))

(defn- check-start
  "The state a check of spec-ns starts from: its clock, the spec's entry,
  its laws, lemmas first, and its static check, with the report's :base."
  [spec-ns opts]
  (let [{:keys [trials seed max-size] :or {trials 100 max-size 50}} opts
        {:keys [timed] :as clock} (check-clock)
        e (entry spec-ns (:target opts) (:proof opts))
        {:keys [target anns data laws]} e
        proof-e (::proof e)
        lemma-names (set (map :name (:lemmas proof-e)))
        ;; lemmas first, so a law proved after them may cite them
        laws (into (mapv #(assoc % :lemma true) (:lemmas proof-e)) laws)
        static (timed :static #(static-check e))
        ambiguous (when (:ok static) (ambiguous-names e spec-ns))
        base (cond-> {:spec spec-ns :target target
                      :static (if (:ok static) {:ok true} static)
                      :unspecified (vec (sort (for [[nm private?] (:defns static)
                                                     :when (and (not private?) (not (contains? anns nm)))]
                                                 nm)))}
               (seq ambiguous) (assoc :ambiguous (mapv :name ambiguous) ::ambiguous ambiguous))]
    (assoc clock :spec-ns spec-ns :opts opts :trials trials :seed seed :max-size max-size
           :e e :target target :anns anns :data data :proof-e proof-e :lemma-names lemma-names
           :laws laws :static static :ambiguous ambiguous :base base)))

(defn- static-failure-report
  "The report of a check that stops at its static rules or an ambiguous
  name: it checks no law."
  [{:keys [base timings]}]
  (let [r (assoc base :ok false :laws [] :gaps [] :calls [] :flows [] :machines [] :graphs [])]
    (assoc r :message (format-report r) :timings (timings))))

(defn- all-laws
  "Every law a check runs: the deferred termination laws, then laws, the
  spec's ensures, its components' laws and its graphs' obligations."
  [e deferred laws refs]
  (-> (vec deferred)
      (into (vec laws))
      (into (ensures-laws e))
      (into (component-laws e))
      (into (mapcat #(graph-obligations % refs (:invariants e) (:contracts e)) (:graphs e)))))

(defn- numeric-fns-of
  "The fns anns signs as giving a number."
  [anns]
  (into #{} (keep (fn [[k s]] (when (contains? '#{Nat Int Float Double}
                                               (plain (:ret s)))
                                k)))
        anns))

(defn- check-seeds
  "The values the target's code tests, with the keys the spec's own
  helpers test, which a law about an unwritten target, or one that names
  a case, is about too."
  [target spec-ns]
  (let [spec-forms (try (book/read-forms (source-url spec-ns)) (catch Throwable _ nil))]
    (-> (code-seeds target)
        (update ::fields #(merge-with into (field-literals spec-forms) %))
        (update ::compares #(merge-with into (compared-fields spec-forms) %)))))

(defn- spec-helpers
  "The spec's own one-expression fns, which an exists over an integer's
  bounds is read through: name -> [params body]."
  [spec-ns publics]
  (into {} (for [f (book/read-forms (source-url spec-ns))
                 :when (and (seq? f) (contains? '#{defn defn-} (first f)))
                 :let [{:keys [name params body]} (defn-parts f)]
                 :when (and (vector? params) (not-any? #{'&} params)
                            (every? symbol? params) (= 1 (count body))
                            (not (contains? publics name)))]
             [name [params (first body)]])))

(defn- with-check-env
  "State st with what the laws are run in: the types, every law, the
  names they may call and the context their trials draw in."
  [{:keys [e spec-ns target anns data proof-e static laws] :as st}]
  (let [refs (refines-of e)
        tenv (type-env-of e spec-ns)
        data-tenv (tenv-of data)
        deferred (mapv #(termination/law % (get anns (:fn %)))
                       (:decreases-obligations static))
        ;; decreases-via's hint for each of its fn's laws; a law's own
        ;; hint, by its generated name, wins
        deferred-hints (into {} (for [{:keys [name fn]} deferred
                                      :let [h (get-in proof-e [:decreases-via fn])]
                                      :when h]
                                  [name h]))
        laws (all-laws e deferred laws refs)
        _ (validate-law-names! laws)
        publics (set (keys (ns-publics (the-ns target))))
        interns (set (keys (ns-interns (the-ns spec-ns))))
        proof-own* (proof-own (:ns proof-e))
        opaque (into (set publics) interns)
        numeric-fns (numeric-fns-of anns)
        seeds (check-seeds target spec-ns)
        ctx {:ev (evaluator spec-ns) :tenv (assoc tenv ::seeds seeds)
             ;; the values drawn with a fixed seed, made once a check
             :draws (atom {})}]
    (assoc st :refs refs :tenv tenv :data-tenv data-tenv :deferred-hints deferred-hints
           :laws laws :publics publics :interns interns :proof-own* proof-own*
           :opaque opaque :numeric-fns numeric-fns :ctx ctx
           :helpers (spec-helpers spec-ns publics))))

(defn- law-tested
  "Law's trials, qp its proposition qualified, with its flags carried."
  [{:keys [ctx trials seed max-size]}
   {:keys [name explain graph total lemma step-of witness guard-law example termination]} qp]
  (cond-> (let [t (System/nanoTime)
                r (test-law ctx {:name name :prop qp :witness witness :termination termination}
                            {:trials trials :seed seed :max-size max-size})
                r (if (and termination (:no-hypothesis r))
                    (-> r
                        (assoc :status :tested :held 0 :unreachable-path true)
                        (dissoc :no-hypothesis :counterexample :detail :error))
                    r)]
            (assoc r :prop qp :test-ms (quot (- (System/nanoTime) t) 1000000)))
    explain (assoc :explain explain)
    graph (assoc :graph graph)
    step-of (assoc :step-of step-of)
    guard-law (assoc :guard-law true)
    termination (assoc :termination true)
    example (assoc :example example)
    total (assoc :total true)
    lemma (assoc :lemma true)))

(defn- checked-law
  "What law came to: vacuous when it calls no fn of the target or holds
  of any code, else its trials."
  [{:keys [helpers publics interns target spec-ns proof-own* data-tenv opaque numeric-fns] :as st}
   {:keys [name prop lemma guard-law] :as law}]
  (let [p (eliminate-exists (desugar prop) helpers)]
    (try
      (lw/check-prop-shape! p)
      (let [qp (qualify p #{} publics interns target spec-ns
                        (if lemma proof-own* {}))]
        ;; a lemma is proof, not contract: one about
        ;; clojure.core alone is a fact the proof uses
        (cond
          ;; a guard's own laws are about the spec's
          ;; test, not the code: that some value passes it
          (and (not lemma) (not guard-law) (not (calls-target? qp target)))
          {:law name :status :vacuous
           :why (str "it calls no fn of " target)}

          (and (not lemma) (not guard-law) (try-prove p data-tenv opaque numeric-fns))
          {:law name :status :vacuous
           :why (str "writ.norm proves it without looking at the "
                     "implementation, so any code satisfies it")}

          :else
          (law-tested st law qp)))
      ;; a law that cannot be run (a malformed
      ;; proposition, a type with no generator)
      ;; fails with the reason, not the whole check
      (catch Throwable ex
        {:law name :status :failed :counterexample {} :detail []
         :error (or (ex-message ex) (str ex))}))))

(defn- with-law-results
  "State st with what the assumptions and the laws came to, run while
  the assumed fns are wrapped."
  [{:keys [e ctx publics interns target spec-ns trials seed max-size timed laws] :as st}]
  (let [;; only what this check wrapped is unwrapped after it, so a
        ;; caller's own instrument stays in place
        wrapped (wrap! e)
        assumed (timed :tests
                       #(try (assumption-results e ctx publics interns target spec-ns
                                                 {:trials trials :seed seed :max-size max-size})
                             (catch Throwable ex (unwrap! wrapped) (throw ex))))
        results (timed :tests #(try
                                 (par-map (fn [law] (checked-law st law)) laws)
                                 (finally (unwrap! wrapped))))]
    (assoc st :assumed assumed :results results)))

(defn- prover-opts
  "The check's opts, with what the prover is given: hints, the proof
  namespace, what the static check and imports proved, and what held of
  the assumptions."
  [{:keys [opts deferred-hints proof-e static e assumed]} imports]
  (assoc opts ::hints (merge deferred-hints (:hints proof-e)) ::proof-ns (:ns proof-e)
         ::loop-proofs (:loop-proofs static)
         ::loop-evidence (:loop-evidence static)
         ::components (::components e)
         ::uses (:uses e)
         ::imports (:lemmas imports)
         ::import-evidence (:evidence imports)
         ;; what held is given to the prover
         ::assumed {:sigs (into {} (for [{f :fn sig :sig st :status} assumed
                                         :when (and f (= :held st))]
                                     [f sig]))
                    :lemmas (vec (for [{a :assumption p :prop st :status} assumed
                                       :when (and a (= :held st))]
                                   {:name a :prop p}))}))

(defn- with-proof-run
  "State st with the evidence level it holds the laws to, its imports,
  and the prover's run over the results."
  [{:keys [opts e lemma-names results spec-ns target data refs anns ctx timed] :as st}]
  (let [level (or (:require opts) (:require e) :tested)
        _ (check-level! "`check`" level)
        results (mapv #(cond-> % (contains? lemma-names (:law %)) (assoc :lemma true)) results)
        imports (imports-of spec-ns e opts)
        proof-run (timed :prover #(prove-laws {:results results :opts (prover-opts st imports)
                                               :target target :spec-ns spec-ns
                                               ;; a refined field is read as its base type: the
                                               ;; prover knows no refinement by name
                                               :tenv (merge (:tenv imports) (tenv-of (mapv (fn [d] (erase-data d refs)) data)))
                                               :anns anns :refs refs :ctx ctx}))]
    (assoc st :level level :results results :imports imports :proof-run proof-run)))

(defn- unqualify-detail
  "Each result's :detail with the target's and the spec's names written
  bare."
  [target spec-ns results]
  (let [unq (fn unq [f]
              (cond (and (symbol? f) (contains? #{(name target) (name spec-ns)} (namespace f)))
                    (symbol (name f))
                    (seq? f) (apply list (map unq f))
                    (vector? f) (mapv unq f)
                    :else f))]
    (mapv (fn [r] (if (:detail r)
                    (update r :detail (fn [d] (mapv (fn [[t v]] [(unq t) v]) d)))
                    r))
          results)))

(defn- with-more-trials
  "State st with the prover's results, a law it could not prove given
  more trials, each held to the evidence its level asks."
  [{:keys [proof-run timed e ctx opts spec-ns target proof-e anns seed laws level] :as st}]
  (let [results (-> (:results proof-run)
                    ;; a law the prover could not prove rests on its
                    ;; tests alone, so it gets more of them
                    ((fn [rs] (timed :more-trials
                                     #(let [wrapped (wrap! e)]
                                        (try (cond-> (more-trials ctx rs opts spec-ns target (:ns proof-e) @writ-version)
                                               ;; and where the order of tied items decides
                                               (seq (::tie-sorts opts))
                                               (tie-trials ctx anns target (::tie-sorts opts) (or seed 42)))
                                             (finally (unwrap! wrapped)))))))
                    (require-evidence
                      ;; a lemma is there to be cited, so it must be proved
                      (mapv #(if (:lemma %) (assoc-in % [:opts :require] :proved) %) laws)
                      level))]
    (assoc st :results (unqualify-detail target spec-ns results))))

(defn- adequacy-props
  "The props of the results and the spec's machines a stand-in must
  pass, each with the law it is credited to."
  [{:keys [results e publics interns target spec-ns]}]
  (concat (keep #(when-let [p (:prop %)]
                   (cond-> (vary-meta p assoc ::law
                                      ;; an exists never rejects a stand-in
                                      (when-not (or (:graph %) (:guard-law %)
                                                    (quant? (second (leading-foralls p)))
                                                    (head? p "exists"))
                                        (:law %))
                                      ::example (some-> (:example %) (assoc :spec-ns spec-ns)))
                     (:hypothesis-witness %)
                     (vary-meta assoc ::witness (:hypothesis-witness %))))
                (remove #(or (:lemma %) (:step-of %) (:termination %)) results))
          (for [m (:machines e)]
            (qualify (machine-prop m e) #{} publics interns
                     target spec-ns))))

(defn- stand-in-maker
  "The fn giving the extra stand-ins of signed fn nm, or nil: mutants of
  its source, on request, as they cost a static check each, and a sort's
  ties the other way round, where the laws saw ties: a tie-break they may
  not pin."
  [{:keys [opts e target ctx seed]}]
  (let [mut? (= :mutants (:adequacy opts))
        sorts (::tie-sorts opts)]
    (when (or mut? (seq sorts))
      (fn [nm sig]
        (concat (when mut? (mutants e target nm sig ctx (or seed 42) 12))
                (when (seq sorts) (tie-flips target nm sig ctx (or seed 42) sorts)))))))

(defn- with-adequacy
  "State st with whether its laws are sound and, when they are, what
  the stand-ins of each signed fn came to."
  [{:keys [results opts timed ctx target publics anns trials seed] :as st}]
  (let [sound? (not-any? #(contains? #{:failed :vacuous} (:status %)) results)
        per-fn (if (and sound? (not= false (:adequacy opts)))
                 (timed :adequacy #(adequacy ctx target
                                             (sort (filter (fn [f] (contains? publics f)) (keys anns)))
                                             ;; a step's witness is found by search, so a stand-in
                                             ;; that misses it may only be unlucky: it pins nothing
                                             anns (adequacy-props st)
                                             {:trials trials :seed (or seed 42)}
                                             (stand-in-maker st)))
                 [])]
    (assoc st :sound? sound? :per-fn per-fn)))

(defn- law-contradictions
  "The laws that contradict one another, when any failed."
  [{:keys [results target anns spec-ns ctx seed]}]
  (when (some #(= :failed (:status %)) results)
    (let [signed (set (map #(symbol (name target) (name %)) (keys anns)))]
      (contradictions
        (for [r results :when (and (:prop r) (not (:lemma r)))]
          {:name (:law r) :prop (:prop r)})
        results signed
        #(binding [*ns* (the-ns spec-ns)] (eval %))
        #(type->gen % (:tenv ctx))
        (into {} (for [[f sig] anns]
                   [(symbol (name target) (name f)) (plain (:ret sig))]))
        (or seed 0)))))

(defn- with-law-summary
  "State st with its gaps, lemmas, proved laws and contradictions, and
  its results as the report gives them: lemmas out, :prop read."
  [{:keys [per-fn results spec-ns refs] :as st}]
  (let [gaps (vec (for [{f :fn s :survivors} per-fn :when (seq s)]
                    {:fn f :survivors s}))
        lemma-results (mapv #(-> % (dissoc :prop :lemma) (set/rename-keys {:law :lemma}))
                            (filter :lemma results))
        proved-props (vec (for [r results
                                :when (and (:prop r) (= :proved (:status r)) (not (:lemma r)))]
                            {:name (symbol (str spec-ns) (str (:law r)))
                             :prop (erase-law (:prop r) refs spec-ns)
                             :assumptions-used (vec (:assumptions-used r))}))
        contras (law-contradictions st)]
    (assoc st :gaps gaps :lemma-results lemma-results :proved-props proved-props :contras contras
           ;; whether each law is about every input, read before :prop goes
           :results (mapv #(cond-> (dissoc % :prop) (head? (:prop %) "forall") (assoc ::general true))
                          (remove :lemma results)))))

(defn- shut-guards
  "The guards a graph's runs walked never let pass, as text."
  [walked]
  (sort (for [[[st fe] {:keys [refused passed]}] (:refusals walked)
              :when (and (pos? refused) (zero? passed))]
          (str "the guard of " fe " from " (pr-str st)
               " refused all " refused " of its steps, half of them"
               " searching " (* 3 guard-draws) " draws for arguments it takes"))))

(defn- unreached-final-error
  "The failure of graph g's runs walked, seeded run-seed, to reach final
  state f."
  [g walked run-seed f]
  {:seed run-seed
   :reason (let [shut (shut-guards walked)]
             (str "no run of " (:runs (second g)) " reached "
                  (pr-str f) " in " (or (:depth (second g)) default-depth)
                  " steps; a run from the start should reach every final state"
                  (if (seq shut)
                    (str ": " (str/join "; " shut)
                         ". Check that the guard can hold from the states a run reaches")
                    ", so walk more runs, or longer ones (:depth)")))})

(defn- graph-reached
  "The states of graph g its edges reach from its start, or nil."
  [g]
  (let [[_ gm] g
        st (:start gm)
        start (if (vector? st) (first st) st)
        es (for [{:keys [from key tos]} (graph-edges g), t tos]
             [from key t])]
    (when start (reachable es start))))

(defn- graph-run-errors
  "What graph g's runs walked found wrong: the runs that failed, and each
  final state reached that no run visited."
  [g walked reached run-seed]
  (vec (concat
         (map #(assoc % :seed run-seed) (:failures walked))
         (when (and walked (empty? (:failures walked))
                    (seq (:visited walked)))
           (for [f (:final (second g))
                 :when (and (contains? reached f)
                            (not (contains? (:visited walked) f)))]
             (unreached-final-error g walked run-seed f))))))

(defn- graph-summary
  "Graph g's result, from its errors, rule errors and run errors."
  [{:keys [results e]} g errs rules run-errs]
  (let [obls (filter #(= (first g) (:graph %)) results)
        ok? (and (empty? errs) (empty? rules) (empty? run-errs))]
    (cond-> {:graph (first g) :states (count (:states (second g)))
             :edges (count (graph-edges g))
             :status (if ok? :ok :failed)
             ::obligations (count obls)
             ::steps (count (filter #(and (= (first g) (:step-of %)) (not (:guard-law %))
                                          (= :witnessed (:status %)))
                                    results))
             ::unproved (count (remove #(= :proof (:evidence %)) obls))}
      (and ok? (:runs (second g))) (assoc :runs (:runs (second g)))
      (and ok? (some #(= (first g) (first %)) (:invariants e)))
      (assoc ::held (vec (distinct (for [[g' st] (:invariants e)
                                         :when (= g' (first g))] st))))
      (seq errs) (assoc :errors errs)
      (seq rules) (assoc :rules rules)
      (seq run-errs) (assoc :runs-failed run-errs))))

(defn- graph-result
  "What graph g came to: its wiring, start, invariants and rules, and
  runs walked from its start."
  [{:keys [publics interns target spec-ns anns refs tenv e data-tenv seed] :as st} g]
  (let [q #(qualify % #{} publics interns target spec-ns)
        errs (vec (concat (graph-flow-errors g anns refs)
                          (graph-start-errors g spec-ns tenv q (:invariants e))
                          (invariant-errors g (:invariants e))
                          (vacuous-invariants g (:invariants e) refs data-tenv)))
        rules (graph-rule-errors g)
        run-seed (or seed (rand-int 1000000))
        walked (graph-runs g spec-ns tenv (:invariants e) q run-seed)
        reached (graph-reached g)
        run-errs (graph-run-errors g walked reached run-seed)]
    (graph-summary st g errs rules run-errs)))

(defn- with-code-results
  "State st with what the target's calls, flows, machines and graphs
  came to."
  [{:keys [e target timed] :as st}]
  (let [target-forms (book/read-forms (source-url target))
        forms-of (memoize #(book/read-forms (source-url %)))
        call-results (check-calls e target-forms forms-of)
        flow-results (check-flows e target-forms forms-of)
        machine-results (mapv #(check-machine % e target) (:machines e))
        graph-results (timed :graphs #(mapv (fn [g] (graph-result st g)) (:graphs e)))]
    (assoc st :call-results call-results :flow-results flow-results
           :machine-results machine-results :graph-results graph-results)))

(defn- silent-laws
  "A law of the spec's own that, on its own, tells no stand-in of any fn
  it calls from the real one."
  [per-fn]
  (let [with (filter #(pos? (or (:impostors %) 0)) per-fn)
        credited (set (mapcat :credited with))]
    (vec (for [l (sort-by str (distinct (mapcat :about with)))
               :when (not (contains? credited l))]
           {:law l :fns (vec (sort-by str (keep #(when (contains? (:about %) l) (:fn %))
                                                with)))}))))

(defn- check-ok?
  "Did everything in state st hold, problems and graphless aside?"
  [{:keys [sound? gaps base results lemma-results call-results flow-results
           machine-results graph-results e assumed]} problems graphless]
  (and sound? (empty? gaps) (empty? (:unspecified base))
       (not-any? #(= :unproved (:status %)) results)
       (every? #(= :proved (:status %)) lemma-results)
       (every? #(= :ok (:status %)) call-results)
       (every? #(= :ok (:status %)) flow-results)
       (every? #(= :ok (:status %)) machine-results)
       (every? #(= :ok (:status %)) graph-results)
       (empty? problems)
       (not-any? :blocking (:questions e))
       (every? #(= :held (:status %)) assumed)
       (not graphless)))

(defn- check-report
  "The report of state st, before its record."
  [{:keys [base results gaps call-results flow-results imports proved-props lemma-results
           contras e assumed graph-results level machine-results per-fn publics anns] :as state}]
  (let [graphless (and (empty? (:graphs e)) (empty? (:machines e)))
        problems (into (vec (for [[g st] (:invariants e)
                                  :when (not-any? #(= g (first %)) (:graphs e))]
                              (str "invariant `" g " " st "` names a graph the spec does not have")))
                       (:failed imports))]
    (assoc base :laws results :gaps gaps :calls call-results :flows flow-results
           :uses (:report imports)
           ;; the proved laws, erased and qualified, for a spec that uses this one
           ::proved-props proved-props
           :lemmas lemma-results
           :graph-missing graphless
           :problems problems
           :contradictions (mapv #(dissoc % :call) contras)
           ::contradictions contras
           :questions (vec (:questions e))
           :assumptions (mapv #(dissoc % :prop :counterexample :detail :original :trial :law) assumed)
           ::assumed assumed
           :graphs (mapv #(dissoc % ::unproved ::obligations ::steps ::held :runs-failed) graph-results)
           :proof (proof-coverage results level)
           :machines (mapv #(dissoc % :shown :step) machine-results)
           :rejected (mapv #(select-keys % [:fn :laws :rejected]) per-fn)
           :silent (silent-laws per-fn)
           :off-graph (vec (sort-by str (remove (step-fns e)
                                                (filter #(contains? publics %) (keys anns)))))
           :ok (check-ok? state problems graphless))))

(defn- with-record
  "Report r with the prover's reuse, the obligations, the record of the
  check and its proof evidence."
  [r {:keys [proof-run e spec-ns laws level target]}]
  (let [r (cond-> r (:reuse proof-run) (assoc :reuse (:reuse proof-run)))
        r (assoc r :obligations (obligation-status (obligations* e) r))
        r (assoc r ::record (record-of e spec-ns laws r level))]
    (assoc r ::proof-evidence
           (some-> (:evidence proof-run)
                   (assoc :spec spec-ns :target target
                          :sources (:hashes (::record r)))
                   bundle/artifact))))

(defn- held-to-baseline
  "Report r, failing when the spec is held to a baseline, other than the
  record this check writes, that is missing or that it is weaker than."
  [r {:keys [e opts spec-ns]}]
  (let [baseline (:baseline e)]
    (if (and baseline (not= baseline (:record opts)))
      (let [f (io/file baseline)]
        (if-not (.exists f)
          (assoc r :ok false
                 :baseline-problems [(str "the spec is held to the baseline " baseline
                                          ", which does not exist; write it from a check its owner"
                                          " agrees with: (writ.spec/check '" spec-ns " {:record \""
                                          baseline "\"})")])
          (let [weak (remove #(= :claimed-pass (:what %))
                             (:weakened (attest (edn/read-string (slurp f)) (::record r))))]
            (if (seq weak)
              (assoc r :ok false
                     :baseline-problems (into [(str "the spec is weaker than its baseline " baseline
                                                    "; its owner takes a new record to accept a change:")]
                                              (map #(str "  " (weakening-text %)) weak)))
              r))))
      r)))

(defn- finish-check!
  "Report r written where opts ask, with its message and timings."
  [r {:keys [opts machine-results graph-results timings]}]
  (when-let [path (:record opts)]
    (spit path (pr-str (::record r))))
  (when-let [path (:bundle opts)]
    (spit-whole! (io/file path) (pr-str (::proof-evidence r))))
  (assoc r :message (format-report (assoc r :machines machine-results
                                          :graphs graph-results
                                          ::explain (:explain opts)))
         :timings (timings)))

(defn- check*
  [spec-ns opts]
  (check-opts! opts)
  (let [st (check-start spec-ns opts)]
    (if (or (not (:ok (:static st))) (seq (:ambiguous st)))
      (static-failure-report st)
      (let [st (-> st
                   with-check-env
                   with-law-results
                   with-proof-run
                   with-more-trials
                   with-adequacy
                   with-law-summary
                   with-code-results)]
        (-> (check-report st)
            (with-record st)
            (held-to-baseline st)
            (finish-check! st))))))

(defn check!
  "`check`, throwing with the report's message when anything fails."
  ([spec-ns] (check! spec-ns {}))
  ([spec-ns opts]
   (let [r (check spec-ns opts)]
     (if (:ok r)
       r
       (throw (ex-info (:message r) {:writ/error true :report r}))))))
