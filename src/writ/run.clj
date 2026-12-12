(ns writ.run
  "An executor for behaviour specs, for code that would rather not route
  at all.  `(run 'app.shop resources input)` follows app.shop's graph
  from its first step: it calls each step on what the edge before it
  passes on, reads the step's outcome as the check does (a tagged
  result, `outcomes` predicates, a state), and takes that outcome's
  edge, until the run ends in an outcome of the spec.  A nested spec is
  run as a step, `all` starts its branches in futures and the join
  combines their outcomes, and `any` goes on from the first to finish.

  Steps are the target's ordinary one-argument fns.  resources is bound
  to *resources* while the run is, branches included, for the steps
  that need a connection, a clock or a config.

  Every run makes a trace, the run as the graph reads it in writ's one
  trace format (writ.trace), which rides on the result (trace-of) and
  goes to the :record fn, else *record*.  A
  spec's `recorded` holds such traces to the graph and its temporal
  patterns.  Nothing in writ needs this namespace: a program that routes
  its own graph is checked as it is."
  (:require [clojure.edn :as edn]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.env-run :as env-run]
            [writ.spec.nondet :as nd]
            [writ.spec.vars :as vars]
            [writ.trace :as trace]))

(def ^:dynamic *resources*
  "The resources of the run under way: what `run` was given."
  nil)

(def ^:dynamic *record*
  "A fn each finished or failed run's trace is given to, when `run` is
  given no :record."
  nil)

(defn trace-of
  "The trace of the run whose result is r, a writ.trace: meta {:source
  :writ.run :kind :run :target target :in input :end [outcome value]},
  :digested true when its values went through a :digest fn, :error
  when it stopped short; states each step entered with the value it
  was given, the outcome it gave with the value passed on, the outcome
  the run ended in, and {:kind :par :branches [...]} for the branches
  `all` ran at once or the steps `any` raced.  Where `passes` makes
  what an edge hands on, an outcome state's :own is the step's own
  value.  A nested spec's outcome state carries its own run's trace as
  :nested.  Where the spec declares `vars`, the trace's :vars names
  them and each step's states carry their values, each under its name,
  as the step was entered and as it gave its outcome."
  [r]
  (:writ.run/trace (meta r)))

(defn- fail!
  "Stop the run with message msg; w is the run so far."
  ([msg w] (fail! msg w nil))
  ([msg w cause] (throw (ex-info msg {:writ.run/run w :writ.run/of (:run w)} cause))))

(defn- shown [target step] (str "step `" step "` of " target))

(declare execute)

(defn- step-result
  "[outcome value] of step s of machine m run on x, the step's own value
  (before any `passes`), and the nested run for a nested spec; a result
  in none of its outcomes stops the run."
  [{:keys [target steps opts]} s x w]
  (let [{:keys [run edges preds]} (get steps s)]
    (cond
      (map? run)
      (let [nw (execute (assoc run :target s :opts opts) x)]
        [(first (:end nw)) (second (:end nw)) nw])
      (nil? run) (fail! (str (shown target s) " has no fn to run") w)
      preds
      (let [r (run x)
            os (for [[o p] preds :when (try (p r) (catch Throwable _ false))] o)]
        (case (count os)
          1 [(first os) r]
          0 (fail! (str (shown target s) " returned " (pr-str r) ", which meets none of its outcomes' predicates") w)
          (fail! (str (shown target s) " returned " (pr-str r) ", which meets the predicates of " (vec os)) w)))
      :else
      (let [r (run x)]
        (if-let [o (brun/outcome-of (keys edges) r)]
          [o (brun/value-of r)]
          (if (and (vector? r) (keyword? (first r)))
            (fail! (str (shown target s) " returned " (pr-str r) ": outcome " (first r)
                        " has no edge in the graph, whose edges from it are " (vec (keys edges))) w)
            (fail! (str (shown target s) " returned " (pr-str r) ", tagged with none of its outcomes "
                        (vec (keys edges))) w)))))))

(defn- digest
  "Value v as the trace keeps it."
  [{:keys [opts]} v]
  ((or (:digest opts) identity) v))

(defn- pos
  "Position p of a run, its value v kept unless the digest is :none, and,
  for a step's, the values of the spec's vars now, each under its name,
  when it declares any."
  [m p v]
  (if (= :none (get-in m [:opts :digest]))
    p
    (cond-> (assoc p :v (digest m v))
      (and (:step p) (seq (:vars m)))
      (into (for [[k x] (vars/values-of (:vars m))] [(symbol (name k)) (digest m x)])))))

(defn- count-up
  "Run w with one more step taken; stops it past the depth limit."
  [{:keys [opts target]} w s]
  (let [w (update w :n (fnil inc 0))]
    (if (and (:depth opts) (> (:n w) (:depth opts)))
      (fail! (str "the run of " target " took " (:depth opts) " steps without reaching an outcome in :out, at "
                  "step `" s "`")
             w)
      w)))

(defn- take-step
  "Run w after step s of m runs on x, entered unless entered?: [w o v]."
  [m w s x entered?]
  (let [w (count-up m w s)
        w (cond-> w (not entered?) (update :trace conj (pos m {:step s} x)))
        [o v nw] (try (step-result m s x w)
                      (catch Throwable e
                        (if (= (:target m) (:writ.run/of (ex-data e)))
                          (throw e)
                          (fail! (or (ex-message e) (str e)) w e))))]
    [(update w :trace conj (cond-> (pos m {:step s :outcome o} (brun/passed (get-in m [:steps s]) o v))
                             nw (assoc :nested (dissoc nw :n))
                             ;; the step's own value, where `passes` hands on another
                             (and (get-in m [:steps s :passes o]) (not= :none (get-in m [:opts :digest])))
                             (assoc :own (digest m v))))
     o (brun/passed (get-in m [:steps s]) o v)]))

(defn- member?
  "Is v a value of set s (writ.spec.nondet), at value x with parameters p
  drawn before it?"
  [s v x p]
  (let [s (if (fn? s) (s x p) s)]
    (case s
      Int (integer? v)
      Nat (and (integer? v) (not (neg? v)))
      (boolean (some #(= v %) (nd/items s))))))

(defn- event-of
  "What the :env of m brings at step s on x: nil, else [event params],
  checked against the spec's `on`: an event of s, its parameters drawn
  from their sets, its guard holding.  :simulate chooses one as quint's
  simulator does, from the run's generator."
  [{:keys [target opts env waits] :as m} w s x]
  (let [gs (get env s)
        how (:env opts)]
    (cond
      (= :simulate how)
      (let [c (env-run/choose (:rng m) gs x (not (contains? waits s)))]
        (cond (:step c) nil
              (:none c) (fail! (str (shown target s) " is deadlocked: no event is enabled there on "
                                    (pr-str x)) w)
              :else [(:event c) (or (:with c) {})]))
      (fn? how)
      (when-let [r (how {:step s :value x :events (mapv :event (mapcat :events gs))})]
        (let [[ev p] (if (keyword? r) [r {}] r)
              {:keys [with events]} (first (filter #(some (fn [e] (= ev (:event e))) (:events %)) gs))
              spec (first (filter #(= ev (:event %)) events))]
          (when-not spec
            (fail! (str "the environment brought " ev " at " (shown target s) ", which has no such event; its events are "
                        (mapv :event (mapcat :events gs))) w))
          (doseq [[k st] (concat with (:with spec))]
            (when-not (and (contains? p k) (member? st (get p k) x p))
              (fail! (str "the environment brought " ev " at " (shown target s) " with " k " "
                          (pr-str (get p k)) ", which is not drawn from its set") w)))
          (when-not (or (nil? (:when spec)) ((:when spec) x p))
            (fail! (str "the environment brought " ev " at " (shown target s) " on " (pr-str x)
                        ", where its guard does not hold") w))
          [ev p]))
      :else nil)))

(defn- act
  "Run w after the action at step s of m on x: an event from outside, when
  the :env brings one, else the step's code.  [w o v next-target]."
  [{:keys [steps target env waits] :as m} w s x]
  (if-let [gs (get env s)]
    (let [w (count-up m w s)
          w (update w :trace conj (pos m {:step s} x))
          [ev p] (event-of m w s x)]
      (if ev
        (let [spec (first (filter #(= ev (:event %)) (mapcat :events gs)))
              v (if (:by spec) ((:by spec) x p) x)]
          [(update w :trace conj (cond-> (pos m {:step s :outcome ev :env true} v) (seq p) (assoc :with p)))
           ev v (or (:to spec) (get-in steps [s :edges ev]))])
        (if (contains? waits s)
          (fail! (str (shown target s) " waits for an event from outside, and none came"
                      (when-not (get-in m [:opts :env]) " (give writ.run an :env)"))
                 w)
          (let [[w o v] (take-step m (update w :n dec) s x true)]
            [w o v (get-in steps [s :edges o])]))))
    (let [[w o v] (take-step m w s x false)]
      [w o v (get-in steps [s :edges o])])))

(defn- in-future
  "f run in a future with this run's resources, its throw kept to rethrow."
  [f]
  (let [r *resources*]
    (future (binding [*resources* r]
              (try {:ok (f)} (catch Throwable e {:thrown e}))))))

(defn- got
  "The value of future-result r, rethrowing what it threw."
  [r]
  (if (contains? r :thrown) (throw (:thrown r)) (:ok r)))

(defn- branch
  "The branch from step b on x, to the join it reaches: {:w :member :o
  :v :join}."
  [{:keys [steps] :as m} b x]
  (loop [s b, x x, w {:run (:target m) :trace [] :n 0}]
    (let [[w o v] (take-step m w s x false)
          nxt (get-in steps [s :edges o])]
      (cond (bgraph/join-step? nxt) {:w w :member s :o o :v v :join nxt}
            (symbol? nxt) (recur nxt v w)
            :else (fail! (str "a branch of an `all` left step `" s "` by " o " for " (pr-str nxt)
                              ", not for the join") w)))))

(defn- all-of
  "Run w after the branches of fork, run at once on x: [w join o v]."
  [{:keys [steps combine] :as m} w fork x]
  (let [bs (try (mapv got (mapv deref (mapv (fn [b] (in-future #(branch m b x))) (rest fork))))
                (catch Throwable e (fail! (or (ex-message e) (str e)) w e)))
        w (-> w (update :trace conj {:par (mapv (comp :trace :w) bs)})
              (update :n + (reduce + (map (comp :n :w) bs))))
        j (:join (first bs))
        {:keys [members]} (get steps j)
        by (into {} (map (juxt :member identity) bs))
        os (mapv #(:o (get by %)) members)
        vs (mapv #(:v (get by %)) members)
        o (combine j os)
        _ (when (nil? o) (fail! (str "join " j " gives no outcome for its steps' " os) w))
        v (if (or (= :ok o) (:combine (get steps j)))
            vs
            (:v (get by (nth members (first (keep-indexed (fn [i x] (when (not= :ok x) i)) os))))))]
    [(update w :trace conj (pos m {:step j :outcome o} v)) j o v]))

(defn- any-of
  "Run w after the steps of race, started at once on x, the first to
  finish going on: [w s o v]."
  [m w race x]
  (let [p (promise)
        ss (rest race)
        w (update w :trace conj {:par (mapv (fn [s] [(pos m {:step s} x)]) ss)})]
    (doseq [s ss]
      (in-future #(deliver p (try [s (take-step m {:run (:target m) :trace [] :n 0} s x true)]
                                  (catch Throwable e [s e])))))
    (let [[s r] @p]
      (when (instance? Throwable r) (fail! (or (ex-message r) (str r)) w r))
      (let [[w' o v] r]
        [(-> w (update :trace into (:trace w')) (update :n + (:n w'))) s o v]))))

(defn- execute
  "The run of machine m (writ.spec.behaviour-run/machine-of, with
  :target and :opts) from x: {:run :in :trace :end}."
  [{:keys [entry steps target] :as m} x]
  (let [d (get-in m [:opts :digest])
        w (cond-> {:run target :trace [] :n 0}
            ;; the names of the vars each step's positions carry
            (seq (:vars m)) (assoc :vars (mapv #(symbol (name (symbol %))) (:vars m)))
            (not= :none d) (assoc :in (digest m x))
            (and d (not= :none d)) (assoc :digested true))
        [w o v nxt] (act m w entry x)]
    (loop [s entry, o o, v v, w w, nxt nxt]
      (let [nxt (if (= ::edge nxt) (get-in steps [s :edges o]) nxt)]
        (cond
          (keyword? nxt) (-> w (update :trace conj (pos m {:out nxt} v)) (assoc :end [nxt v]))
          (and (seq? nxt) (= 'all (first nxt))) (let [[w j o' v'] (all-of m w nxt v)] (recur j o' v' w ::edge))
          (and (seq? nxt) (= 'any (first nxt))) (let [[w s' o' v'] (any-of m w nxt v)] (recur s' o' v' w ::edge))
          :else (let [[w o' v' nxt'] (act m w nxt v)] (recur nxt o' v' w nxt')))))))

(defn run
  "Run behaviour spec target's graph on input, with resources bound to
  *resources*: [outcome value], the outcome of :out the run ends in and
  the value it passes on, its trace on its metadata (trace-of).  A step
  whose result is in none of its outcomes, or whose outcome has no edge,
  stops the run with an error naming the step and the result.  opts:
  :depth, the most steps a run may take (no limit by default); :record,
  a fn given the trace of every run, finished or not (default
  *record*); :digest, a fn of each value the trace keeps, or :none to
  keep none; :env, what the environment brings at a step some `on` of
  the spec names: a fn of {:step :value :events} giving nil (no event:
  the step's code runs) or [event params] (or the event alone), checked
  against the spec, or :simulate, an event or the code chosen as quint's
  simulator does, from :seed.  A wait step needs an event.  A trace is a
  writ.trace (trace-of)."
  ([target resources input] (run target resources input {}))
  ([target resources input opts]
   (let [[spec-ns e] (or (bgraph/spec-of target)
                         (throw (ex-info (str "writ.run: " (bgraph/spec-problem target)) {:writ.run/of target})))
         m (assoc (brun/machine-of spec-ns e #{}) :target target :opts opts
                  :rng (nd/rng (or (:seed opts) (rand-int 2147483647))))
         record (or (:record opts) *record*)
         done #(when record (record (trace/from-run %)))]
     (binding [*resources* resources]
       (let [w (try (execute m input)
                    (catch Throwable ex
                      (let [w (:writ.run/run (ex-data ex))]
                        (done (assoc (or w {:run target :trace []}) :run target :error (or (ex-message ex) (str ex))))
                        (throw ex))))]
         (done w)
         (with-meta (:end w) {:writ.run/trace (trace/from-run w)}))))))

(defn record-runs
  "Call thunk with every run it makes appended, as a writ.trace, to the
  EDN vector at path, for a spec's `recorded` to check; returns what
  thunk returns."
  [path thunk]
  (let [log (atom [])]
    (try
      (binding [*record* #(swap! log conj %)] (thunk))
      (finally
        (let [old (try (edn/read-string (slurp path)) (catch Throwable _ []))]
          (spit path (pr-str (into (vec old) @log))))))))
