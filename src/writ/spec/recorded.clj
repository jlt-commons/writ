(ns writ.spec.recorded
  "Calls recorded from real use, checked against the spec.  `record` logs
  the target's outermost calls of its signed fns to an EDN file; a spec's
  `recorded` form names such a file, and the check holds each call to the
  spec: its fn is signed, its arguments and result fit the ann and its
  contracts, its result agrees with the fn's fails forms, and the code
  still gives that result.

  A recording may also hold whole runs of a behaviour spec's graph, as
  writ.run makes them or the user writes them, each a writ.trace
  (writ.run/trace-of; the map {:run target :trace [...]} writ.run made
  before is read too): each run is held to the graph, every
  transition an edge, and to the spec's temporal patterns, a run cut
  short decided only where every continuation agrees."
  (:require [clojure.edn :as edn]
            [clojure.string :as str]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.effects :as effects]
            [writ.spec.env-graph :as env]
            [writ.spec.env-run :as env-run]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.recorded-vars :as rvars]
            [writ.spec.laws :refer [eval-in qualify]]
            [writ.spec.instrument :refer [unwrap! wrap!]]
            [writ.spec.surface :refer [source-url]]
            [writ.spec.temporal :as temporal]
            [writ.trace :as trace]))

(def ^:dynamic ^:private *depth* 0)

(defn- logged
  "f, appending each outermost call of it to log."
  [nm f log]
  (fn [& args]
    (if (pos? *depth*)
      (apply f args)
      (let [r (binding [*depth* 1]
                (try {:result (apply f args)}
                     (catch Throwable e {:error (or (ex-message e) (str e)) :thrown e})))]
        (swap! log conj (cond-> {:fn nm :args (vec args)}
                          (contains? r :result) (assoc :result (:result r))
                          (:error r) (assoc :error (:error r))))
        (if (:thrown r) (throw (:thrown r)) (:result r))))))

(defn record-calls
  "Call thunk with the target's signed fns logging their outermost calls,
  appended to the EDN vector at path; returns what thunk returns."
  [{:keys [target anns]} path thunk]
  (let [log (atom [])
        vars (into {} (for [nm (keys anns)
                            :let [v (ns-resolve (the-ns target) nm)]
                            :when v]
                        [v nm]))
        orig (into {} (for [v (keys vars)] [v @v]))]
    (try
      (doseq [[v nm] vars] (alter-var-root v (fn [f] (logged nm f log))))
      (thunk)
      (finally
        (doseq [[v f] orig] (alter-var-root v (constantly f)))
        (let [old (try (edn/read-string (slurp path)) (catch Throwable _ []))]
          (spit path (pr-str (into (vec old) @log))))))))

(defn- tag-of
  "The failure tag of value v: a keyword, a vector's keyword head, or a
  map's :error."
  [v]
  (cond (keyword? v) v
        (and (vector? v) (keyword? (first v))) (first v)
        (map? v) (:error v)))

(defn- fails-of
  "f's fails forms, in order, as [tag pred-fn]."
  [e f]
  (let [sns (:writ.spec/ns e), target (:target e)]
    (distinct
      (for [{fl :fails} (:laws e)
            :when (= f (:fn fl))
            :let [pred (:pred fl)
                  q (qualify pred (set (second pred)) (set (keys (ns-publics (the-ns target))))
                             (set (keys (ns-interns (the-ns sns)))) target sns)]]
        [(:tag fl) (eval-in sns q)]))))

(defn- fails-error
  "How recorded result r of (f args) disagrees with f's fails forms."
  [e f args r shown]
  (let [fs (fails-of e f)
        due (first (keep (fn [[tag p]] (when (try (apply p args) (catch Throwable _ false)) tag)) fs))
        got (tag-of r)]
    (cond
      (and due (not= due got))
      (str shown " returned " (pr-str r) ", but (fails " f " " due " ...) holds of its arguments")
      (and (not due) (some #{got} (map first fs)))
      (str shown " returned " (pr-str r) ", but the condition of (fails " f " " got " ...) does not hold of its arguments"))))

(defn- call-errors
  "What is wrong with recorded call c, the spec's signed fns wrapped."
  [{:keys [target anns] :as e} {f :fn args :args :as c}]
  (let [shown (str "recorded " (pr-str (apply list f args)))]
    (if-not (contains? anns f)
      [(str shown " is of `" f "`, which the spec does not sign")]
      (let [now (try {:result (apply @(ns-resolve (the-ns target) f) args)}
                     (catch Throwable ex {:error (or (ex-message ex) (str ex))}))]
        (if (:error now)
          [(str shown ": " (:error now))]
          (keep identity
                [(when (contains? c :result) (fails-error e f args (:result c) shown))
                 (cond
                   (:error c)
                   (str shown " threw " (pr-str (:error c)) ", but `" f "` now returns "
                        (pr-str (:result now)))
                   (and (contains? c :result) (not= (:result c) (:result now)))
                   (str shown " returned " (pr-str (:result c)) ", but `" f "` now returns "
                        (pr-str (:result now))))]))))))

(defn- check-calls
  "Each recorded call cs: [{:call c :status :errors}]."
  [e calls]
  (when (seq calls)
    (let [wrapped (wrap! e)]
      (try
        (mapv (fn [c]
                (let [errs (vec (call-errors e c))]
                  (cond-> {:call (select-keys c [:fn :args]) :status (if (seq errs) :failed :ok)}
                    (seq errs) (assoc :errors errs))))
              calls)
        (finally (unwrap! wrapped))))))

;; --- whole runs of a behaviour graph -------------------------------------------------------

(defn- normal
  "Trace positions as writ.spec.behaviour-run's walks keep them, each
  with its :kind: {:step s} entered, {:step s :outcome o}, {:out o} the
  end, {:par [trace ...]}."
  [trace]
  (mapv (fn [p]
          (cond (:par p) {:par (mapv normal (:par p))}
                (:kind p) p
                (contains? p :outcome) (assoc p :kind :outcome)
                (contains? p :out) (assoc p :kind :end)
                (contains? p :step) (assoc p :kind :step)
                :else p))
        trace))

(defn- show-pos [p]
  (case (:kind p)
    :step (str "goes to `" (:step p) "`")
    :outcome (str "has " (:step p) " give " (:outcome p))
    :end (str "ends in " (:out p))
    (if (:par p) "starts steps at once" (str "has " (pr-str p)))))

(defn- show-target [t] (if (symbol? t) (str "`" t "`") (pr-str t)))

(declare conform)

(defn- after-outcome
  "What a run expects after step s gives o, in graph."
  [graph s o branch?]
  (let [t (get-in graph [s o])]
    (cond
      (nil? t) {:error (str s " gave " o ", which has no edge")}
      (keyword? t) {:ex [:end t s o]}
      (bgraph/join-step? t) (if branch?
                              {:ex [:joined {:join t :member s :o o}]}
                              {:error (str s "'s " o " goes to join " t " outside the branches of an `all`")})
      (and (seq? t) (= 'all (first t))) {:ex [:fork t s o]}
      (and (seq? t) (= 'any (first t))) {:ex [:race t s o]}
      :else {:ex [:enter t s o]})))

(defn- nested-errors
  "What is wrong with the run of a nested spec recorded with position p."
  [p]
  (when-let [nw (:nested p)]
    (let [[_ ne] (bgraph/spec-of (:step p))
          {:keys [errors ex]} (if ne
                                (conform ne (normal (:trace nw)) false)
                                {:errors [(bgraph/spec-problem (:step p))]})]
      (cond (seq errors) (map #(str "in its run of " (:step p) ", " %) errors)
            (not= [:done (:outcome p)] [(first ex) (second ex)])
            [(str "its run of " (:step p) " ends " (if (= :done (first ex)) (str "in " (second ex)) "nowhere")
                  ", not in " (:outcome p))]))))

(defn- fork-errors
  "Branches bs of fork, read each to the join it reaches: {:errors
  :joined [{:join :member :o} ...] :cut? bool}."
  [e fork bs]
  (let [starts (set (rest fork))
        firsts (map (comp :step first) bs)]
    (if-not (and (= (count starts) (count bs)) (= starts (set firsts)))
      {:errors [(str "starts the branches " (vec firsts) ", but the graph starts " (vec (rest fork)))]}
      (let [rs (map (fn [b] (conform e b true (:step (first b)))) bs)]
        {:errors (vec (mapcat :errors rs))
         :joined (keep #(when (= :joined (first (:ex %))) (second (:ex %))) rs)
         :cut? (some #(not= :joined (first (:ex %))) rs)}))))

(defn- moved
  "What a run expects after step s gives o: {:ex ex'} or {:error msg}."
  [{:keys [graph branch?]} s o]
  (let [r (after-outcome graph s o branch?)]
    (if (:error r) r {:ex (:ex r)})))

(defn- read-enter [_ [_ a from o] p]
  (cond (and (= :step (:kind p)) (= a (:step p))) {:ex [:outcome #{a}]}
        (nil? from) {:error (str "the run starts at " (show-target (or (:step p) (:out p)))
                                 ", but the graph's first step is `" a "`")}
        :else {:error (str "the run " (show-pos p) ", but the graph sends " from "'s " o " to `" a "`")}))

(defn- event-error
  "What is wrong with outcome position p as an event from outside (:env)
  or the step's own outcome, by the spec e's `on` forms; nil when right."
  [e p]
  (let [evs (set (map :event (env/events-at e (:step p))))
        s (:step p), o (:outcome p)]
    (cond (and (:env p) (not (contains? evs o)))
          (str o " came from outside at " s ", where no `on` of the spec has it")
          (and (not (:env p)) (env/wait-step? e s))
          (str s " gave " o " of its own, but it is a wait step: only an event from outside moves it")
          (and (not (:env p)) (contains? evs o) (not (contains? (get (into {} (:behaviour-graph e)) s) o)))
          (str s " gave " o " of its own, but " o " is an event from outside there"))))

(defn- read-outcome [{:keys [e] :as ctx} [_ a] p]
  (if (and (= :outcome (:kind p)) (contains? a (:step p)))
    (if-let [err (event-error e p)]
      {:error err}
      (if-let [errs (seq (nested-errors p))]
        {:error (str (:step p) " gave " (:outcome p) ": " (first errs))}
        (moved ctx (:step p) (:outcome p))))
    {:error (str "after entering " (str/join " or " (map show-target (sort-by str a)))
                 " the run " (show-pos p) ", not an outcome of it")}))

(defn- read-end [_ [_ a from o] p]
  (if (and (= :end (:kind p)) (= a (:out p)))
    {:ex [:done a]}
    {:error (str "the run " (show-pos p) ", but the graph sends " from "'s " o " to " (show-target a))}))

(defn- read-fork [{:keys [e]} [_ a from o] p more?]
  (if-not (:par p)
    {:error (str "the run " (show-pos p) ", but the graph sends " from "'s " o " to " (pr-str a))}
    (let [{:keys [errors joined cut?]} (fork-errors e a (:par p))
          js (distinct (map :join joined))]
      (cond (seq errors) {:error (first errors)}
            (and cut? more?) {:error (str "a branch of " (pr-str a) " stops before its join, and the run goes on")}
            cut? {:cut true}
            (not= 1 (count js)) {:error (str "the branches of " (pr-str a) " reach " (vec js) ", not one join")}
            :else {:ex [:join-out (first js) joined]}))))

(defn- read-join-out [{:keys [e] :as ctx} [_ a joined] p]
  (let [by (into {} (map (juxt :member :o) joined))
        os (mapv by (get-in e [:behaviour-joins a :members]))
        c (bgraph/combined e a os)]
    (cond (not (and (= :outcome (:kind p)) (= a (:step p))))
          {:error (str "after its branches the run " (show-pos p) ", not an outcome of join " a)}
          (not= c (:outcome p))
          {:error (str a " gave " (:outcome p) ", but its steps' outcomes " os " combine to " c)}
          :else (moved ctx a (:outcome p)))))

(defn- read-race [_ [_ a from o] p]
  (let [ss (map (comp :step first) (:par p))]
    (if (and (:par p) (every? #(= 1 (count %)) (:par p)) (= (set (rest a)) (set ss)))
      {:ex [:outcome (set ss)]}
      {:error (str "the run " (show-pos p) ", but the graph sends " from "'s " o " to " (pr-str a))})))

(defn- read-after [_ [k a] p]
  {:error (str "the run " (show-pos p) " after it "
               (if (= :done k) (str "ended in " a) (str "reached join " (:join a))))})

(defn- read-pos
  "What position p of a run does where the run expects ex: {:ex ex'},
  {:error msg}, or {:cut true} when a branch stopped short and nothing
  follows.  more? when positions follow p."
  [ctx ex p more?]
  (case (first ex)
    :enter (read-enter ctx ex p)
    :outcome (read-outcome ctx ex p)
    :end (read-end ctx ex p)
    :fork (read-fork ctx ex p more?)
    :join-out (read-join-out ctx ex p)
    :race (read-race ctx ex p)
    (read-after ctx ex p)))

(defn- conform
  "{:errors [msg] :ex expect} of positions ps of a run of e, ex where
  the run stands at their end: [:done o] when it ended in o, [:joined
  ..] when a branch (branch?) reached its join, else what comes next.
  Reading stops at the first error."
  ([e ps branch?] (conform e ps branch? (ffirst (:behaviour-graph e))))
  ([e ps branch? start]
   (let [ctx {:e e :graph (env/full-graph e) :branch? branch?}]
     (loop [ps (seq ps), ex [:enter start nil nil]]
       (if-let [p (first ps)]
         (let [r (read-pos ctx ex p (some? (next ps)))]
           (cond (:error r) {:errors [(:error r)] :ex ex}
                 (:cut r) {:errors [] :ex ex}
                 :else (recur (next ps) (:ex r))))
         {:errors [] :ex ex})))))

(defn- without-values
  "Trace positions ps with no :v, branches and nested runs too."
  [ps]
  (mapv #(cond (:par %) {:par (mapv without-values (:par %))}
               (:nested %) (-> % (dissoc :v) (update-in [:nested :trace] without-values))
               :else (dissoc % :v))
        ps))

(defn- without-nested [trace]
  (mapv #(if (:par %) {:par (mapv without-nested (:par %))} (dissoc % :nested)) trace))

(defn- valuations
  "Every map of the predicate ids ids to true or false."
  [ids]
  (reduce (fn [acc id] (for [m acc, b [true false]] (assoc m id b))) [{}] ids))

(defn- order-verdict
  "The verdict of pattern p on positions ps, pred a fn of a predicate and
  a value, finished? when the run ended.  A position that keeps no value
  takes its predicates every way, so a verdict is given only when they
  all agree (as LTL3 does for a run cut short)."
  [p ps pred finished?]
  (let [sts (reduce (fn [sts pos]
                      (let [ids (temporal/pred-ids-at p pos)
                            vs (if (or (empty? ids) (contains? pos :v))
                                 [(into {} (for [id ids] [id (boolean (pred (nth (:preds p) id) (:v pos)))]))]
                                 (valuations ids))]
                        (set (for [st sts, v vs] (temporal/step p st (temporal/truths p pos v))))))
                    #{(temporal/init p)} ps)
        vs (set (for [st sts]
                  (if finished? (if (temporal/end-bad? p st) :violated :holds) (temporal/verdict p st))))]
    (cond (= #{:violated} vs) :violated
          (= #{:holds} vs) :holds
          :else :inconclusive)))

(defn- pattern-verdicts
  "[name form verdict why] of each temporal pattern of e on run trace ps,
  finished at end or cut short.  Where steps ran at once, each order
  they may have run in is read (writ.spec.temporal/interleavings): one
  that breaks the pattern breaks it."
  [e ps end]
  (let [spec-ns (:writ.spec/ns e)
        pred #(try ((brun/pred-fn spec-ns %1) %2) (catch Throwable _ false))
        orders (temporal/interleavings (without-nested ps))]
    (for [[nm p] (bgraph/pattern-names e)
          :let [vs (map (fn [o] [o (order-verdict p o pred (some? end))]) orders)
                bad (first (filter #(= :violated (second %)) vs))
                v (cond bad :violated
                        (some #(= :inconclusive (second %)) vs) :inconclusive
                        :else :holds)]]
      [nm (:form p) v
       (case v
         :violated (trace/show (trace/order (first bad) {}))
         :inconclusive (if end
                         "the run keeps no values for its predicates, and they decide it"
                         "the run is cut short, and how it would go on decides it")
         nil)])))

;; --- the values a run kept, held to the step laws ----------------------------------------

(defn- cached
  "The value under key k of the atom cache, made by (f) the first time."
  [cache k f]
  (if-let [[_ v] (find @cache k)] v (get (swap! cache assoc k (f)) k)))

(defn- law-ctx
  "The context behaviour spec e's laws are made in (writ.spec.behaviour/
  law-ctx, of spec-ns sns), as the check makes it; without the target's
  code when writ cannot read it, so only :out's own shapes count."
  [sns e]
  (assoc (try (bh/law-ctx e) (catch Throwable _ (bh/law-ctx e nil nil))) :spec-ns sns))

(defn- step-value-laws
  "The laws of step of e (of spec-ns sns) a recorded value is held to:
  its step laws and the :out laws of its edges to the spec's outcomes
  (writ.spec.behaviour/value-laws), each with :f its test as a fn, and,
  for a step read by `outcomes` predicates, `g:step`, that the outcome
  given is the one its predicates read of the value."
  [cache sns e step]
  (let [ctx (cached cache [:ctx sns] #(law-ctx sns e))]
    (concat
      (for [l (bh/value-laws e step ctx)]
        (assoc l :f (brun/pred-fn sns (:test l))))
      (when-let [ps (get (:preds ctx) step)]
        [{:name (str (bgraph/graph-name e) ":" step) :kind :outcomes :needs #{:out}
          :preds (for [[o p] (sort-by (comp str key) ps)] [o (brun/pred-fn sns p)])}]))))

(defn- value-verdict
  "nil when law l holds of input x and value v, which a step gave with
  outcome o, the spec's vars pre as it was entered and post after, else
  why it does not."
  [l o x v pre post]
  (if (= :outcomes (:kind l))
    (let [os (vec (for [[o' p] (:preds l) :when (try (p v) (catch Throwable _ false))] o'))]
      (when-not (= [o] os)
        (str "its outcomes' predicates read " (if (seq os) os "none of them") " of what it gave, not " o)))
    (let [r (try {:ok (if (:vars? l) ((:f l) x v pre post) ((:f l) x v))}
                 (catch Throwable ex {:threw (or (ex-message ex) (str ex))}))]
      (cond (:threw r) (str "the law threw " (pr-str (:threw r)) "; " (:explain l))
            (not (:ok r)) (:explain l)))))

(defn- value-shown
  "How a broken law l shows step position p and the entry [ep] it
  followed."
  [l p [ep :as entry]]
  (str (:step p)
       (if (= :at (:kind l))
         (str " was given " (pr-str (:v ep)))
         (str (when entry (str ", given " (pr-str (:v ep)) ",")) " gave " (:outcome p)
              (when (contains? p :v) (str " with " (pr-str (:v p))))))))

(defn- unkept
  "Why a run keeps no value that what at outcome position p, entered
  at entry, reads (needs, of :in and :out); nil when it keeps them."
  [e digested? needs p [ep :as entry]]
  (let [missing (remove {:in (and entry (contains? ep :v)) :out (contains? p :v)
                         :vars (and entry (rvars/vars-at e ep) (rvars/vars-at e p))}
                        needs)]
    (cond digested? "the run keeps its values digested (:digest)"
          (and (= [:out] missing) (::passes-only p))
          (str "the run keeps only what " (:step p) "'s " (:outcome p) " edge passes on (`passes`), not "
               (:step p) "'s own value")
          (some #{:vars} missing) (str "the run keeps no values of the spec's vars at " (:step p))
          (seq missing) (str "the run keeps no value "
                             (if (= [:out] missing)
                               (str (:step p) " gave with " (:outcome p))
                               (str "entering " (:step p)))))))

(defn- law-finding
  "What law l says of outcome position p, at where, entered at entry
  [position where]: {:error msg}, {:unchecked [shown where why]} when the
  run did not keep the values it reads, or nil when it holds."
  [e digested? l p where [ep ewhere :as entry]]
  (let [at (if (= :at (:kind l)) (or ewhere where) where)]
    (if-let [why (unkept e digested? (:needs l) p entry)]
      {:unchecked [(str "`" (:name l) "`") at why]}
      (when-let [why (value-verdict l (:outcome p) (:v ep) (:v p) (rvars/vars-at e ep) (rvars/vars-at e p))]
        {:error (str "breaks `" (:name l) "` at " at ": " (value-shown l p entry) "; " why)}))))

;; --- replaying a step on the value that entered it -----------------------------------------

(defn- unreplayable
  "Why fn step of e cannot be replayed from a recording: writ cannot read
  the source of a fn that does it, one does an effect, or one reads the
  resources of the run (writ.run/*resources*), which a recording does
  not keep; nil when it is pure.  A step is its fn, the fns a `step`
  form maps it to, or, named by a state, the header's :step fn."
  [e step]
  (let [t (:target e)
        qs (for [f (or (get (bgraph/step-maps e) step) [step])]
             (if (namespace f) f (symbol (str t) (str f))))
        why (fn [q]
              ;; effects-of reads no namespace it cannot find, so a fn
              ;; with no source would look pure
              (let [found (when (try (source-url (symbol (namespace q))) (catch Throwable _ nil))
                            (try (rvars/effects-of e q) (catch Throwable _ nil)))
                    shown (str "`" step "`" (when-not (= (name q) (str step)) (str ", done by `" (name q) "`,")))]
                (cond
                  (nil? found) (str "writ cannot read the source of " (namespace q) ", so cannot tell what `" step "` does")
                  (seq found) (str shown " does " (effects/effects-shown found))
                  :else (when-let [path (effects/uses q 'writ.run/*resources*)]
                          (str shown " reads writ.run/*resources*, which the run does not keep ("
                               (str/join " -> " (map #(symbol (name %)) path)) ")")))))]
    (or (rvars/unmodelled e step) (some why qs))))

(defn- replayed
  "[outcome value] step st of a machine (writ.spec.behaviour-run/machine-of)
  gives on x now, or {:now what it gives that is in none of its outcomes}."
  [{:keys [run edges preds]} x]
  (let [r (try {:r (run x)} (catch Throwable ex {:now (str "throws " (pr-str (or (ex-message ex) (str ex))))}))]
    (cond
      (:now r) r
      preds (let [os (vec (for [[o p] preds :when (try (p (:r r)) (catch Throwable _ false))] o))]
              (if (= 1 (count os))
                [(first os) (:r r)]
                {:now (str "returns " (pr-str (:r r)) ", which meets the predicates of " (if (seq os) os "none of its outcomes"))}))
      :else (if-let [o (brun/outcome-of (keys edges) (:r r))]
              [o (brun/value-of (:r r))]
              {:now (str "returns " (pr-str (:r r)) ", tagged with none of its outcomes")}))))

(defn- replay-mismatch
  "How what step st gives now, now ([outcome own-value] or {:now ..}),
  differs from outcome position p, whose own value is own ({:v} or nil
  when the run does not keep it): nil when it does not."
  [st p own now]
  (let [o (:outcome p)]
    (cond
      (not (vector? now)) (:now now)
      (not= o (first now)) (str "gives " (first now) " with " (pr-str (second now)))
      (and own (not= (:v own) (second now))) (str "gives " o " with " (pr-str (second now)))
      (and (contains? p :v) (not= (:v p) (brun/passed st o (second now))))
      (str "gives " o " passing on " (pr-str (brun/passed st o (second now)))))))

(defn- replay-finding
  "What calling fn step s, st of the spec's machine, again on the value
  that entered it says of outcome position p, at where, whose own value
  is own: {:error msg}, {:unchecked [shown where why]} when it cannot be
  replayed, or nil when the code gives what the run recorded."
  [{:keys [cache sns e digested?]} st own p where [ep :as entry]]
  (let [s (:step p)
        fx (cached cache [:var-effects sns] #(bvars/step-effects e))
        why (or (unkept e digested? #{:in} p entry)
                (cached cache [:unreplayable sns s] #(unreplayable e s))
                (rvars/unkept e fx s ep p))]
    (if why
      {:unchecked [(str "the replay of `" s "`") where why]}
      (when-let [differs (let [[now vs] (rvars/replayed e fx s ep p #(replayed st (:v ep)))]
                           (or (replay-mismatch st p own now) vs))]
        {:error (str "`" s "` replays otherwise at " where ": given " (pr-str (:v ep)) " it gave " (:outcome p)
                     (cond own (str " with " (pr-str (:v own)))
                           (contains? p :v) (str " passing on " (pr-str (:v p))))
                     ", but the code now " differs)}))))

(defn- passes-finding
  "Where `passes` makes what step st's edge for outcome position p's
  outcome passes on, and the run keeps the step's own value too: an
  {:error msg} when what it passes on is not that."
  [st p where]
  (when (and (get-in st [:passes (:outcome p)]) (contains? p :own) (contains? p :v))
    (let [want (try (brun/passed st (:outcome p) (:own p)) (catch Throwable ex {::threw (ex-message ex)}))]
      (when (not= want (:v p))
        {:error (str "passes values on otherwise at " where ": " (:step p) "'s " (:outcome p) " edge passes on "
                     (pr-str (:v p)) ", but `passes` makes " (pr-str want) " of its value " (pr-str (:own p)))}))))

;; --- a run's positions, read in turn ----------------------------------------------------

(declare values-of)

(defn- nested-values
  "{:errors :unchecked} of the run of a nested spec that outcome position
  p, at where, carries, held to that spec's step laws."
  [{:keys [digested?] :as ctx} p where]
  (let [s (:step p), nw (:nested p)
        [ins ie] (when nw (bgraph/spec-of s))
        r (when ie (values-of (assoc ctx :sns ins :e ie :digested? (or digested? (boolean (:digested nw))))
                              (:trace nw) "" (if (contains? nw :in) {:v (:in nw) :input true} nil)))]
    {:errors (vec (for [m (:errors r)] (str "in its run of " s " (" where "), " m)))
     :unchecked (vec (for [[n w why] (:unchecked r)] [n (str w " of its run of " s " (" where ")") why]))}))

(defn- own-view
  "Outcome position p as the step's own laws read it, :v its own value:
  :own where `passes` (st's) makes what its edge passes on, and kept
  only when the run keeps it."
  [st p]
  (cond (contains? p :own) (assoc p :v (:own p))
        (get-in st [:passes (:outcome p)]) (assoc (dissoc p :v) ::passes-only true)
        :else p))

(defn- outcome-values
  "{:errors :unchecked} of outcome position p, at where, of a step
  entered at entry [position where], of the run of e: its laws (each on
  the step's own value but :out, on what the edge passes on), its
  replay, what `passes` makes, and a nested spec's run."
  [{:keys [cache sns e digested?] :as ctx} p where entry]
  (let [s (:step p), o (:outcome p)
        fn-step? (not (or (bgraph/nested? s) (bgraph/join-step? s)))
        st (when fn-step? (get-in (cached cache [:machine sns] #(brun/machine-of sns e #{})) [:steps s]))
        mine (own-view st p)
        ls (filter #(or (nil? (:outcome %)) (= o (:outcome %)))
                   (cached cache [:laws sns s] #(vec (step-value-laws cache sns e s))))
        found (concat (map #(law-finding e digested? % (if (= :out (:kind %)) p mine) where entry) ls)
                      (when fn-step?
                        [(replay-finding ctx st (when (contains? mine :v) {:v (:v mine)}) p where entry)
                         ;; a digest of the own value says nothing of what passes makes of it
                         (when-not digested? (passes-finding st p where))]))]
    (reduce (fn [acc {:keys [error unchecked]}]
              (cond error (update acc :errors conj error)
                    unchecked (update acc :unchecked conj unchecked)
                    :else acc))
            (nested-values ctx p where)
            found)))

(defn- passed-error
  "What is wrong where a run at where gives what (shown) the value v,
  when the step before passed on passed ({:v :input}): nil when they
  are one."
  [passed shown v where]
  (when (and passed (not= (:v passed) v))
    (str "passes values on otherwise at " where ": the run " shown " " (pr-str v) ", but "
         (if (:input passed) "its input is " "the step before passed on ") (pr-str (:v passed)))))

(defn- read-position
  "acc (values-of's) after position p at where."
  [ctx acc p where]
  (cond
    (:par p)
    (-> (reduce (fn [acc [j b]]
                  (let [r (values-of ctx b (str where ", branch " (inc j) ", ") (:passed acc) {})]
                    (-> acc
                        (update :errors into (:errors r))
                        (update :unchecked into (:unchecked r))
                        (update :entered merge (:entered r)))))
                acc (map-indexed vector (:par p)))
        (assoc :passed nil))
    (and (:env p) (contains? p :step))
    (let [[ep] (get-in acc [:entered (:step p)])
          err (env-run/recorded-problem (:sns ctx) (:e ctx) (:step p) (:outcome p) (:v ep) (contains? ep :v)
                                        (:with p) (:v p) (contains? p :v))]
      (-> acc
          (update :entered dissoc (:step p))
          (update :errors into (when err [(str "at " where ", " err)]))
          (assoc :passed (when (contains? p :v) {:v (:v p)}))))
    (and (contains? p :outcome) (contains? p :step))
    (let [r (outcome-values ctx p where (get-in acc [:entered (:step p)]))]
      (-> acc
          (update :entered dissoc (:step p))
          (update :errors into (:errors r))
          (update :unchecked into (:unchecked r))
          (assoc :passed (when (contains? p :v) {:v (:v p)}))))
    (contains? p :step)
    (-> acc
        (assoc-in [:entered (:step p)] [p where])
        (update :errors into (when (contains? p :v)
                               (keep identity [(passed-error (:passed acc) (str "gives `" (:step p) "`") (:v p) where)])))
        (assoc :passed nil))
    (contains? p :out)
    (update acc :errors into (when (contains? p :v)
                               (keep identity [(passed-error (:passed acc) (str "ends in " (:out p) " with") (:v p) where)])))
    :else acc))

(defn- values-of
  "{:errors [msg] :unchecked [[shown where why]] :entered :passed} of
  positions ps of a run of e (ctx: :sns :e :digested?, and :cache, an
  atom of what is made once per recording), where prefix places them.
  passed ({:v :input}) is the value the run hands the first of them,
  when it keeps it."
  ([ctx ps prefix passed] (dissoc (values-of ctx ps prefix passed {}) :entered :passed))
  ([ctx ps prefix passed entered]
   (reduce (fn [acc [i p]] (read-position ctx acc p (str prefix "position " (inc i))))
           {:errors [] :unchecked [] :entered entered :passed passed}
           (map-indexed vector ps))))

(defn- unchecked-shown
  "What the report says of the laws and replays a run's values leave
  unchecked, one line per law and reason."
  [shown unchecked]
  (for [[[n why] us] (sort-by (comp str key) (group-by (fn [[n _ why]] [n why]) unchecked))]
    (str shown ": " n " is not checked at " (str/join "; " (distinct (map second us))) ": " why)))

(defn- run-shown [{:keys [run in]} target]
  (str "recorded run of " (or run target) (when (some? in) (str " from " (pr-str in)))))

(defn- run-errors
  "What is wrong with run r of e's graph, its pattern verdicts and the
  step laws its values break: {:errors [msg] :open [msg] :unchecked
  [msg]}, open the patterns it does not decide, unchecked the laws on
  values it did not keep.  A digested run's values are no values to a
  predicate: patterns take them every way, and laws leave them.  cache
  is an atom of what is made once per recording (values-of)."
  [e r cache]
  (let [target (:target e)
        shown (run-shown r target)
        ps (normal (:trace r))
        {:keys [errors ex]} (conform e ps false)
        done? (= :done (first ex))
        pv (when (empty? errors)
             (pattern-verdicts e (if (:digested r) (without-values ps) ps)
                               (when done? [(second ex) (:v (peek ps))])))
        vals (values-of {:sns (:writ.spec/ns e) :e e :digested? (boolean (:digested r)) :cache cache} ps ""
                        (when (contains? r :in) {:v (:in r) :input true}))
        cut (when-not done? (str " (cut short" (when (:error r) (str " by " (pr-str (:error r)))) ")"))]
    {:errors (vec (concat (map #(str shown ": " %) errors)
                          (for [[nm form v why] pv :when (= :violated v)]
                            (str shown " breaks `" nm "`, " (pr-str form) ": " why))
                          (map #(str shown " " %) (:errors vals))))
     :open (vec (for [[nm form v why] pv :when (= :inconclusive v)]
                  (str shown " is inconclusive for `" nm "`, " (pr-str form) ": " why cut
                       ". A run that does not finish neither passes nor fails a pattern.")))
     :unchecked (vec (unchecked-shown shown (:unchecked vals)))}))

(defn check-runs
  "Each run recorded of behaviour spec e's graph, a writ.trace or the
  run map writ.run made before it: [{:run {:run :in}
  :status :errors :unchecked}], :status :ok, :failed (a transition that
  is no edge, a pattern broken, or a value that breaks its step's law)
  or :inconclusive (a pattern a run cut short does not decide);
  :unchecked the step laws on values the run did not keep, which are
  not passed."
  [e runs]
  (let [cache (atom {})
        target (:target e)]
    (vec
      (for [r (map trace/as-run runs)
            :let [{:keys [errors open unchecked]}
                  (if (= target (:run r target))
                    (run-errors e r cache)
                    {:errors [(str (run-shown r target) " is of `" (:run r) "`, not of `" target "`, the spec's target")]})
                  st (cond (seq errors) :failed (seq open) :inconclusive :else :ok)]]
        (cond-> {:run (select-keys r [:run :in]) :status st}
          (not= :ok st) (assoc :errors (into errors open))
          (seq unchecked) (assoc :unchecked unchecked))))))

(defn check-recorded
  "Each call of the spec's recorded files, [{:call c :status :errors}],
  and each run of its graph (check-runs)."
  [{:keys [recordings] :as e}]
  (when (seq recordings)
    (let [all (vec (mapcat #(edn/read-string (slurp %)) recordings))
          {runs true calls false} (group-by #(or (trace/trace? %) (contains? % :trace)) all)
          {bad true runs false} (group-by #(boolean (and (trace/trace? %) (seq (trace/problems %)))) runs)]
      (into (into (vec (check-calls e calls))
                  (for [t bad]
                    {:run (select-keys (trace/as-run t) [:run :in]) :status :failed
                     :errors [(str "a recorded trace is not one: " (str/join "; " (trace/problems t)))]}))
            (when (seq runs)
              (if (bgraph/behaviour? e)
                (check-runs e runs)
                [{:run {} :status :failed
                  :errors ["the recording holds runs of a graph, and the spec is no behaviour spec"]}]))))))
