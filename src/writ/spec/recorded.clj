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
            [writ.spec.behaviour-run :as brun]
            [writ.spec.laws :refer [eval-in qualify]]
            [writ.spec.instrument :refer [unwrap! wrap!]]
            [writ.spec.static :refer [refines-of]]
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

(defn- read-outcome [ctx [_ a] p]
  (if (and (= :outcome (:kind p)) (contains? a (:step p)))
    (if-let [errs (seq (nested-errors p))]
      {:error (str (:step p) " gave " (:outcome p) ": " (first errs))}
      (moved ctx (:step p) (:outcome p)))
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
   (let [ctx {:e e :graph (into {} (:behaviour-graph e)) :branch? branch?}]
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

(defn- step-value-laws
  "The laws of step of e (of spec-ns sns) a recorded value is held to:
  its step laws (writ.spec.behaviour/value-laws), each with :f its test
  as a fn, and, for a step read by `outcomes` predicates, `g:step`, that
  the outcome given is the one its predicates read of the value."
  [sns e step]
  (concat
    (for [l (bh/value-laws e step)]
      (assoc l :f (brun/pred-fn sns (:test l))))
    (when-let [ps (get (bgraph/predicates e (refines-of e)) step)]
      [{:name (str (bgraph/graph-name e) ":" step) :kind :outcomes :needs #{:out}
        :preds (for [[o p] (sort-by (comp str key) ps)] [o (brun/pred-fn sns p)])}])))

(defn- value-verdict
  "nil when law l holds of input x and value v, which a step gave with
  outcome o, else why it does not."
  [l o x v]
  (if (= :outcomes (:kind l))
    (let [os (vec (for [[o' p] (:preds l) :when (try (p v) (catch Throwable _ false))] o'))]
      (when-not (= [o] os)
        (str "its outcomes' predicates read " (if (seq os) os "none of them") " of what it gave, not " o)))
    (let [r (try {:ok ((:f l) x v)} (catch Throwable ex {:threw (or (ex-message ex) (str ex))}))]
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

(defn- law-finding
  "What law l says of outcome position p, at where, entered at entry
  [position where]: {:error msg}, {:unchecked [law where why]} when the
  run did not keep the values it reads, or nil when it holds."
  [digested? l p where [ep ewhere :as entry]]
  (let [at (if (= :at (:kind l)) (or ewhere where) where)
        has? {:in (and entry (contains? ep :v)) :out (contains? p :v)}
        missing (remove has? (:needs l))]
    (cond
      digested? {:unchecked [(:name l) at "the run keeps its values digested (:digest)"]}
      (seq missing) {:unchecked [(:name l) at (str "the run keeps no value "
                                                   (if (= [:out] missing)
                                                     (str (:step p) " gave with " (:outcome p))
                                                     (str "entering " (:step p))))]}
      :else (when-let [why (value-verdict l (:outcome p) (:v ep) (:v p))]
              {:error (str "breaks `" (:name l) "` at " at ": " (value-shown l p entry) "; " why)}))))

(declare values-of)

(defn- nested-values
  "{:errors :unchecked} of the run of a nested spec that outcome position
  p, at where, carries, held to that spec's step laws."
  [{:keys [digested?] :as ctx} p where]
  (let [s (:step p), nw (:nested p)
        [ins ie] (when nw (bgraph/spec-of s))
        r (when ie (values-of (assoc ctx :sns ins :e ie :digested? (or digested? (boolean (:digested nw))))
                              (:trace nw) ""))]
    {:errors (vec (for [m (:errors r)] (str "in its run of " s " (" where "), " m)))
     :unchecked (vec (for [[n w why] (:unchecked r)] [n (str w " of its run of " s " (" where ")") why]))}))

(defn- outcome-values
  "{:errors :unchecked} of outcome position p, at where, of a step
  entered at entry [position where], of the run of e."
  [{:keys [sns e digested? laws] :as ctx} p where entry]
  (let [o (:outcome p)
        k [sns (:step p)]
        all (or (get @laws k) (get (swap! laws assoc k (vec (step-value-laws sns e (:step p)))) k))
        ls (filter #(or (nil? (:outcome %)) (= o (:outcome %))) all)]
    (reduce (fn [acc l]
              (let [{:keys [error unchecked]} (law-finding digested? l p where entry)]
                (cond error (update acc :errors conj error)
                      unchecked (update acc :unchecked conj unchecked)
                      :else acc)))
            (nested-values ctx p where)
            ls)))

(defn- values-of
  "{:errors [msg] :unchecked [[law where why]] :entered} of positions ps
  of a run of e (ctx: :sns :e :digested?, and :laws, an atom of each
  step's laws as they are made), where prefix places them."
  ([ctx ps prefix] (dissoc (values-of ctx ps prefix {}) :entered))
  ([ctx ps prefix entered]
   (reduce
     (fn [acc [i p]]
       (let [where (str prefix "position " (inc i))]
         (cond
           (:par p)
           (reduce (fn [acc [j b]]
                     (let [r (values-of ctx b (str where ", branch " (inc j) ", ") {})]
                       (-> acc
                           (update :errors into (:errors r))
                           (update :unchecked into (:unchecked r))
                           (update :entered merge (:entered r)))))
                   acc (map-indexed vector (:par p)))
           (and (contains? p :outcome) (contains? p :step) (not (bgraph/join-step? (:step p))))
           (let [r (outcome-values ctx p where (get-in acc [:entered (:step p)]))]
             (-> acc
                 (update :entered dissoc (:step p))
                 (update :errors into (:errors r))
                 (update :unchecked into (:unchecked r))))
           (and (contains? p :step) (not (contains? p :outcome)))
           (assoc-in acc [:entered (:step p)] [p where])
           :else acc)))
     {:errors [] :unchecked [] :entered entered}
     (map-indexed vector ps))))

(defn- unchecked-shown
  "What the report says of the laws a run's values leave unchecked, one
  line per law and reason."
  [shown unchecked]
  (for [[[n why] us] (sort-by (comp str key) (group-by (fn [[n _ why]] [n why]) unchecked))]
    (str shown ": `" n "` is not checked at " (str/join "; " (distinct (map second us))) ": " why)))

(defn- run-shown [{:keys [run in]} target]
  (str "recorded run of " (or run target) (when (some? in) (str " from " (pr-str in)))))

(defn- run-errors
  "What is wrong with run r of e's graph, its pattern verdicts and the
  step laws its values break: {:errors [msg] :open [msg] :unchecked
  [msg]}, open the patterns it does not decide, unchecked the laws on
  values it did not keep.  A digested run's values are no values to a
  predicate: patterns take them every way, and laws leave them.  laws
  is an atom of the step laws made so far, shared across runs."
  [e r laws]
  (let [target (:target e)
        shown (run-shown r target)
        ps (normal (:trace r))
        {:keys [errors ex]} (conform e ps false)
        done? (= :done (first ex))
        pv (when (empty? errors)
             (pattern-verdicts e (if (:digested r) (without-values ps) ps)
                               (when done? [(second ex) (:v (peek ps))])))
        vals (values-of {:sns (:writ.spec/ns e) :e e :digested? (boolean (:digested r)) :laws laws} ps "")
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
  (let [laws (atom {})
        target (:target e)]
    (vec
      (for [r (map trace/as-run runs)
            :let [{:keys [errors open unchecked]}
                  (if (= target (:run r target))
                    (run-errors e r laws)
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
