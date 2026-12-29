(ns writ.spec.trials
  "More trials for a law that is only tested, and `vet`, the spec checked
  alone, before the code."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.spec.surface :refer [*unprobed* registry source-url]]
            [writ.spec.prop :refer [conforms? desugar]]
            [writ.spec.gen :refer [draw par-map]]
            [writ.spec.laws :refer [calls-target? eval-in evaluator holds law-atoms leading-foralls qualify
             test-law]]
            [writ.spec.static :refer [refines-of]]
            [writ.spec.behaviour :as behaviour]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.adequacy :refer [pin-sites]]
            [writ.spec.graph :refer [ensures-laws graph-flow-errors graph-obligations]]
            [writ.spec.fit :refer [lib-pairs type-env-of]]
            [writ.spec.instrument :refer [unwrap! with-uses wrap!]]
            [writ.spec.report :refer [thin-tests unqualify-form]]
            [writ.spec.prove :refer [read-cache spit-whole!]]
            [writ.evidence :as evidence]
            [writ.hash :as hash]))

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
         (not (evidence/lemma? r)) (:prop r) (not (false? (:more-trials opts))) (pos? extra))))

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
  (hash/pr-full (vec (sort-by first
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
              (hash/pr-full [@code (:prop r) (:status r)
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

(defn more-trials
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
        out (par-map #(binding [*unprobed* (boolean (evidence/totality? %))] (law-more-trials st %)) rs)]
    (when (and f (seq @fresh))
      (try (.mkdirs (io/file dir))
           ;; only what this run read or made: an entry for old code is dropped
           (spit-whole! f (hash/pr-full {:version version :trials (merge @used @fresh)}))
           (catch Throwable _ nil)))
    out))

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
            (throw (ex-info (str "`" nm "` is not written yet") {:writ.spec/no-code true})))))))

(defn- example-value
  "Example x's arguments and result, read by ev: nil when reading them
  asks unwritten code what no example says yet, {:error} when they cannot
  be read."
  [ev {:keys [args out]}]
  (binding [*stub-miss* (atom false)]
    (try {:args (mapv ev args) :out (ev out)}
         (catch Throwable ex
           (when-not (:writ.spec/no-code (ex-data ex))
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
    (swap! checked conj [:writ.spec/ran nm])))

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

(defn- reject-outcome
  "What law {:keys [prop example guard-law]} says of the stand-in now in
  place of f: :rejects, :cannot-run when it needs another unwritten fn,
  :holds, or nil when the law does not call f."
  [{:keys [ctx seed publics interns target spec-ns]} f {:keys [prop example guard-law]}]
  (let [qp (when-not (or example guard-law)
             (try (qualify (desugar prop) #{} publics interns target spec-ns) (catch Throwable _ nil)))]
    (when (and qp (some #{(symbol (str target) (str f))} (tree-seq coll? seq qp)))
      (let [[bs body] (leading-foralls qp)
            vars (mapv first bs)
            runs (for [i (range 100)
                       :let [env (into {} (for [[j [x t]] (map-indexed vector bs)]
                                            [x (draw ctx t (mod i 30) (+ seed i (* 7919 j)))]))
                             miss (atom false)
                             r (binding [*stub-miss* miss]
                                 (try (holds (assoc ctx :vars vars) body env)
                                      (catch Throwable _ {:result :fail})))]]
                   (cond @miss :miss (= :fail (:result r)) :fail :else :held))]
        (cond (some #{:fail} runs) :rejects
              (some #{:miss} runs) :cannot-run
              :else :holds)))))

(defn- check-rejects!
  "An implementation the spec rejects stands in for the unwritten fn, and
  each law it can be run on, one that calls no other unwritten fn, must
  tell it apart, or it is a problem."
  [{:keys [problem!] :as v} e tns ev laws]
  (doseq [{f :fn impl :impl} (:rejects e)
          :let [var (ns-resolve tns f)
                stub (some-> var deref)
                g (ev impl)
                outcomes (try
                           (alter-var-root var (constantly g))
                           (vec (keep #(reject-outcome v f %) laws))
                           (finally (alter-var-root var (constantly stub))))]
          ;; a law that needs another unwritten fn judges it once the code exists
          :when (every? #{:holds} outcomes)]
    (problem! (str "no law tells `" f "` from the implementation the spec rejects, "
                   (pr-str impl) ". State what `" f "` must do, so that a law rejects it"))))

(defn- vet-report
  "The report of a spec checked alone: the problems ps found, and what
  was read and run."
  [spec-ns target ps checked ex-vals types]
  (let [ran (count (filter #(and (vector? %) (= :writ.spec/ran (first %))) checked))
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

(defn vet
  "The spec checked alone, when its target has no source yet: what can be
  said of it before any code is written.  Each type it names is drawn and
  conforms; each example fits its fn's signature and :requires; each
  graph is wired by the signatures; a behaviour graph passes the checks
  that need no code (behaviour/spec-errors); each law calls the target; and each
  law that calls a fn on its own variables is run at that fn's examples,
  the target's fns answering there and nowhere else, so a law that
  contradicts an example fails now, not after the code is written.  A
  report with :ok false, since there is no code, and :no-code true."
  [spec-ns opts]
  (let [e (with-uses (assoc (get @registry spec-ns) :writ.spec/ns spec-ns))
        target (or (:target opts) (:target e))
        e (assoc e :target target)
        {:keys [anns]} e
        made? (not (find-ns target))
        tns (create-ns target)
        ;; a behaviour graph's steps need no ann, and laws may call them
        tables (into {} (for [nm (concat (keys anns) (bgraph/step-fns e))] [nm (atom {})]))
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
            ev (fn [f] (eval-in spec-ns f))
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
        ;; a behaviour graph is sound, and its targets and outcomes are its own
        (doseq [err (behaviour/spec-errors e refs)]
          (problem! err))
        ;; a guard's own laws are about the spec's test, not the code
        (doseq [law laws :when (not (or (evidence/example? law) (evidence/guard-law? law)))]
          (vet-law! v law))
        (check-rejects! v e tns ev laws)
        (vet-report spec-ns target @problems @(:checked v) ex-vals types))
      (finally
        (unwrap! @wrapped)
        (when made? (remove-ns target))))))
