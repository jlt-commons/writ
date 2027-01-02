(ns writ.spec.fakes
  "An effect shell run against fakes: a `fake` replaces an effect fn while
  the check runs a shell, every call of it is logged, a `shell-law` states
  what the run returned and called, and a `faults` form makes each named
  fn fail in turn and holds the shell to the answer it must give.  A
  `store` is an atom of the spec's a fake saves to; a shell law sets it,
  and the shell's own atoms, with writ.spec.vars/with-vars, and taken to
  the kernel it is checked over the shell's source with each faked fn read
  as its fake (writ.lean.clj-model.state/*fakes*), the store passed as
  state: what it says of the saved state is then proved, not only run."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.spec.effects :refer [default-forms-of effects-of]]
            [writ.spec.gen :refer [draw]]
            [writ.spec.surface :refer [fail!]]))

(def ^:dynamic *log*
  "The calls of faked fns in the run under way, an atom, or nil."
  nil)

(def ^:dynamic *runs*
  "Each run a shell law made, an atom, or nil."
  nil)

(def ^:private draws
  "How many argument sets a shell law or a fault is run on."
  30)

(defn- logging
  "f, logging each call as {:fn this :name q :args [...]}."
  [q f]
  (let [self (promise)
        g (fn [& args]
            (when *log* (swap! *log* conj {:fn @self :name q :args (vec args)}))
            (apply f args))]
    (deliver self g)
    g))

(defn- failing [q]
  (fn [& _] (throw (ex-info (str "writ fault: " q) {:writ/fault q}))))

(defn- with-fakes
  "Call thunk with each var of fakes ({qualified impl}) replaced, logging."
  [fakes thunk]
  (let [vars (into {} (for [[q impl] fakes] [(resolve q) [q impl]]))
        orig (into {} (for [v (keys vars)] [v @v]))]
    (try
      (doseq [[v [q impl]] vars] (alter-var-root v (constantly (logging q impl))))
      (thunk)
      (finally
        (doseq [[v f] orig] (alter-var-root v (constantly f)))))))

(defn run*
  "What thunk did: {:result r} or {:error msg}, with :calls, the faked
  fns it called in order, each as {:name :args}."
  [thunk]
  (let [log (atom [])]
    (binding [*log* log]
      (let [r (try {:result (thunk)}
                   (catch Throwable e {:error (or (ex-message e) (str e))}))]
        (let [r (assoc r :calls (mapv #(select-keys % [:name :args]) @log)
                       ::log @log)]
          (when *runs* (swap! *runs* conj r))
          r)))))

(defn called
  "The argument vectors of each call run r made to faked fn f, in order."
  [r f]
  (vec (keep #(when (= f (:fn %)) (:args %)) (::log r))))

(defn before?
  "Whether run r called faked fn f before it first called g; false when
  it called either not at all."
  [r f g]
  (let [i (first (keep-indexed #(when (= f (:fn %2)) %1) (::log r)))
        j (first (keep-indexed #(when (= g (:fn %2)) %1) (::log r)))]
    (boolean (and i j (< i j)))))

(defn- show-calls [calls]
  (if (empty? calls)
    "none"
    (str/join " " (for [{:keys [name args]} calls] (pr-str (apply list name args))))))

(defn- binder-pairs [binders] (partition 2 binders))

(defn- draw-args
  "The i-th argument set for binders."
  [ctx binders seed i]
  (vec (map-indexed (fn [j [_ t]] (draw ctx t (mod i 30) (+ seed i (* 7919 j))))
                    (binder-pairs binders))))

(defn- show-bound [binders args]
  (str "[" (str/join " " (mapcat (fn [[s _] a] [s (pr-str a)]) (binder-pairs binders) args)) "]"))

(defn- referenced
  "The project fns, by qualified name, body names in spec namespace sns."
  [sns body]
  (distinct (for [s (filter symbol? (tree-seq coll? seq body))
                  :let [v (try (ns-resolve sns s) (catch Throwable _ nil))]
                  :when (var? v)
                  :let [q (symbol v)]
                  :when (not (re-find #"^(clojure|jolt|writ\.spec)(\.|$)" (namespace q)))]
              q)))

(defn- reach-error
  "An effect, other than :state, body would do past the fakes stop: the
  run would touch the world, or not repeat."
  [what sns body stop]
  (when-let [[k path] (first (for [q (remove stop (referenced sns body))
                                   [k path] (sort-by key (effects-of q default-forms-of stop))
                                   :when (not= :state k)]
                               [k path]))]
    (str what " would do " k ": " (str/join " -> " (map #(symbol (name %)) path))
         "; give `" (last (butlast path)) "` a fake")))

(defn- law-failure
  "The first draw on which shell law f does not return true, as a message."
  [{:keys [ctx seed]} {:keys [name binders f]}]
  (first (for [i (range draws)
               :let [args (draw-args ctx binders seed i)
                     runs (atom [])
                     ok (binding [*runs* runs] (try (apply f args) (catch Throwable e e)))]
               :when (not (true? ok))]
           (str "shell law `" name "` fails for " (show-bound binders args)
                (when (instance? Throwable ok) (str ": it threw " (or (ex-message ok) (str ok))))
                ;; the calls of its last run, when it ran the shell with `run`
                (when-let [r (peek @runs)] (str "; calls: " (show-calls (:calls r))))))))

(defn- fault-failure
  "How the shell, with faked fn fq failing, does not answer with tag."
  [{:keys [ctx seed]} {:keys [name binders f body]} fq tag]
  (let [runs (for [i (range draws)
                   :let [args (draw-args ctx binders seed i)]]
               [args (run* #(apply f args))])
        tried (filter (fn [[_ r]] (some #(= fq (:name %)) (:calls r))) runs)
        shown (fn [args] (pr-str (walk/postwalk-replace (zipmap (map first (binder-pairs binders)) args) body)))]
    (if (empty? tried)
      (str "fault `" name "`: `" fq "` is never called, so its failure is never tried")
      (first (for [[args {:keys [result error]}] tried
                   :when (or error (not (and (vector? result) (= tag (first result)))))]
               (str "fault `" name "`: with `" fq "` failing, " (shown args)
                    (if error
                      (str " threw; answer [" tag " ...] instead")
                      (str " returned " (pr-str result) ", not [" tag " ...]"))))))))

(defn- result-of [nm errors]
  (cond-> {:name nm :status (if (seq errors) :failed :ok)}
    (seq errors) (assoc :errors (vec errors))))

;; ── Stores ──────────────────────────────────────────────────────────────────────────────

(defn- resolved [sns x]
  (when (symbol? x) (try (ns-resolve sns x) (catch Throwable _ nil))))

(defn- with-vars-forms
  "The (writ.spec.vars/with-vars [v x ...] ...) forms of body, read in sns."
  [sns body]
  (filter #(and (seq? %) (= "writ.spec.vars/with-vars" (some-> (resolved sns (first %)) symbol str)))
          (tree-seq coll? seq body)))

(defn- store-errors
  "Why a shell law or fault, `what`, over binders and body, uses one of
  the spec's stores wrongly: it reads one that no with-vars of it sets,
  whose value is then whatever a run before it left; or it sets one to a
  binder of another type than the store's shape."
  [what sns stores binders body]
  (let [by-var (into {} (for [{:keys [name shape]} stores
                              :let [v (resolved sns name)] :when v]
                          [v [name shape]]))
        ty (into {} (map vec (binder-pairs binders)))
        sets (for [[_ bv] (with-vars-forms sns body)
                   :when (vector? bv)
                   [x init] (partition 2 bv)
                   :let [v (resolved sns x)] :when (by-var v)]
               [v init])
        set? (set (map first sets))]
    (concat
      (for [[v [nm]] (sort-by (comp str key) by-var)
            :when (and (not (set? v))
                       (some #(= v (resolved sns %)) (filter symbol? (tree-seq coll? seq body))))]
        (str what " reads store `" nm "` without setting it: set it with with-vars, or a run sees"
             " what the one before it left"))
      (for [[v init] sets
            :let [[nm shape] (by-var v)]
            :when (and (contains? ty init) (not= shape (get ty init)))]
        (str what " sets store `" nm "`, of shape " (pr-str shape) ", to `" init "`, a "
             (pr-str (get ty init)))))))

;; ── The kernel ─────────────────────────────────────────────────────────────────────────

(defn- fake-sources
  "{var {:form (fn name [...] ...) :ns}}: each fake given as a fn form, as the kernel route
  reads the fn it replaces (writ.lean.clj-model.state/*fakes*), named for that fn."
  [e sns]
  (into {} (for [[q _ form] (:fakes e)
                 :when (and (seq? form) (contains? '#{fn clojure.core/fn} (first form)))
                 :let [v (resolve q)]
                 :when (var? v)]
             [v {:form (if (symbol? (second form)) form (list* 'fn (symbol (name q)) (rest form)))
                 :ns sns}])))

(defn- kernel-results
  "{:by-law {law-name kernel-entry} :evidence ev} for each shell law of `laws` (each that ran
  clean), taken to writ's kernel over the shell's sources with each faked fn read as its
  fake: a law that sets the spec's stores and the shell's atoms with with-vars is checked
  with them passed as state (writ.lean.clj-model.state).  {:by-law {}} unless opts ask for
  the kernel."
  [{:keys [e opts tenv]} sns laws]
  (if-let [k (and (seq laws) (:kernel opts))]
    (let [fakes (fake-sources e sns)
          check (requiring-resolve 'writ.lean.clj-model.laws/check-laws)
          {:keys [results evidence]} (with-bindings {(requiring-resolve 'writ.lean.clj-model.state/*fakes*) fakes}
                                       (check sns
                                              (vec (for [{:keys [name binders body]} laws]
                                                     {:law name :kind :law :status :tested :prop (list 'forall binders body)}))
                                              tenv (if (map? k) k {})))]
      {:by-law (into {} (map (juxt :law :kernel)) results)
       :evidence evidence})
    {:by-law {}}))

(defn validate-shell-law-names!
  "Fail when `shell-laws` declares any shell law name more than once."
  [shell-laws]
  (doseq [[nm entries] (group-by :name shell-laws)
          :when (< 1 (count entries))]
    (fail! "shell law `" nm "` is defined more than once; shell law names must be unique"))
  nil)

(defn shell-law-expectations
  "{law-name expectation} for every shell law of spec entry `e` (in namespace `spec-ns` with
  type environment `tenv`), re-derived from the spec's shell declarations and fakes for
  `writ.bundle.kernel/verify` to hold shell kernel evidence to."
  [e spec-ns tenv]
  (validate-shell-law-names! (:shell-laws e))
  (if (empty? (:shell-laws e))
    {}
    (let [sns (the-ns spec-ns)
          stop (set (map first (:fakes e)))
          stores (:stores e)
          fakes (fake-sources e spec-ns)
          describe (requiring-resolve 'writ.lean.clj-model.describe/describe-law)
          forget! (requiring-resolve 'writ.lean.clj-model.laws/forget-sources!)]
      (forget!)
      (with-bindings {(requiring-resolve 'writ.lean.clj-model.state/*fakes*) fakes}
        (into {}
              (for [{:keys [name binders body]} (:shell-laws e)
                    :let [what (str "shell law `" name "`")
                          static-err (or (reach-error what sns body stop)
                                         (first (store-errors what sns stores binders body)))]]
                [name (if static-err
                        {:checkable false :why static-err}
                        (describe spec-ns name (list 'forall binders body) tenv))]))))))

(defn check-shell-with-evidence
  "Each shell law and fault of the spec, run against its fakes; each
  shell law that holds on every run, when opts ask for the kernel, taken
  to it too (:kernel). Returns {:results [...] :kernel-evidence ev}."
  [{:keys [e] :as st}]
  (validate-shell-law-names! (:shell-laws e))
  (let [sns (the-ns (:writ.spec/ns e))
        fakes (into {} (map (juxt first second)) (:fakes e))
        stop (set (keys fakes))
        stores (:stores e)
        laws (vec (for [{:keys [name body binders] :as sl} (:shell-laws e)
                        :let [what (str "shell law `" name "`")]]
                    [sl (result-of name (if-let [err (or (reach-error what sns body stop)
                                                         (first (store-errors what sns stores binders body)))]
                                          [err]
                                          (keep identity [(with-fakes fakes #(law-failure st sl))])))]))
        {kernel :by-law evidence :evidence}
        (kernel-results st (ns-name sns) (keep (fn [[sl r]] (when (= :ok (:status r)) sl)) laws))]
    {:results
     (vec (concat
            (for [[_ r] laws] (cond-> r (kernel (:name r)) (assoc :kernel (kernel (:name r)))))
            (for [{:keys [name body binders faults] :as fl} (:faults e)]
              (result-of name (if-let [err (or (reach-error (str "fault `" name "`") sns body
                                                            (into stop (keys faults)))
                                               (first (store-errors (str "fault `" name "`") sns stores binders body)))]
                                [err]
                                (vec (keep (fn [[fq tag]]
                                             (with-fakes (assoc fakes fq (failing fq))
                                               #(fault-failure st fl fq tag)))
                                           (sort-by (comp str key) faults))))))))
     :kernel-evidence evidence}))

(defn check-shell
  "Each shell law and fault of the spec, run against its fakes; each
  shell law that holds on every run, when opts ask for the kernel, taken
  to it too (:kernel)."
  [st]
  (:results (check-shell-with-evidence st)))
