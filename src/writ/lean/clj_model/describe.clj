(ns writ.lean.clj-model.describe
  "Pure expectation descriptors for kernel-checked laws, derived from the spec's
  sources and fakes without starting a Lean session: naming prefix, case count,
  exact codecs and parameter types, allowed :assumes values, and reachable
  modelled callees (for `writ.bundle.kernel/verify`)."
  (:require [clojure.string :as str]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.callees :as callees]
            [writ.lean.clj-model.hof :as hof]
            [writ.lean.clj-model.laws :as laws]
            [writ.lean.clj-model.translate :as tr]))

(defn- callee-base [v]
  (let [m #(str/replace (str %) #"[^A-Za-z0-9_]" "_")]
    (str "clj." (m (ns-name (:ns (meta v)))) "." (m (:name (meta v))))))

(declare dry-call-var)

(defn- dry-translate-arity [ar parsed src throw? call-var]
  (let [ps (tr/all-params ar)
        form (if-let [s (:self parsed)] (list 'fn s ps (:body ar)) (list 'fn ps (:body ar)))]
    (tr/translate form (:ns src) nil
                  (cond-> {:arity (count ps) :call-var call-var}
                    throw? (assoc :mode :throw)))))

(defn- dry-source-call [v state throw? caller]
  (let [src (callees/inline-source v)
        parsed (tr/parse-fn (:form src))
        arities (:arities parsed)
        base (callee-base v)]
    (fn [atoms]
      (if-let [i (hof/pick-arity-index arities (count atoms))]
        (let [ar (nth arities i)
              fixed (count (:params ar))
              rest? (some? (:rest ar))
              tag (if throw? (if rest? ".tv" ".t") (if rest? ".v" ".a"))
              rec {:base base :arity fixed :variadic? rest?}]
          (swap! (:edges state) conj [caller rec])
          (when-not (contains? @(:visited state) [v i])
            (swap! (:visited state) conj [v i])
            (dry-translate-arity ar parsed src throw? (dry-call-var state throw? rec)))
          (list* (symbol (str base tag fixed))
                 (tr/pack-args {:clj-model/fixed fixed :clj-model/rest? rest?} atoms)))
        (tr/throws-term)))))

(defn- dry-call-var [state throw? caller]
  (fn [v form]
    (cond
      (callees/inline-source v) (dry-source-call v state throw? caller)
      (str/starts-with? (str (ns-name (:ns (meta v)))) "clojure.") (tr/refuse! :unmodelled-fn form)
      (not (fn? @v)) (tr/refuse! :unmodelled-form form)
      :else (tr/refuse! :no-source form))))

(defn- reachable-from [adj start]
  (loop [todo [start] seen #{start}]
    (if-let [x (peek todo)]
      (let [nexts (remove seen (get adj x))]
        (recur (into (pop todo) nexts) (into seen nexts)))
      seen)))

(defn- summarize-call-graph [edges]
  (let [adj (reduce (fn [m [a b]] (update m a (fnil conj #{}) b)) {} edges)
        nodes (disj (into #{} (mapcat identity edges)) :root)
        reach (into {} (map (fn [n] [n (reachable-from adj n)])) nodes)
        same-scc? (fn [a b] (and (contains? (reach a) b) (contains? (reach b) a)))
        exported (set (for [[a b] edges :when (or (= :root a) (not (same-scc? a b)))] b))
        cross-edges (set (for [a exported
                               b (disj (reach a) a)
                               :when (and (contains? exported b) (not (same-scc? a b)))]
                           [a b]))]
    {:callees (vec (sort-by (juxt :base :arity :variadic?) exported))
     :bases (set (map :base nodes))
     :edges cross-edges}))

(defn- dry-run-mode [spec-ns f mode]
  (let [throw? (= :throw mode)
        codecs (:codecs f)
        fn-params (into {} (keep-indexed (fn [i c] (when-let [k (:fn-arity c)] [i k]))) codecs)
        state {:visited (atom #{}) :edges (atom #{})}]
    (binding [callees/*source-override* (laws/state-override (:state f) callees/*source-override*)]
      (tr/translate (:fn f) spec-ns nil
                    (cond-> {:arity (count codecs) :call-var (dry-call-var state throw? :root)}
                      throw? (assoc :mode :throw)
                      (seq fn-params) (assoc :fn-params fn-params)
                      (:assumed-hosts f) (assoc :assumed-hosts (:assumed-hosts f)))))
    (assoc (summarize-call-graph @(:edges state)) :mode (or mode :option))))

(defn- allowed-assumes [fns prop]
  (let [host-note (some :assumes-note fns)]
    (cond-> #{host-note}
      (and (some :open-records? fns) (laws/uses-same? prop))
      (conj (if host-note (str host-note "; " laws/plain-rest-assumption) laws/plain-rest-assumption)))))

(defn- case-descriptor [spec-ns f throw-f]
  (let [opt (try (dry-run-mode spec-ns f nil) (catch Throwable _ nil))
        thr (when throw-f (try (dry-run-mode spec-ns throw-f :throw) (catch Throwable _ nil)))
        modes (vec (keep identity [opt thr]))]
    (when (empty? modes)
      (dry-run-mode spec-ns f nil))
    {:codecs (mapv :enc (:codecs f))
     :param-types (mapv #(nth % 2) (partition 3 (:params f)))
     :modes modes}))

(defn describe-law
  "Re-derive the expected kernel theorem metadata for law `law-name` of `spec-ns` (proposition
   `prop`, type env `tenv`) without starting a Lean session: case count, naming prefix,
   exact codecs and parameter types, allowed :assumes values, and reachable callees under
   the current `writ.lean.clj-model.state/*fakes*` binding. Returns {:checkable true …} or
   {:checkable false :why s}."
  [spec-ns law-name prop tenv]
  (try
    (binding [laws/*spec-ns* spec-ns
              b/*define-codecs?* false
              callees/*find-source* laws/find-source
              callees/*find-constant* laws/find-constant]
      (let [fns (vec (laws/law-fn prop tenv))
            throw-fns (when (laws/says-throws? prop)
                        (try (vec (laws/law-fn prop tenv true)) (catch Throwable _ nil)))
            cases (mapv (fn [i f] (case-descriptor spec-ns f (when throw-fns (nth throw-fns i nil))))
                        (range) fns)]
        {:checkable true
         :prefix (laws/law-prefix spec-ns law-name)
         :cases cases
         :assumes-allowed (allowed-assumes fns prop)}))
    (catch Throwable t
      {:checkable false :why (or (ex-message t) (str t))})))
