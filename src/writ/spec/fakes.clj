(ns writ.spec.fakes
  "An effect shell run against fakes: a `fake` replaces an effect fn while
  the check runs a shell, every call of it is logged, a `shell-law` states
  what the run returned and called, and a `faults` form makes each named
  fn fail in turn and holds the shell to the answer it must give."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.spec.effects :refer [default-forms-of effects-of]]
            [writ.spec.gen :refer [draw]]))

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
                "; calls: " (show-calls (:calls (peek @runs)))))))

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

(defn check-shell
  "Each shell law and fault of the spec, run against its fakes."
  [{:keys [e] :as st}]
  (let [sns (the-ns (:writ.spec/ns e))
        fakes (into {} (:fakes e))
        stop (set (keys fakes))]
    (vec (concat
           (for [{:keys [name body] :as sl} (:shell-laws e)]
             (result-of name (if-let [err (reach-error (str "shell law `" name "`") sns body stop)]
                               [err]
                               (keep identity [(with-fakes fakes #(law-failure st sl))]))))
           (for [{:keys [name body faults] :as fl} (:faults e)]
             (result-of name (if-let [err (reach-error (str "fault `" name "`") sns body
                                                       (into stop (keys faults)))]
                               [err]
                               (vec (keep (fn [[fq tag]]
                                            (with-fakes (assoc fakes fq (failing fq))
                                              #(fault-failure st fl fq tag)))
                                          (sort-by (comp str key) faults))))))))))
