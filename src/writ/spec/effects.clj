(ns writ.spec.effects
  "Effect sets: what a fn does beyond computing its result -- :io, :state,
  :time, :random, or :host for interop writ cannot place -- read from the
  effect primitives its code names and from everything it calls, across
  the project's namespaces.  An `effects` form pins a fn's set, so a
  change that makes a shell write to an atom, or read the clock, fails."
  (:require [clojure.string :as str]
            [writ.check :as ck]
            [writ.lower :as l]
            [writ.spec.surface :refer [defn-parts source-url]]
            [writ.spec.prop :refer [head?]]
            [writ.spec.static :refer [ns-names]]
            [writ.book :as book]))

(def kinds
  "The effects writ tells apart."
  #{:io :state :time :random :host})

(def ^:private core-effects
  "clojure.core fns and the effect each does."
  (merge (zipmap '[print println prn pr printf newline flush slurp spit read-line
                   load-file load-string]
                 (repeat :io))
         (zipmap '[swap! reset! swap-vals! reset-vals! vswap! vreset! alter-var-root
                   ref-set alter commute send send-off deliver set! intern
                   compare-and-set! var-set send-via restart-agent
                   ;; a watch or validator changes what every later update does
                   add-watch remove-watch set-validator! alter-meta! reset-meta!]
                 (repeat :state))
         (zipmap '[rand rand-int rand-nth shuffle random-uuid random-sample]
                 (repeat :random))))

(def ^:private lib-effects
  "Namespaces every fn of which does one effect."
  '{clojure.java.io :io, clojure.java.shell :io})

(defn- host-effect
  "The effect of a host member, Class/member."
  [s]
  (let [c (namespace s), m (name s)]
    (cond
      (or (contains? #{"currentTimeMillis" "nanoTime"} m)
          (and (= "now" m) (re-find #"(^|\.)(Instant|LocalDate|LocalDateTime|LocalTime|ZonedDateTime|OffsetDateTime|Clock)$" c))
          (= "sleep" m))
      :time
      (or (contains? #{"randomUUID" "random"} m) (re-find #"Random$" c)) :random
      (contains? #{"getenv" "getProperty" "exit"} m) :io
      :else :host)))

(defn- resolve-sym
  "Symbol s as code in a namespace with these names reads it: [:own f],
  [:fn qualified], [:host s] or nil."
  [s own {:keys [aliases refers]}]
  (cond
    (and (nil? (namespace s)) (str/starts-with? (name s) ".") (not= ".." (name s))) [:host s]
    (nil? (namespace s)) (cond (contains? own s) [:own s]
                               (contains? refers s) [:fn (get refers s)]
                               (contains? core-effects s) [:fn (symbol "clojure.core" (name s))]
                               :else nil)
    (l/host-member? s) [:host s]
    :else (let [q (symbol (namespace s))
                lib (get aliases q q)]
            (if (and (= lib (:self aliases)) (contains? own (symbol (name s))))
              [:own (symbol (name s))]
              [:fn (symbol (str lib) (name s))]))))

(defn- prim-effect
  "The effect fn q (qualified) does itself, or nil."
  [q]
  (let [lib (symbol (namespace q))]
    (cond (= 'clojure.core lib) (get core-effects (symbol (name q)))
          :else (get lib-effects lib))))

(defn- ns-effects
  "For namespace n's forms: {qualified f {:calls #{qualified g} :does
  {effect primitive}}}."
  [n forms]
  (let [nsf (first (filter #(head? % "ns") forms))
        names (assoc-in (ns-names nsf) [:aliases :self] (or (second nsf) n))
        defns (keep #(when (ck/defn-form? %) (defn-parts %)) forms)
        own (set (map :name defns))
        q (fn [f] (symbol (str n) (str f)))]
    (into {} (for [{nm :name params :params body :body} defns
                   :let [syms (filter symbol? (tree-seq coll? seq (cons params body)))
                         rs (keep #(when-let [r (resolve-sym % own names)] (conj r %)) syms)]]
               [(q nm)
                {:calls (set (for [[k x] rs :when (= :own k) :when (not= x nm)] (q x)))
                 :ext (set (for [[k x] rs :when (= :fn k)] x))
                 :does (reduce (fn [m [k x shown]]
                                 (let [eff (case k :host (host-effect x) :fn (prim-effect x) nil)]
                                   (if (and eff (not (contains? m eff))) (assoc m eff shown) m)))
                               {} rs)}]))))

(defn- project-lib? [lib]
  (not (re-find #"^(clojure|jolt)\." (str lib))))

(defn- graph
  "The effect graph across the project namespaces reachable from n."
  [n forms-of]
  (loop [todo [n], seen #{}, g {}]
    (if-let [m (first todo)]
      (if (contains? seen m)
        (recur (rest todo) seen g)
        (let [fs (try (forms-of m) (catch Throwable _ nil))
              local (if fs (ns-effects m fs) {})
              ;; a call into another project namespace is a call of its fn
              local (update-vals local (fn [v] (update v :calls into (filter #(project-lib? (namespace %)) (:ext v)))))
              more (distinct (for [v (vals local), c (:calls v)
                                   :let [lib (symbol (namespace c))]
                                   :when (not (contains? seen lib))]
                               lib))]
          (recur (concat (rest todo) more) (conj seen m) (merge g local))))
      g)))

(defn default-forms-of [n] (book/read-forms (source-url n)))

(defn- distinct-by-end [paths]
  (vals (into (sorted-map) (for [p (reverse paths)] [(str (peek p)) p]))))

(defn effects-of
  "{effect [f ... primitive]} for fn q (qualified): each effect it does,
  with the shortest chain of calls from q to the primitive that does it,
  the primitive as the code names it.  The fns in stop, replaced by
  fakes, are not followed."
  ([q] (effects-of q default-forms-of #{}))
  ([q forms-of] (effects-of q forms-of #{}))
  ([q forms-of stop]
   (let [g (graph (symbol (namespace q)) forms-of)]
     (loop [frontier [[q]], seen #{q}, found {}]
       (if (empty? frontier)
         found
         (let [found (reduce (fn [acc path]
                               (reduce (fn [acc [eff shown]]
                                         (if (contains? acc eff) acc (assoc acc eff (conj path shown))))
                                       acc (sort-by key (:does (get g (peek path))))))
                             found frontier)
               nexts (for [path frontier, c (sort (:calls (get g (peek path))))
                           :when (not (contains? seen c))
                           :when (not (contains? stop c))]
                       (conj path c))]
           (recur (vec (distinct-by-end nexts)) (into seen (map peek nexts)) found)))))))

(defn- show-path [path]
  (str/join " -> " (map #(symbol (name %)) path)))

(defn uses
  "The shortest chain of calls [q f ... v] from fn q (qualified) to a fn
  whose code names var v (qualified), or nil when none does."
  [q v]
  (let [g (graph (symbol (namespace q)) default-forms-of)]
    (loop [frontier [[q]], seen #{q}]
      (when (seq frontier)
        (or (some (fn [path] (let [{:keys [ext calls]} (get g (peek path))]
                               (when (or (contains? ext v) (contains? calls v)) (conj path v))))
                  frontier)
            (let [nexts (for [path frontier, c (sort (:calls (get g (peek path))))
                              :when (not (contains? seen c))]
                          (conj path c))]
              (recur (vec (distinct-by-end nexts)) (into seen (map peek nexts)))))))))

(defn effects-shown
  "Effects found by effects-of, as a report reads them: each effect and
  the chain of calls to it."
  [found]
  (str/join ", " (for [[k path] (sort-by key found)] (str k " (" (show-path path) ")"))))

(defn check-effects
  "Each `effects` form against what its fn does: an effect it does that
  the form does not allow, and one the form allows that it does not do,
  fail it."
  [{:keys [target effects]}]
  (vec (for [[f allowed] (sort-by (comp str first) effects)
             :let [q (if (namespace f) f (symbol (str target) (str f)))
                   actual (effects-of q)
                   extra (sort (remove allowed (keys actual)))
                   unused (sort (remove (set (keys actual)) allowed))
                   errors (concat
                            (for [k extra]
                              (str "`" q "` does " k ", which its effects do not allow: " (show-path (get actual k))))
                            (for [k unused]
                              (str "`" q "` is allowed " k ", but does none; pin what it does,"
                                   " (effects " f " " (pr-str (set (keys actual))) ")")))]]
         (cond-> {:fn q :allowed allowed :actual (set (keys actual))
                  :status (if (seq errors) :failed :ok)}
           (seq errors) (assoc :errors (vec errors))))))
