(ns writ.spec.probe
  "Which ways the code's tests went: probes put in the target note the
  branches, combos and ties its laws' tests reach."
  (:require [clojure.walk :as walk]
            [clojure.string :as str]
            [writ.book :as book]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.random :as random]
            [clojure.test.check.rose-tree :as rose]
            [writ.spec.surface :refer [*unprobed* defn-parts source-url]]
            [writ.spec.laws :refer [related-gen]]
            [writ.spec.adequacy :refer [rejects-at-env]]
            [writ.spec.calls :refer [call-graph reachable-fns]]
            [writ.spec.instrument :refer [unwritten?]]))

;; --- which ways the code's tests went -------------------------------------------

(def ^:private coverage
  "[target id] -> the outcomes the test with that id had, while a check of
  the target ran its laws."
  (atom {}))

(defn -cov
  "Note that test id of target came out v, and give v back."
  [target id v]
  (when-not *unprobed*
    (swap! coverage update [target id] (fnil conj #{}) (boolean v)))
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
        (do (when-not *unprobed*
              (swap! combos update [target id] (fnil conj #{}) outs))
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
    (list `writ.spec/-combo (list 'quote target) id (keyword (name (first f)))
          (vec (for [p parts] (list 'fn [] (walk p)))))))

(defn- probed-sort-by
  "A sort-by run by -sort-by, noted in found."
  [walk found ids target f]
  (let [id (swap! ids inc)]
    (swap! found assoc id {:op :sort-by :form f})
    (list `writ.spec/-sort-by (list 'quote target) id (walk (nth f 1)) (walk (nth f 2)))))

(defn- probed-pick-by
  "A min-key or max-key run by -pick-by, noted in found."
  [walk found ids target f]
  (let [id (swap! ids inc)]
    (swap! found assoc id {:op :pick-by :form f})
    (list `writ.spec/-pick-by (list 'quote target) id (first f) (walk (nth f 1)) (vec (map walk (drop 2 f))))))

(defn- probed-apply-pick-by
  "An (apply min-key ...) or (apply max-key ...) run by -pick-by, noted
  in found."
  [walk found ids target f]
  (let [id (swap! ids inc)]
    (swap! found assoc id {:op :pick-by :form f})
    (list `writ.spec/-pick-by (list 'quote target) id (second f) (walk (nth f 2)) (walk (nth f 3)))))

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
        run (fn [f args] (try {:ok (apply f args)} (catch Throwable _ :writ.spec/threw)))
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

(defn tie-flips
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

(defn tie-trials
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
       (and (seq? %) (= `writ.spec/-combo (first %)) (= 5 (count %)) (vector? (nth % 4)))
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
        (apply list 'if (list `writ.spec/-cov (list 'quote target) id (walk t denv))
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

(defn- clear-probe-notes!
  "Drop what earlier checks noted of target t's tests, operands and sorts."
  [t]
  (swap! coverage #(into {} (remove (fn [[[x] _]] (= x t))) %))
  (swap! combos #(into {} (remove (fn [[[x] _]] (= x t))) %))
  (swap! ties #(into {} (remove (fn [[[x] _]] (= x t))) %)))

(defn install-check-probes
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

(defn probe-tie-sorts
  "The sorts, arg-mins and arg-maxes of target's code among probes, each
  {:key [target id] :form :fname}."
  [probes target]
  (vec (for [{t :target :keys [combos]} probes
             :when (= t target)
             [id {:keys [op form] fname :fn}] combos
             :when (contains? #{:sort-by :pick-by} op)]
         {:key [t id] :form form :fname fname})))

(defn component-reach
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

(defn coverage-notes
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

(defn with-coverage-notes
  "Report r with notes, the cases its laws never tried, said."
  [r notes]
  (cond-> r
    (seq notes)
    (-> (assoc :one-way-tests (vec notes))
        (update :message str
                "\n\n  tests of the code no law took both ways; each is a case the laws never"
                " try. If it can happen, say what the code does then:\n"
                (str/join "\n" (map #(str "    " %) (take 12 notes)))))))
