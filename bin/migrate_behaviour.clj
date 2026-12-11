(ns migrate-behaviour
  "Rewrite a spec's retired forms as the behaviour-graph DSL's.

    jolt bin/migrate_behaviour.clj path/to/x_spec.clj ...

  - (graph g {:states .. :edges ..}) first goes through
    bin/migrate_graph.clj, to anns and rules;
  - (graph g {rules}) becomes (graph {rules}), :name g kept when g is
    not the target's last part, its :never and :before pairs
    (never A B) and (before A B);
  - (machine m {:step f :start s :transitions t ...}) becomes
    (graph {:step f ...} s {..} ...), the start's row first, :name m kept
    when m is not f, :never and :before as above;
  - (invariant g :state [v] pred) becomes (at State (fn [v] pred)), State
    the declared type the keyword names;
  - (flow f [params] chain ...) becomes (calls f [params] chain ...);
  - an ann's step options become step forms after it: :when (and :else)
    (when f guard), :cases (when f {Target guard ...}) with their frames
    and roles as (changes f {Target [..]}) and (by f {Target #{..}}),
    :changes (changes f [..]), :by (by f #{..}), and :tested the graph's
    :tested {[State f] \"why\"}; the step is [State f] where the file has
    more than one ann of f;
  - the writ.spec :refer vector follows.

  Text outside the rewritten forms is left as it is.  What it cannot
  rewrite it leaves with a TODO comment, and prints.  See
  docs/migrating-to-behaviour-graphs.md."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]))

;; bin/migrate_graph.clj, loaded without running it on our arguments
(binding [*command-line-args* nil]
  (load-file (str (.getParent (java.io.File. ^String *file*)) "/migrate_graph.clj")))

(def ^:private form-spans @(resolve 'migrate-graph/form-spans))
(def ^:private migrate-graph @(resolve 'migrate-graph/migrate))

(defn- head [f] (when (seq? f) (first f)))

(defn state-name
  "The keyword writ names type t by as a state, as writ.spec.surface/state-name."
  [t]
  (let [kebab #(str/lower-case (str/replace % #"([a-z0-9])([A-Z])" "$1-$2"))]
    (keyword (if (symbol? t)
               (kebab (name t))
               (str/join "-" (keep #(cond (symbol? %) (kebab (name %)) (keyword? %) (name %))
                                   (tree-seq coll? seq t)))))))

(defn- default-graph-name
  "The last part of the target the file's spec form names."
  [forms ns-name]
  (let [s (first (filter #(= 'spec (head %)) forms))
        t (if (and s (symbol? (second s)))
            (str (second s))
            (str/replace (str ns-name) #"-spec$" ""))]
    (symbol (last (str/split t #"\.")))))

(defn- declared-types
  "The type names the file declares: refinements, brands, records, data
  types and their constructors."
  [forms]
  (set (concat
         (for [f forms :when (contains? '#{refine brand record-type} (head f))] (second f))
         (for [f forms :when (= 'data (head f))
               x (cons (second f) (drop 2 f))
               :let [c (if (seq? x) (first x) x)]
               :when (symbol? c)]
           c))))

(defn- map-text
  "A map as text, one entry a line past the first when it has more than
  three, its entries in the order given."
  [kvs indent]
  (if (<= (count kvs) 3)
    (str "{" (str/join ", " (for [[k v] kvs] (str (pr-str k) " " (pr-str v)))) "}")
    (str "{" (str/join (str "\n" (apply str (repeat (inc indent) " ")))
                       (for [[k v] kvs] (str (pr-str k) " " (pr-str v)))) "}")))

(defn- pair-text [k pairs]
  (for [[a b] pairs] (str "(" (name k) " " (pr-str a) " " (pr-str b) ")")))

(defn- convert-rules
  "The text of (graph nm rules) in the new form."
  [[_ nm rules] default]
  (let [kvs (concat (when (not= nm default) [[:name nm]])
                    (remove #(contains? #{:never :before} (key %)) rules))]
    (str/join "\n" (concat [(str "(graph " (map-text kvs 7) ")")]
                           (pair-text :never (:never rules))
                           (pair-text :before (:before rules))))))

(defn- convert-machine
  "The text of (machine nm m) as a graph of values."
  [[_ nm {:keys [step start transitions final never before states events]}]]
  (let [kvs (cond-> []
              (not= nm step) (conj [:name nm])
              true (conj [:step step])
              final (conj [:final final])
              states (conj [:states states])
              events (conj [:events events]))
        rows (cons [start (get transitions start {})] (remove #(= start (key %)) transitions))
        w (apply max (map (comp count pr-str first) rows))]
    (str/join "\n" (concat [(str "(graph " (map-text kvs 7)
                                 (apply str (for [[s es] rows]
                                              (let [st (pr-str s)]
                                                (str "\n  " st (apply str (repeat (- w (count st)) " ")) " "
                                                     (if (empty? es) "{}" (str "{" (str/join ", " (for [[ev t] es] (str (pr-str ev) " " (pr-str t)))) "}"))))))
                                 ")")]
                           (pair-text :never never)
                           (pair-text :before before)))))

(defn- convert-invariant
  "The text of (invariant g state [v] pred) as an `at`, or [nil todo]
  when no declared type is named by state."
  [[_ _ state [v] pred :as f] types]
  (let [ts (filter #(= state (state-name %)) (sort-by str types))]
    (if (= 1 (count ts))
      [(str "(at " (first ts) " (fn [" v "] " (pr-str pred) "))")]
      [nil (str "(invariant ... " state " ...): no one declared type is named " state
                "; write (at Type (fn [" v "] " (pr-str pred) ")) with the state's type")])))

;; --- an ann's step options --------------------------------------------------------

(def ^:private step-keys #{:when :else :changes :by :cases :tested})

(defn- members [t] (if (and (seq? t) (= 'Or (first t))) (mapcat members (rest t)) [t]))

(defn- state-type
  "The type of the state an ann's signature steps from: its first
  parameter of a declared type, else its first, its first member when
  it is an (Or ...)."
  [sig types]
  (let [ps (vec (take-while #(not= '-> %) sig))
        p (or (first (filter #(some types (members %)) ps)) (first ps))]
    (first (filter #(or (contains? types %) (symbol? %)) (members p)))))

(defn- show
  "x as text, a quoted name written 'name, as a spec writes it."
  [x]
  (pr-str (walk/postwalk #(if (and (seq? %) (= 'quote (first %)) (symbol? (second %)))
                            (symbol (str "'" (second %)))
                            %)
                         x)))

(defn- step-option-forms
  "[forms tested todo]: the step forms (when, changes, by) that say what
  the ann's options said, the graph's :tested entry its :tested makes,
  and why it cannot, if it cannot.  step names the step, as the forms
  do."
  [step state f opts]
  (let [{guard :when else :else changes :changes by :by cases :cases tested :tested} opts
        fm (fn [& xs] (str "(" (str/join " " xs) ")"))
        p show
        tmap (fn [kvs] (str "{" (str/join ", " (for [[k v] kvs] (str (p k) " " (p v)))) "}"))]
    (if (and cases (not (apply distinct? (map :to cases))))
      [nil nil (str "(ann " f " ...): two cases land in one target; a step's `when` gives one guard per"
                    " target, so write the cases by hand")]
      [(vec (concat
              (cond
                cases [(fm "when" (p step) (tmap (for [c cases] [(:to c) (:when c)])))]
                guard [(apply fm "when" (p step) (p guard) (if (some? else) [":else" (p else)] []))])
              (cond
                (and cases (some :changes cases)) [(fm "changes" (p step) (tmap (for [c cases :when (:changes c)] [(:to c) (:changes c)])))]
                changes [(fm "changes" (p step) (p changes))])
              (cond
                (and cases (some :by cases)) [(fm "by" (p step) (tmap (for [c cases :when (:by c)] [(:to c) (:by c)])))]
                by [(fm "by" (p step) (p by))])))
       (when tested [[state f] tested])
       nil])))

(defn- convert-ann
  "[text tested todo]: ann form f, whose options map has step options,
  as the ann without them and the step forms after it.  several? says
  the file has more than one ann of the fn, so the step is named
  [State f]."
  [[_ f sig opts] types several?]
  (let [state (state-type sig types)
        step (if several? [state f] f)
        [forms tested todo] (step-option-forms step state f (select-keys opts step-keys))
        rest-opts (apply dissoc opts step-keys)]
    (if todo
      [nil nil todo]
      [(str/join "\n" (cons (str "(ann " f " " (show sig) (when (seq rest-opts) (str " " (pr-str rest-opts))) ")")
                            forms))
       tested nil])))

(defn- with-tested
  "Graph rules map m with the :tested entries ts merged in."
  [m ts]
  (if (seq ts) (update m :tested #(merge (or % {}) (into {} ts))) m))

(defn- refer-vector
  "s with the writ.spec :refer vector following the forms used."
  [s used]
  (if-let [[m pre names] (re-find #"(\[writ\.spec\s+:refer\s+\[)([^\]]*)" s)]
    (let [old (str/split (str/trim names) #"\s+")
          kept (remove #{"machine" "flow" "invariant"} old)
          order ["graph" "never" "before" "at" "calls" "when" "changes" "by"]
          added (filter (set (map name used)) (remove (set kept) order))]
      (str/replace-first s m (str pre (str/join " " (concat kept added)))))
    s))

(defn- step-ann? [f]
  (and (= 'ann (head f)) (= 4 (count f)) (map? (nth f 3)) (some step-keys (keys (nth f 3)))))

(defn migrate
  "[text todos]: spec text s rewritten, and what it could not rewrite."
  [s0]
  (let [s (migrate-graph s0)
        spans (form-spans s)
        forms (mapv (fn [[a b]] [a b (read-string (subs s a b))]) spans)
        fs (map #(nth % 2) forms)
        ns-name (second (first (filter #(= 'ns (head %)) fs)))
        default (default-graph-name fs ns-name)
        ;; in a behaviour spec (graph f {..}) is a graph of one step
        behaviour? (some #(and (= 'spec (head %)) (map? (last %)) (some (last %) [:in :out])) fs)
        types (declared-types fs)
        anns-of (frequencies (for [f fs :when (= 'ann (head f))] (second f)))
        ;; each ann with step options, converted: [text tested todo]
        converted (into {} (for [[a _ f] forms :when (and (not behaviour?) (step-ann? f))]
                             [a (convert-ann f types (< 1 (get anns-of (second f) 0)))]))
        tested (vec (keep second (vals converted)))
        type-graph? (fn [f] (and (= 'graph (head f))
                                 (or (and (= 2 (count f)) (map? (second f)) (not (:step (second f))))
                                     (and (= 3 (count f)) (symbol? (second f)) (map? (nth f 2))))))
        tested-home (when (seq tested)
                      (if-let [[a] (first (filter #(type-graph? (nth % 2)) forms))]
                        a
                        (apply max (keys converted))))
        todos (atom [])
        used (atom #{})
        edit (fn [[a b f]]
               (cond
                 (contains? converted a)
                 (let [[t _ todo] (get converted a)]
                   (if todo
                     (do (swap! todos conj todo)
                         [a b (str ";; TODO(migrate): " todo "\n" (subs s a b))])
                     (do (swap! used into (for [w ["when" "changes" "by"] :when (str/includes? t (str "\n(" w " "))]
                                            (symbol w)))
                         [a b (cond-> t
                                (and (= a tested-home) (not (type-graph? f)))
                                (str "\n(graph " (map-text (with-tested {} tested) 7) ")"))])))

                 (and (not behaviour?) (= a tested-home) (= 2 (count f)) (type-graph? f))
                 [a b (str "(graph " (map-text (vec (with-tested (second f) tested)) 7) ")")]

                 :else
                 (case (head f)
                   graph (when (and (not behaviour?) (= 3 (count f)) (symbol? (second f)) (map? (nth f 2)))
                           (let [f (if (= a tested-home) (update f 2 with-tested tested) f)]
                             (swap! used into (cond-> ['graph]
                                                (seq (:never (nth f 2))) (conj 'never)
                                                (seq (:before (nth f 2))) (conj 'before)))
                             [a b (convert-rules f default)]))
                   machine (do (swap! used into (cond-> ['graph]
                                                  (seq (:never (nth f 2))) (conj 'never)
                                                  (seq (:before (nth f 2))) (conj 'before)))
                               [a b (convert-machine f)])
                   invariant (let [[t todo] (convert-invariant f types)]
                               (if t
                                 (do (swap! used conj 'at) [a b t])
                                 (do (swap! todos conj todo)
                                     [a b (str ";; TODO(migrate): " todo "\n"
                                               (str/join "\n" (map #(str ";; " %) (str/split-lines (subs s a b)))))])))
                   flow (do (swap! used conj 'calls)
                            [a b (str "(calls" (subs s (+ a (count "(flow")) b))])
                   nil)))
        edits (sort-by first > (keep edit forms))
        _ (when (and (seq tested) (not-any? #(type-graph? (nth % 2)) forms)) (swap! used conj 'graph))
        t (reduce (fn [s [a b t]] (str (subs s 0 a) t (subs s b))) s edits)]
    [(if (seq edits) (refer-vector t @used) t) @todos]))

(defn -main [& paths]
  (doseq [p paths]
    (try
      (let [s (slurp p), [t todos] (migrate s)]
        (when (not= s t) (spit p t) (println "migrated" p))
        (doseq [todo todos] (println (str p ": TODO " todo))))
      (catch Throwable e
        (println "SKIPPED" p "--" (ex-message e))))))

(when (seq *command-line-args*)
  (apply -main *command-line-args*))
