(ns migrate-graph
  "Rewrite a spec's (graph name {:states .. :edges ..}) as ann steps and a
  graph of rules only.

    jolt bin/migrate_graph.clj path/to/x_spec.clj ...

  Each edge becomes an (ann f [...] {opts}) of its fn, from the state's
  type; the fn's old ann goes, its :requires, :ensures and :decreases
  kept on the first new one.  Rules keep their meaning, with states named
  by type.  Text outside the graph and the replaced anns is left as it
  is.  A file it cannot rewrite is named, with the reason, and left
  alone."
  (:require [clojure.string :as str]))

(defn- form-spans
  "[start end] of each top-level form in text s."
  [s]
  (let [n (count s)]
    (loop [i 0, depth 0, start nil, out []]
      (if (>= i n)
        out
        (let [c (nth s i)]
          (cond
            (= c \;) (recur (or (some-> (str/index-of s "\n" i) inc) n) depth start out)
            (= c \") (let [j (loop [j (inc i)]
                               (cond (>= j n) n
                                     (= (nth s j) \\) (recur (+ j 2))
                                     (= (nth s j) \") (inc j)
                                     :else (recur (inc j))))]
                       (recur j depth (if (zero? depth) (or start i) start) out))
            (= c \\) (recur (+ i 2) depth (if (zero? depth) (or start i) start) out)
            (contains? #{\( \[ \{} c) (recur (inc i) (inc depth) (if (zero? depth) i start) out)
            (contains? #{\) \] \}} c) (let [d (dec depth)]
                                        (if (zero? d)
                                          (recur (inc i) d nil (conj out [start (inc i)]))
                                          (recur (inc i) d start out)))
            :else (recur (inc i) depth start out)))))))

(defn- head [f] (when (seq? f) (first f)))

(defn- type-str [t] (pr-str t))

(defn- or-of [ts]
  (let [ts (distinct ts)] (if (= 1 (count ts)) (first ts) (apply list 'Or ts))))

(defn- state-name
  "The state writ now names type t by, as writ.spec/state-name."
  [t]
  (let [kebab #(str/lower-case (str/replace % #"([a-z0-9])([A-Z])" "$1-$2"))]
    (keyword (if (symbol? t)
               (kebab (name t))
               (str/join "-" (keep #(cond (symbol? %) (kebab (name %)) (keyword? %) (name %))
                                   (tree-seq coll? seq t)))))))

(def ^:private builtin
  "Type names writ gives, which an alias may not take."
  '#{Nat Bool Unit Int String Char Float Double Keyword Symbol Any Any! Float! Double!
     List Vec Set Map Tuple Opt Or Index})

(defn- camel [k] (symbol (str/join (map str/capitalize (str/split (name k) #"-")))))

(defn- convert-graph
  "The ann steps and the rules graph for an old graph form, as
  {:steps {f [[params ret opts] ...]} :rules [nm rules] :aliases [[Name T]]}.
  A state whose type would now go by another name gets an alias of its
  old name, so its laws keep theirs; declared is the names the file
  already declares, which an alias may not take."
  [[_ nm m] declared]
  (let [aliases (into {} (for [[k t] (:states m)
                               :let [a (camel k)]
                               :when (and (not= k (state-name t)) (not (contains? declared a))
                                          (not (contains? builtin a)))]
                           [k a]))
        states (merge (:states m) aliases)
        ty #(or (get states %) (throw (ex-info (str "names no state " %) {})))
        steps (atom {})]
    (doseq [[from es] (:edges m)
            [k tos] es
            :let [[f & args] k]]
      (when (some #(and (seq? %) (= 'quote (first %))) args)
        (throw (ex-info (str "the edge " (pr-str k) " passes a spec value; write its ann by hand") {})))
      (when-not (contains? #{'first 'second 'last} f)
        (let [params (if (some #{'_} args)
                       (mapv #(if (= '_ %) (ty from) %) args)
                       (into [(ty from)] args))
              [ret opts]
              (cond
                (set? tos) [(or-of (map ty (sort-by str tos))) {}]
                (vector? tos) [(or-of (map ty (sort-by str (mapcat :to tos))))
                               {:cases (mapv (fn [c] (assoc (select-keys c [:when :changes :by]) :to (or-of (map ty (sort-by str (:to c)))))) tos)}]
                (map? tos) [(or-of (map ty (sort-by str (:to tos))))
                            (cond-> (select-keys tos [:when :changes :by])
                              (and (contains? tos :else) (not= :keep (:else tos))) (assoc :else (ty (:else tos))))])]
          (swap! steps update f (fnil conj []) [params ret opts]))))
    (let [pair (fn [[a b]] [(ty a) (ty b)])
          tested (:tested m)
          step-tested (into {} (for [[k why] tested :when (vector? k)] [k why]))
          rules (cond-> (select-keys m [:runs :depth :actors :model])
                  (contains? m :start) (assoc :start (let [s (:start m)] (if (vector? s) [(ty (first s)) (second s)] (ty s))))
                  (contains? m :final) (assoc :final (mapv ty (:final m)))
                  (contains? m :never) (assoc :never (mapv pair (:never m)))
                  (contains? m :before) (assoc :before (mapv pair (:before m)))
                  (contains? m :witnesses) (assoc :witnesses (into {} (for [[k v] (:witnesses m)] [(pair k) v])))
                  (seq (remove vector? (keys tested)))
                  (assoc :tested (into {} (for [[k why] tested :when (not (vector? k))] [(ty k) why]))))]
      ;; a step let off proof by [state f] goes on its ann
      (doseq [[[st f] why] step-tested]
        (swap! steps update f (fn [cls] (mapv (fn [[ps r o]] (if (= (ty st) (first ps)) [ps r (assoc o :tested why)] [ps r o])) cls))))
      {:steps @steps :rules [nm rules]
       :aliases (vec (for [[k a] (sort-by key aliases)] [a (get (:states m) k)]))})))

(defn- ann-text [f [params ret opts]]
  (str "(ann " f " [" (str/join " " (map type-str params)) (when (seq params) " ") "-> " (type-str ret) "]"
       (when (seq opts)
         (str "\n  {" (str/join "\n   " (for [[k v] (sort-by (comp str key) opts)] (str k " " (pr-str v)))) "}"))
       ")"))

(defn- rules-text [[nm rules]]
  (if (seq rules)
    (str "(graph " nm "\n  {"
         (str/join "\n   " (for [[k v] (sort-by (comp str key) rules)] (str k " " (pr-str v))))
         "})")
    (str "(graph " nm " {})")))

(defn- refer-refine
  "s with refine among what it refers from writ.spec."
  [s]
  (let [[m pre names] (re-find #"(\[writ\.spec\s+:refer\s+\[)([^\]]*)" s)]
    (if (and m (not (re-find #"(^|\s)refine(\s|$)" names)))
      (str/replace-first s m (str pre names " refine"))
      s)))

(defn migrate
  "The text of spec s rewritten, or s when it has no old graph."
  [s]
  (let [spans (form-spans s)
        forms (mapv (fn [[a b]] [a b (read-string (subs s a b))]) spans)
        g (first (filter #(and (= 'graph (head (nth % 2))) (map? (nth (nth % 2) 2 nil))
                               (contains? (nth (nth % 2) 2) :edges))
                         forms))]
    (if-not g
      s
      (let [declared (set (for [[_ _ f] forms
                                :when (contains? '#{refine brand data} (head f))]
                            (second f)))
            {:keys [steps rules aliases]} (convert-graph (nth g 2) declared)
            anns (filter #(and (= 'ann (head (nth % 2))) (contains? steps (second (nth % 2)))) forms)
            old-opts (into {} (for [[_ _ f] anns :when (map? (nth f 3 nil))]
                                [(second f) (select-keys (nth f 3) [:requires :ensures :decreases])]))
            text-of (fn [f] (str/join "\n\n" (map-indexed (fn [i cl] (ann-text f (if (zero? i) (update cl 2 merge (get old-opts f)) cl)))
                                                          (get steps f))))
            placed (set (map #(second (nth % 2)) anns))
            ;; steps of fns with no old ann go where the graph was
            orphans (remove placed (sort (keys steps)))
            ;; aliases go where the graph was, after the types they name
            alias-text (str/join "\n" (for [[a t] aliases] (str "(refine " a " " (pr-str t) ")")))
            graph-text (str/join "\n\n" (remove str/blank? (concat [alias-text] (map text-of orphans) [(rules-text rules)])))
            edits (sort-by first >
                           (concat [[(first g) (second g) graph-text]]
                                   (for [[a b f] anns] [a b (text-of (second f))])))]
        (cond->> (reduce (fn [s [a b t]]
                  (if (str/blank? t)
                    ;; drop the form and the blank line after it
                    (let [b (loop [b b] (if (and (< b (count s)) (= \newline (nth s b))) (recur (inc b)) b))]
                      (str (subs s 0 a) (subs s b)))
                    (str (subs s 0 a) t (subs s b))))
                s edits)
          (seq aliases) refer-refine)))))

(defn -main [& paths]
  (doseq [p paths]
    (try
      (let [s (slurp p), t (migrate s)]
        (when (not= s t) (spit p t) (println "migrated" p)))
      (catch Throwable e
        (println "SKIPPED" p "--" (ex-message e))))))

(apply -main *command-line-args*)
