(ns writ.spec.step-callers
  "Code anywhere in the project that drives a spec's steps or updates its vars, read from
  source (writ-c7d.42).

  A proof that rests on the routing (an :entry's, a driver found by name, or the graph
  itself where the environment drives the spec) says nothing of code that calls the steps
  in an order of its own, or changes the vars between them.  The target's own fns are read
  where the routing is found; this reads the rest of the project.

  Where it looks.  Every .clj and .cljc file under the project's source paths: the :paths
  of the deps.edn in the working directory, and the source root the target was found in,
  so a target under test/ is read with its neighbours.  A test alias's :extra-paths are
  not read unless the target lives under one: tests call steps one at a time by design, and
  a project's tests are not code that runs in it.  writ's own source root (the one holding
  writ.run, the executor that is the sanctioned driver of a graph) is left out, as are:

    the forms of writ.spec (`spec`, `graph`, `on`, the laws ..) in a namespace that
      defines a spec with them: they describe the code, and writ runs them.  The rest of
      such a namespace, a defn calling a step, say, is read as any code is, and a
      namespace that requires writ.spec but defines no spec is read whole;
    test namespaces outside the project's :paths: one requiring clojure.test, or whose
      name has a segment `test` or ending in `-test`.  Under :paths such a namespace is
      code of the project, and is read.

  How.  Each file is read, never loaded: with *read-eval* off, reader conditionals for
  :clj, unknown tags as tagged literals and ::alias/k through a resolver that invents the
  alias's namespace.  A file is read only if its text names the namespace of a step or var
  (its last segment, as a prefix list or alias would): code that never names it can reach
  it only by a name built from pieces, which is left out.  Each top-level form is owned by
  the var it defines (or, for any other form, by the namespace's load, `<load>`) and every
  symbol in it, quoted ones included, is read through the namespace's aliases, refers and
  :refer :all/:use, so a call, a fn passed as a value, #'t/f and (resolve 't/f) all count.
  A string \"t/f\" counts too.

  What makes a verdict unproved.  A fn that reaches a step and is not the spec's driver or
  reached from it; where the spec has a driver, a fn of the target itself that calls a
  step and that neither the driver nor the steps reach (read from the target's call graph,
  writ.spec.calls; with no driver, writ.spec.event-basis reads the target); a fn that names a declared var other than to deref it; a fn that
  resolves a name at run time (resolve, ns-resolve, requiring-resolve, find-var, intern,
  ns-publics, ns-interns, ns-map, eval, load-string, load-file, load) with an argument that
  is not a quoted symbol, in a form that names the target; a file that names the target and
  cannot be read."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.calls :as calls]
            [writ.spec.surface :refer [source-url]]))

;; --- where to look --------------------------------------------------------------------------

(defn- canonical [f] (.getCanonicalPath (io/file f)))

(defn- ns-path
  "The path, under a source root, of namespace n's file, without its extension."
  [n]
  (-> (name n) (str/replace "-" "_") (str/replace "." "/")))

(defn root-of
  "The source root namespace n's file was found under, or nil."
  [n]
  (try
    (let [p (canonical (io/file (source-url n)))
          rel (ns-path n)
          i (str/last-index-of p (str "/" rel "."))]
      (when i (subs p 0 i)))
    (catch Throwable _ nil)))

(defn project-paths
  "The :paths of the deps.edn in the working directory, as canonical paths of directories
  that exist."
  []
  (try
    (let [dir (System/getProperty "user.dir")
          f (io/file dir "deps.edn")]
      (when (.exists f)
        (for [p (:paths (read-string (slurp f)))
              :when (string? p)
              :let [d (io/file dir p)]
              :when (.isDirectory d)]
          (canonical d))))
    (catch Throwable _ nil)))

(defn roots
  "The source roots read for target's callers: the project's :paths and target's own root,
  less writ's own."
  [target]
  (let [writ-root (root-of 'writ.run)]
    (vec (remove #(= % writ-root) (distinct (keep identity (concat (project-paths) [(root-of target)])))))))

(defn- source-files [rts]
  (distinct (for [r rts
                  f (file-seq (io/file r))
                  :let [p (.getPath f)]
                  :when (and (.isFile f) (or (str/ends-with? p ".clj") (str/ends-with? p ".cljc")))]
              (canonical f))))

;; --- reading a file -------------------------------------------------------------------------

(def ^:private cache (atom {}))

(defn- cached
  "f of path, kept while the file's modification time stays the same."
  [k path f]
  (let [t (.lastModified (io/file path))
        hit (get-in @cache [k path])]
    (if (and hit (= t (first hit)))
      (second hit)
      (let [v (f)]
        (swap! cache assoc-in [k path] [t v])
        v))))

(defn- text-of [path] (cached :text path #(slurp path)))

(def ^:private resolver
  (reify clojure.lang.LispReader$Resolver
    (currentNS [_] 'writ.step-callers.reading)
    (resolveClass [_ s] s)
    (resolveAlias [_ s] (symbol (str "writ.step-callers.alias." s)))
    (resolveVar [_ s] s)))

(defn- read-all
  "Every top-level form of the file at path, read without loading or evaluating anything."
  [path]
  (with-open [r (java.io.PushbackReader. (io/reader path))]
    (binding [*read-eval* false
              *reader-resolver* resolver
              *default-data-reader-fn* tagged-literal]
      (loop [forms []]
        (let [f (read {:eof ::eof :read-cond :allow :features #{:clj}} r)]
          (if (= ::eof f) forms (recur (conj forms f))))))))

(defn- lib-specs
  "[lib opts] for each lib a :require or :use clause names, prefix lists expanded."
  [clause]
  (letfn [(one [prefix spec]
            (cond
              (symbol? spec) [[(if prefix (symbol (str prefix "." spec)) spec) {}]]
              (and (sequential? spec) (symbol? (first spec)))
              (let [lib (if prefix (symbol (str prefix "." (first spec))) (first spec))
                    tail (rest spec)]
                (if (and (seq tail) (or (sequential? (first tail)) (symbol? (first tail))))
                  (mapcat #(one lib %) tail)
                  [[lib (apply hash-map (take (* 2 (quot (count tail) 2)) tail))]]))
              :else []))]
    (mapcat #(one nil %) (rest clause))))

(defn- referred
  "[[name lib/name] ..] of the names rs, of lib."
  [lib rs]
  (map (fn [r] [r (symbol (name lib) (name r))]) rs))

(defn- add-lib
  "acc with lib, required with options o by a clause headed kind (:require or :use)."
  [kind acc [lib o]]
  (let [use? (= :use kind)]
    (cond-> (update acc :requires conj lib)
      (symbol? (:as o)) (assoc-in [:aliases (:as o)] lib)
      (symbol? (:as-alias o)) (assoc-in [:aliases (:as-alias o)] lib)
      (sequential? (:refer o)) (update :refers into (referred lib (:refer o)))
      (and use? (sequential? (:only o))) (update :refers into (referred lib (:only o)))
      (or (= :all (:refer o)) (and use? (not (:only o)))) (update :all conj lib))))

(defn- ns-refs
  "What ns form nsf brings in: {:requires #{lib} :aliases {alias lib} :refers {name lib/name}
  :all #{lib}}, a :use or :refer :all bringing in all of a lib's names."
  [nsf]
  (reduce (fn [acc clause]
            (if (and (seq? clause) (#{:require :use} (first clause)))
              (reduce (partial add-lib (first clause)) acc (lib-specs clause))
              acc))
          {:requires #{} :aliases {} :refers {} :all #{}}
          (rest nsf)))

(def ^:private dynamic-fns
  #{"resolve" "ns-resolve" "requiring-resolve" "find-var" "intern" "ns-publics" "ns-interns"
    "ns-map" "eval" "load-string" "load-file" "load"})

(defn- quoted-sym? [x] (and (seq? x) (= 'quote (first x)) (symbol? (second x))))

(defn- names-in
  "The qualified names symbol s may be, read in namespace n with refs."
  [n {:keys [aliases refers all]} s]
  (if-let [q (namespace s)]
    (let [lib (get aliases (symbol q) (symbol q))]
      [(symbol (name lib) (name s))])
    (if-let [r (get refers s)]
      [r]
      (cons (symbol (str n) (name s)) (map #(symbol (name %) (name s)) all)))))

(defn- string-name
  "The qualified symbol a string \"ns/f\" names, or nil."
  [x]
  (when-let [[_ a b] (re-matches #"([\w.*+!?<>=-]+)/([\w*+!?<>=-]+)" x)]
    (symbol a b)))

(defn- core-call?
  "Is x a call of clojure.core's fn named by one of names?"
  [names x]
  (let [h (first x)]
    (and (symbol? h) (contains? names (name h)) (contains? #{nil "clojure.core"} (namespace h)))))

(defn- deref-of
  "The symbol x derefs, (deref s) or @s, or nil."
  [x]
  (when (and (core-call? #{"deref"} x) (= 2 (count x)) (symbol? (second x)))
    (second x)))

(defn- dynamic?
  "Does x resolve a name at run time from anything but a quoted symbol?"
  [x]
  (and (core-call? dynamic-fns x)
       (not-every? #(or (quoted-sym? %) (keyword? %)) (rest x))))

(defn- form-facts
  "{:refs #{[qsym how]} :mentions #{string} :dynamic [form]} of top-level form f of
  namespace n: each name it uses, :read where it is only deref'd; the namespaces and
  strings it names; its run-time resolutions of a name that is not a quoted symbol."
  [n refs f]
  (let [acc (volatile! {:refs #{} :mentions #{} :dynamic []})
        add (fn [k v] (vswap! acc update k conj v))]
    (letfn [(sym [s how]
              (when-let [q (namespace s)] (add :mentions (str (get (:aliases refs) (symbol q) q))))
              (doseq [x (names-in n refs s)] (add :refs [x how])))
            (text [x]
              (add :mentions x)
              (when-let [q (string-name x)] (add :refs [q :use])))
            (walk [x]
              (cond
                (symbol? x) (sym x :use)
                (string? x) (text x)
                (and (seq? x) (deref-of x)) (sym (deref-of x) :read)
                (map? x) (run! walk (mapcat identity x))
                (coll? x) (do (when (and (seq? x) (dynamic? x)) (add :dynamic x))
                              (run! walk x))))]
      (walk f)
      @acc)))

(def ^:private def-heads
  '#{def defn defn- defmacro defonce defmulti defmethod defprotocol defrecord deftype definline})

(defn- owner
  "The var top-level form f of namespace n defines, else n's load."
  [n f]
  (if (and (seq? f) (symbol? (first f)) (contains? def-heads (symbol (name (first f))))
           (symbol? (second f)))
    (symbol (str n) (name (second f)))
    (symbol (str n) "<load>")))

(defn- test-ns? [n {:keys [requires]}]
  (boolean (or (contains? requires 'clojure.test)
               (some #(or (= "test" %) (str/ends-with? % "-test")) (str/split (str n) #"\.")))))

(defn- spec-names
  "The public names of writ.spec, its forms; a few by name when it is not loaded."
  []
  (if-let [n (find-ns 'writ.spec)]
    (set (map name (keys (ns-publics n))))
    #{"spec" "graph" "on" "invariant" "ann" "vars" "law" "step" "outcomes" "temporal"}))

(defn- spec-form?
  "Is top-level form f, of a namespace with refs, a form of writ.spec's?"
  [{:keys [aliases refers all]} names f]
  (let [h (when (seq? f) (first f))]
    (boolean
      (and (symbol? h)
           (if-let [q (namespace h)]
             (and (= 'writ.spec (get aliases (symbol q) (symbol q))) (contains? names (name h)))
             (or (= 'writ.spec (some-> (get refers h) namespace symbol))
                 (and (contains? all 'writ.spec) (contains? names (name h)))))))))

(defn- defines-spec?
  "Does a namespace with refs define a spec: has it a top-level writ.spec/spec form?"
  [refs forms]
  (boolean (some #(spec-form? refs #{"spec"} %) forms)))

(defn- analyse
  "{:ns n :test? bool :owners {owner facts}} of the file at path; facts merged over each
  owner's forms, writ.spec's forms left out where it defines a spec.  Throws when the file
  cannot be read."
  [path]
  (cached :facts path
          (fn []
            (let [forms (read-all path)
                  nsf (first (filter #(and (seq? %) (= 'ns (first %))) forms))
                  n (if (symbol? (second nsf)) (second nsf) 'user)
                  refs (ns-refs nsf)
                  spec? (defines-spec? refs forms)
                  names (spec-names)]
              {:ns n
               :test? (test-ns? n refs)
               :owners (reduce (fn [m f]
                                 (if (or (identical? f nsf) (and (seq? f) (= 'comment (first f)))
                                         (and spec? (spec-form? refs names f)))
                                   m
                                   (update m (owner n f) #(merge-with into (or % {:refs #{} :mentions #{} :dynamic []})
                                                                      (form-facts n refs f)))))
                               {} forms)}))))

;; --- the callers of a spec ------------------------------------------------------------------

(defn step-syms
  "The qualified fns that do e's steps: each step's fn of the target, or the fns a `step`
  form maps it to."
  [e]
  (let [t (:target e)
        maps (bgraph/step-maps e)
        q (fn [f] (if (namespace f) f (symbol (str t) (name f))))]
    (set (for [s (bgraph/step-fns e)
               f (or (seq (get maps s)) [s])
               :when (symbol? f)]
           (q f)))))

(defn- reach
  "The qualified fns reachable from roots in graph g."
  [g rts]
  (loop [todo (vec rts) seen #{}]
    (if-let [f (peek todo)]
      (if (contains? seen f)
        (recur (pop todo) seen)
        (recur (into (pop todo) (get g f)) (conj seen f)))
      seen)))

(defn- target-graph
  "The target's call graph, every fn qualified; {} when its source cannot be read."
  [t]
  (try (into {} (for [[f cs] (calls/call-graph t)]
                  [(symbol (str t) (name f))
                   (set (map #(if (namespace %) % (symbol (str t) (name %))) cs))]))
       (catch Throwable _ {})))

(defn- second-drivers
  "{f {:steps #{step}}} of each fn of the target's call graph tg, not in ok (the driver,
  the steps and what they reach), that calls a step: a driver of the target's own the
  routing does not read."
  [tg ok steps]
  (into {} (for [[f cs] tg
                 :when (not (contains? ok f))
                 :let [st (set (filter steps cs))]
                 :when (seq st)]
             [f {:steps st}])))

(defn- named-files
  "The analysed source files under target t's roots whose text names one of libs: each
  analyse's map with :path, or {:path :unread why} for one that cannot be read."
  [t libs]
  (let [segs (set (mapcat (fn [l] (let [s (last (str/split (str l) #"\."))] [s (str/replace s "-" "_")])) libs))
        names? (fn [p] (let [tx (try (text-of p) (catch Throwable _ ""))] (some #(str/includes? tx %) segs)))]
    (for [p (source-files (roots t)) :when (names? p)]
      (try (assoc (analyse p) :path p)
           (catch Throwable x {:path p :unread (or (ex-message x) (str x))})))))

(defn- caller-facts
  "What owner facts {:refs :mentions :dynamic} does to steps and vars: {:steps :vars
  :dynamic}, empty when nothing; a run-time resolution counts in a form naming one of
  lib-strs."
  [{:keys [refs mentions dynamic]} steps vars lib-strs]
  (let [st (set (for [[r] refs :when (contains? steps r)] r))
        vs (set (for [[r how] refs :when (and (= :use how) (contains? vars r))] r))
        names? (some (fn [m] (some #(str/includes? m %) lib-strs)) mentions)]
    (cond-> {}
      (seq st) (assoc :steps st)
      (seq vs) (assoc :vars vs)
      (and (seq dynamic) names?) (assoc :dynamic (first dynamic)))))

(defn find-callers
  "Code outside e's target, in the project's sources, that drives e's steps or touches its
  vars: {caller {:steps #{step} :vars #{var} :dynamic form}} with {:unread {path why}} for
  a file naming the target that cannot be read.  driver, a fn of the target (the :entry or
  the routing's), and what it reaches are the sanctioned drivers.  {} when none.  The
  spec's namespace is read as any other: its writ.spec forms are left out, its other code
  is not."
  [e _spec-ns driver]
  (let [t (:target e)
        steps (step-syms e)
        vars (set (bvars/qualified e))
        libs (conj (set (map #(symbol (namespace %)) (into steps vars))) t)
        files (named-files t libs)
        unread (into {} (for [{:keys [path unread]} files :when unread] [path unread]))
        src (project-paths)
        in-src? (fn [p] (some #(str/starts-with? p (str % "/")) src))
        owners (for [{:keys [owners] :as f} files
                     :when (not (or (:unread f) (= t (:ns f)) (and (:test? f) (not (in-src? (:path f))))))
                     o owners]
                 o)
        tg (target-graph t)
        g (into tg (for [[o {:keys [refs]}] owners] [o (set (map first refs))]))
        ok (if driver (reach g (cons (symbol (str t) (name driver)) steps)) #{})
        found (into (if driver (second-drivers tg ok steps) {})
                    (for [[o facts] owners
                          :when (not (contains? ok o))
                          :let [f (caller-facts facts steps vars (set (map str libs)))]
                          :when (seq f)]
                      [o f]))]
    (cond-> found (seq unread) (assoc :unread unread))))

(defn- shown [syms t]
  (str/join ", " (map #(str "`" (if (= (namespace %) (str t)) (name %) %) "`") (sort-by str syms))))

(defn- steps-line [e driver o steps]
  (let [t (:target e)]
    (str "`" o "` calls the step" (when (< 1 (count steps)) "s") " " (shown steps t) " of `" t "`"
         (when-not (= (namespace o) (str t)) " from outside it")
         ", "
         (if driver
           (str "a second driver the spec's " (if (:entry e) ":entry" "driver") " `" driver
                "` does not reach, a routing the spec does not describe")
           "a driver the spec names no :entry for, so its routing is not checked"))))

(defn- caller-lines
  "What the report says of caller o, by its find-callers facts."
  [e driver o {:keys [steps vars dynamic]}]
  (let [t (:target e)]
    (cond-> []
      steps (conj (steps-line e driver o steps))
      vars (conj (str "`" o "` updates the var" (when (< 1 (count vars)) "s") " " (shown vars t)
                      " of `" t "` outside the steps, a change of the vars the graph has no transition for"))
      dynamic (conj (str "`" o "` resolves a name at run time (" (pr-str (first dynamic))
                         ") in code that names `" t "`, which writ cannot read to see that it calls no step")))))

(defn reasons
  "Why a proof resting on e's routing says nothing of the code, by find-callers: one line
  per caller, and per file writ cannot read.  driver is the fn of the target that routes
  e's graph (its :entry, or the driver writ found by name), nil when none does."
  [e spec-ns driver]
  (let [t (:target e)]
    (try
      (let [found (find-callers e spec-ns driver)]
        (concat
          (mapcat (fn [[o facts]] (caller-lines e driver o facts)) (sort-by (comp str key) (dissoc found :unread)))
          (for [[p why] (sort (:unread found))]
            (str "writ cannot read " p ", which names `" t "`, to see that it calls no step: " why))))
      (catch Throwable x
        [(str "writ cannot read the project's sources to see that nothing outside `" t
              "` drives its steps: " (ex-message x))]))))
