(ns writ.spec.prove
  "Proving laws: the proof cache, the state a spec's laws are proved in,
  and the passes that prove them."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.walk :as walk]
            [clojure.string :as str]
            [writ.arity :as arity]
            [writ.book :as book]
            [writ.hash :as hash]
            [writ.loop :as loop]
            [writ.prove :as prover]
            [writ.prove.symbolic :as sym]
            [writ.proposition :as proposition]
            [writ.reuse :as reuse]
            [clojure.test.check.generators :as gen]
            [writ.spec.surface :refer [*unprobed* fail! registry source-url]]
            [writ.spec.prop :refer [conforms? ctor-refines desugar head? plain refine-pred]]
            [writ.spec.gen :refer [par-map type->gen]]
            [writ.spec.laws :refer [holds law-atoms leading-foralls proof-own test-law]]
            [writ.spec.static :refer [erase erase-keeping-choices ns-names]]
            [writ.spec.graph :refer [graph-edges guard]]
            [writ.spec.fit :refer [assumed-names lib-pairs]]))

;; Which writ made a cache. A cached verdict, a kernel status among them,
;; is only as good as the writ that reached it, so the version covers
;; every file under writ/ on each classpath root writ is loaded from: its
;; sources, and the Lean data the kernel and the meta layer read. It is
;; read again on each check, so an edit in a running REPL is seen; each
;; file's digest is kept by its path, size and mtime, so a check that
;; changed nothing only stats the files.

(def ^:private version-anchors
  "A file on each root writ is loaded from: its sources, and its data."
  ["writ/spec/prove.clj" "writ/kernel/init.ndjson.gz"])

(def ^:private version-data
  "The data files writ reads, beside its sources."
  ["writ/kernel/init.ndjson.gz" "writ/lean/init-attrs.ndjson.gz"
   "writ/lean/init-matchers.ndjson.gz" "writ/lean/init-instances.tsv.gz"])

(def ^:dynamic *writ-roots*
  "The roots the version reads in place of the classpath's, for a test."
  nil)

(defn- versioned-file? [^java.io.File f]
  (and (.isFile f)
       (let [n (.getName f)]
         (and (not (str/starts-with? n "."))
              (some #(str/ends-with? n %) [".clj" ".cljc" ".gz" ".tsv" ".ndjson" ".edn"])))))

(defn writ-roots
  "The roots writ is loaded from: a directory on the classpath holding
  writ/, the jar file a resource is in, or, for a resource that is
  neither, {:resources [name …]}, the resources to read whole."
  []
  (vec (distinct
        (for [a version-anchors
              :let [u (io/resource a)]
              :when u
              :let [s (str u)]]
          (cond (str/starts-with? s "file:")
                (io/file (subs s 5 (- (count s) (count a))))
                (str/starts-with? s "jar:file:")
                (io/file (subs s 9 (str/index-of s "!/")))
                :else
                {:resources (into version-data
                                  (sort (for [n (all-ns)
                                              :let [nm (name (ns-name n))]
                                              :when (or (= nm "writ") (str/starts-with? nm "writ."))
                                              :let [base (-> nm (str/replace "-" "_") (str/replace "." "/"))
                                                    r (some #(when (io/resource %) %) [(str base ".clj") (str base ".cljc")])]
                                              :when r]
                                          r)))})))))

(defn- bytes-of [in]
  (let [out (java.io.ByteArrayOutputStream.)]
    (with-open [in (io/input-stream in)] (io/copy in out))
    (.toByteArray out)))

(defn- digest
  "Bytes bs's length and two checksums: a key, not a seal (a bundle's
  sources are sealed by sha256)."
  [bs]
  (let [c (java.util.zip.CRC32.) a (java.util.zip.Adler32.)]
    (.update c bs) (.update a bs)
    [(count bs) (.getValue c) (.getValue a)]))

(def ^:private file-digests
  "{path [size mtime digest]}: each file's digest when last read."
  (atom {}))

(defn- file-digest [^java.io.File f]
  (let [p (.getPath f) size (.length f) mtime (.lastModified f)
        [s m d] (get @file-digests p)]
    (if (and d (= s size) (= m mtime))
      d
      (let [d (digest (bytes-of f))]
        (swap! file-digests assoc p [size mtime d])
        d))))

(defn version-files
  "[[name digest] …]: each file of roots the version covers, by its name
  under the root, sorted."
  [roots]
  (vec (sort-by first
                (mapcat (fn [root]
                          (cond (map? root)
                                (for [r (:resources root) :let [u (io/resource r)] :when u]
                                  [r (digest (bytes-of u))])
                                (.isDirectory ^java.io.File root)
                                (let [base (count (str (.getPath ^java.io.File root) "/"))]
                                  (for [f (file-seq (io/file root "writ")) :when (versioned-file? f)]
                                    [(subs (.getPath ^java.io.File f) base) (file-digest f)]))
                                :else
                                [[(.getName ^java.io.File root) (file-digest root)]]))
                        roots))))

(def ^:private last-version
  "[files version]: the version last made, and what it was made of."
  (atom nil))

(defn writ-version
  "Which writ made a cache: the sha256 of every file of roots (writ's own,
  by default) by name and digest. A cache holds it, and a key the
  contracts are kept by, so it is short."
  ([] (writ-version (or *writ-roots* (writ-roots))))
  ([roots]
   (let [files (version-files roots)
         [fs v] @last-version]
     (if (= fs files)
       v
       (let [v (hash/sha256 (hash/pr-full files))]
         (reset! last-version [files v])
         v)))))

(defn spit-whole!
  "Write text to file f whole: to a file of its own first, then renamed
  over f, so two checks writing one cache at once leave one of their
  files, never the two run together, and a reader never sees half of one.
  f's directory is made when it is not there."
  [f text]
  (let [f (io/file f)
        parent (or (.getParentFile f) (io/file "."))
        tmp (io/file parent (str (.getName f) "." (java.util.UUID/randomUUID) ".tmp"))]
    (.mkdirs parent)
    (try (spit tmp text)
         (when-not (.renameTo tmp f)
           (throw (ex-info (str "could not write " f) {})))
         (finally (when (.exists tmp) (.delete tmp))))))

(defn- cache-file
  "One file per spec and target: a spec checked against several
  implementations keeps a cache for each."
  [dir [spec-ns target]]
  (io/file dir (str spec-ns "--" target ".edn")))

(defn- traces-file
  "The traces of a cache, in a file of their own: most of its bytes, read
  for cached-success replay as well as cache misses."
  [dir [spec-ns target]]
  (io/file dir (str spec-ns "--" target ".traces.edn")))

(defn read-cache
  "The map in cache file f, when it was made by this writ, else nil."
  [f version]
  (try (when (.exists f)
         (let [c (edn/read-string (slurp f))]
           (when (= version (:version c)) c)))
       (catch Throwable _ nil)))

(defn- load-proofs
  "The proof cache for a spec and target, when it was made by this writ:
  {:laws {key result}}, or empty.  A law's key holds everything its proof
  can rest on -- the law, its hint, the lemmas it may cite, and the
  definitions it reaches, whole -- so a result is never taken for a
  different law or different code."
  [dir spec-ns version]
  {:laws (or (:laws (read-cache (cache-file dir spec-ns) version)) {})})

(defn- load-traces
  "The cached traces of a spec and target, {law trace}, or empty.  A trace
  is only a candidate: the checker replays it against the code as it is
  now."
  [dir spec-ns version]
  (or (:traces (read-cache (traces-file dir spec-ns) version)) {}))

(defn- save-proofs!
  "Keep the laws' results, and the traces when they were read or added."
  [dir spec-ns version cache traces]
  (try (.mkdirs (io/file dir))
       (spit-whole! (cache-file dir spec-ns) (hash/pr-full (assoc cache :version version)))
       (when traces
         (spit-whole! (traces-file dir spec-ns) (hash/pr-full {:version version :traces traces})))
       (catch Throwable _ nil)))

(defn- canonical-names
  "t with the names translation makes up -- loop definitions and their
  locals, numbered as they were made -- renumbered in the order they
  appear in t, so editing an earlier fn does not change a later one's."
  [t]
  (let [made? #(and (symbol? %) (re-find #"(%|\$loop)\d+$" (name %)))
        order (distinct (filter made? (tree-seq coll? seq t)))
        ren (zipmap order (map-indexed (fn [i _] (symbol (str "n%" i))) order))]
    (walk/postwalk #(if (made? %) (get ren % %) %) t)))

(defn- reach
  "The definitions law prop reaches, each once, in the order a walk from
  the prop meets them, and the plain data of the names it refers to: all
  its proof can read of the code."
  [ds prop]
  (let [syms (filter symbol? (tree-seq coll? seq prop))
        calls (fn [d] (keep #(when (and (vector? %) (contains? #{:app :dfn} (first %))) (second %))
                            (tree-seq coll? seq (:body d))))]
    (loop [todo (vec (filter #(contains? ds %) syms)), seen #{}, out []]
      (if-let [f (first todo)]
        (if (contains? seen f)
          (recur (subvec todo 1) seen out)
          (recur (into (subvec todo 1) (calls (get ds f))) (conj seen f) (conj out [f (get ds f)])))
        [(canonical-names out)
         (vec (for [x (distinct syms)
                    :when (and (namespace x) (not (contains? ds x)))
                    :let [v (try (resolve x) (catch Throwable _ nil))]
                    :when (and (var? v) (bound? v) (not (fn? @v)))]
                [x @v]))]))))

(defn- cached-contracts
  "The contracts proved for target, keyed on the same writ, code, signatures
  and data. Cached rules are never taken as evidence: their traces are
  replayed, or the contracts are proved again when a trace is absent or wrong."
  [dir target key prove]
  (let [f (when dir (io/file dir (str "contracts--" target ".edn")))
        traces (try (when (and f (.exists f))
                      (let [c (edn/read-string (slurp f))]
                        (when (= key (:key c)) (:traces c))))
                    (catch Throwable _ nil))
        result (prove {:traces traces})
        data (assoc result :key key)]
    ;; kept only when it reads back as itself
    (when f
      (try (let [text (hash/pr-full data)]
             (when (= data (edn/read-string text))
               (.mkdirs (io/file dir))
               (spit-whole! f text)))
           (catch Throwable _ nil)))
    result))

(defn- completed
  "A solver's values for bindings bs, a record it gave only the keys its
  formula reads filled from a value of the record's type.  What it fills
  is checked like the rest, by the type and by running the law."
  [ctx bs cex]
  (when cex
    (merge cex
           (into {} (for [[x t] bs
                          :let [v (get cex x)]
                          :when (and (map? v) (not (conforms? t v (:tenv ctx))))
                          :let [g (try (gen/generate (type->gen t (:tenv ctx)) 0 (hash v))
                                       (catch Throwable _ nil))]
                          :when (map? g)]
                      [x (merge g v)])))))

(defn- refuted
  "The law's failure at the counterexample the solver found, confirmed by
  running the law there; nil when there is none, running it holds, or it
  is no value of the law's types.  The prover reads a refinement inside a
  record as its base type, so its model may pick a value the refinement
  rules out, a role no user has: a law says nothing there."
  [ctx r cex]
  (when cex
    (let [[bs body] (leading-foralls (:prop r))
          vars (mapv first bs)
          cex (completed ctx bs cex)]
      (when (and (every? #(contains? cex %) vars)
                 (every? (fn [[x t]] (conforms? t (get cex x) (:tenv ctx))) bs))
        (let [res (try (holds (assoc ctx :vars vars) body cex)
                       (catch Throwable _ nil))]
          (when (= :fail (:result res))
            (-> r
                (dissoc :unproved :trials :discarded)
                (assoc :status :failed :counterexample (select-keys cex vars)
                       :detail (:detail res) :found-by :solver))))))))

(defn- refine->defn
  "A refine form read as the defn of its predicate, which it defines."
  [f]
  (if (head? f "refine")
    (let [[_ nm b pred] f
          ;; (refine Name Base), an alias, holds of every value of its base,
          ;; but for what the base itself says: a (Closed {...}) record has no
          ;; other keys, an Index keeps its records under their key, as the
          ;; refine macro's predicate says (prop/refine-pred)
          [v base pred] (if (vector? b) [(first b) (second b) pred] ['x b true])
          [_ pred] (refine-pred v base pred)]
      (list 'defn (symbol (str nm "?")) [v] pred))
    f))

(defn- spec-defns
  "A spec's forms with each refine read as the defn of its predicate, and
  each data form followed by its constructors' predicates."
  [fs]
  (let [own (set (for [f fs :when (head? f "refine")] (second f)))]
    (vec (mapcat (fn [f]
                   (if (head? f "data")
                     (cons f (for [[c pred] (ctor-refines f own)]
                               (list 'defn (symbol (str c "?")) '[x] pred)))
                     [(refine->defn f)]))
                 fs))))

(defn erase-law
  "A law for the prover: each binder of a refined type ranges over the
  base type instead, with the refinement as a hypothesis."
  [prop refs spec-ns]
  (let [[bs body] (leading-foralls prop)
        gs (vec (keep (fn [[x t]] (guard t x refs spec-ns)) bs))]
    ;; a refinement with nothing to guard, (refine Account [a {...}] true), is
    ;; still erased: the prover reads base types, a refinement's name it does not
    (reduce (fn [acc [x t]] (list 'forall [x (erase-keeping-choices t refs)] acc))
            (if (empty? gs) body (list '=> (if (next gs) (cons 'and gs) (first gs)) body))
            (reverse bs))))

(defn prover-prop
  "A law's proposition, its names qualified, as the prover is given it
  and a bundle states it: refined binders erased (erase-law) and each
  call of a multi-arity target fn sent to its arity."
  [prop refs spec-ns target arities]
  (arity/rewrite-calls arities target (erase-law prop refs spec-ns) false))

(defn- thrown? [r]
  (or (:error r) (some (fn [[_ v]] (str/starts-with? (str v) "threw:")) (:detail r))))

(def ^:private alpha= proposition/alpha=)

(defn- hint-candidates
  "Hints to try on a law over variables vs, cheapest first: induction on
  each, then with one or all of the others free in the hypothesis, each
  strategy on its own, and more fuel.  A hint's :use is kept."
  [vs hint]
  (let [keep-use #(merge (select-keys hint [:use]) %)]
    (distinct
      (map keep-use
           (concat (for [v vs] {:induct v})
                   (for [v vs, w vs :when (not= v w)] {:induct v :vary [w]})
                   (for [v vs :when (< 2 (count vs))] {:induct v :vary (vec (remove #{v} vs))})
                   [{:strategy :symbolic} {:strategy :induction} {:strategy :rewriting}]
                   [{:fuel 80000}])))))

(defn- candidate-lemma-form
  "A lemma candidate as a forall form: its goal under its hypotheses."
  [{:keys [bindings hyps goal]}]
  (list 'forall (vec (mapcat identity bindings))
        (if (seq hyps) (list '=> (if (next hyps) (cons 'and hyps) (first hyps)) goal) goal)))

(defn- stuck-lemma
  "A lemma for law r from raw, the goals its proof search got stuck on:
  the first candidate that passes its tests, is proved, and proves r,
  before spent? says the budget is gone.  prove counts each attempt."
  [r lemmas raw ctx rets prove spent?]
  (let [cands (take 8 (prover/lemma-candidates raw rets))
        named (symbol (str (:law r) "-needs"))]
    (first
      (for [c cands
            :while (not (spent?))
            :let [form (candidate-lemma-form c)
                  prop (desugar form)
                  t (test-law ctx {:name named :prop prop} {:trials 100 :seed 1 :max-size 30})]
            :when (contains? #{:tested :evaluated} (:status t))
            :when (:proved (prove {:prop prop :lemma true :law named} lemmas nil))
            :when (:proved (prove r (conj lemmas {:name named :prop prop}) nil))]
        form))))

(defn- suggest-proof
  "For a law that is tested and not proved, a hint that proves it, or a
  lemma: {:hint (hint ...)} or {:lemma (lemma ...)}, or {:none why}.  A
  lemma comes from the goals the search got stuck on; it is offered only
  once it has passed its tests, been proved itself, and proved the law.
  Nothing is added to the spec: the proof namespace stays the record."
  [r lemmas attempt** ctx rets hint
   {:keys [budget reuse-context reuse-index reuse] :or {budget 40 reuse true}}]
  (let [vs (mapv first (first (leading-foralls (:prop r))))
        tries (atom 0)
        spent? #(>= @tries budget)
        prove #(do (swap! tries inc) (attempt** %1 %2 nil %3))
        by-name (into {} (map (juxt :name identity)) lemmas)
        reuse-index (when reuse
                      (or reuse-index (when reuse-context (reuse/index lemmas reuse-context))))
        candidates (when reuse-index
                     (reuse/candidates reuse-index (:prop r)
                                       {:allowed-assumptions
                                        (set (mapcat :assumptions-used lemmas))}))
        ranked (mapv :name candidates)
        ranked-pool (vec (keep by-name ranked))
        try-hints (fn [pool]
                    (first (for [h (hint-candidates vs hint)
                                 :while (not (spent?))
                                 :let [pr (prove r pool h)]
                                 :when (:proved pr)]
                             [h pr])))
        ranked-result (when (seq ranked-pool) (try-hints ranked-pool))
        _ (when-not ranked-result (reset! tries 0))
        by-hint (or ranked-result (try-hints lemmas))]
    (if by-hint
      (let [[h pr] by-hint
            h (cond-> (dissoc h :use)
                (seq (:lemmas pr)) (assoc :use (vec (:lemmas pr))))]
        {:hint (list 'hint (:law r) h)
         :reuse-candidates (count ranked)})
      (let [raw (:stuck-raw (attempt** r lemmas nil))
            found (stuck-lemma r lemmas raw ctx rets prove spent?)]
        (if found
          {:lemma (list 'lemma (symbol (str (:law r) "-needs")) found)
           :reuse-candidates (count ranked)}
          {:none (if (spent?) (str "none found within " budget " attempts") "none found")
           :reuse-candidates (count ranked)})))))

(def ^:dynamic *using*
  "The specs being checked for a spec that uses them, to refuse a cycle."
  #{})

(defn- proof-loops
  "The laws a loop's certificates prove, by the ensures law each
  answers: {law {:proofs :replay}}."
  [opts]
  (into {}
        (for [[f proofs] (:writ.spec/loop-proofs opts)
              :when (:exit proofs)]
          [(symbol (str f ":ensures"))
           {:proofs proofs :replay (get-in opts [:writ.spec/loop-evidence f])}])))

(defn- proof-libs+refers
  "The target's dependencies, which a spec helper or a law may call
  through the spec's own aliases: [libs spec-forms refers]."
  [opts target spec-ns assumed]
  (let [libs (lib-pairs target (set (keys (:sigs assumed))))
        spec-forms (book/read-forms (source-url spec-ns))
        {:keys [aliases] :as names} (ns-names (first (filter #(head? % "ns") spec-forms)))
        ;; a spec built on: its refinements and helpers, its
        ;; target's fns named as the assumptions here name them
        used (vec (for [d (:writ.spec/uses opts)
                        :let [fs (try (book/read-forms (source-url d)) (catch Throwable _ nil))]
                        :when fs]
                    [d (spec-defns fs)
                     (assumed-names (ns-names (first (filter #(head? % "ns") fs)))
                                    (set (keys (:sigs assumed))))]))
        libs (into libs used)]
    [libs spec-forms
     (merge
       (into {} (for [[a lib] aliases
                      [n fs] libs :when (= n lib)
                      f fs :when (and (seq? f) (contains? '#{defn defn-} (first f)))]
                  [(symbol (str a) (str (second f))) (symbol (str lib) (str (second f)))]))
       (assumed-names names (set (keys (:sigs assumed)))))]))

(defn- plain-sig
  "A signature with its params and ret as plain types."
  [sig]
  {:params (mapv plain (:params sig)) :ret (plain (:ret sig))})

(defn- proof-definitions
  "The definitions the prover reads: the target's dependencies', the
  spec's, and a proof namespace's own."
  [{:keys [target spec-ns proof-ns sigs]} [libs spec-forms spec-refers]]
  (prover/definitions
    (cond-> (conj libs [spec-ns (spec-defns spec-forms) spec-refers])
      ;; a proof namespace's own defns, reading the
      ;; target's fns it refers by their plain names --
      ;; the fns of the target checked, when a stand-in
      ;; is checked in place of the spec's own
      proof-ns (conj [proof-ns (book/read-forms (source-url proof-ns))
                      (into {} (for [[k v] (ns-refers (the-ns proof-ns))
                                     :when (contains? (set [target (:target (get @registry spec-ns))])
                                                      (ns-name (:ns (meta v))))]
                                 [k (symbol (name target) (name k))]))]))
    sigs))

(defn- proof-contracts
  "What each signed fn returns, proved from its code once (or read from
  the cache), with each assumed signature taken at its word."
  [{:keys [cache-dir target sigs tenv assumed-sigs writ-version]} ds]
  (let [evidence (cached-contracts
                  cache-dir target
                  [writ-version (book/read-forms (source-url target)) sigs tenv]
                  (fn [options]
                    (prover/prove-contracts
                     (merge {:defs ds :tenv tenv :sigs sigs} options))))]
    (update evidence :rules into
            ;; an assumed signature is taken at its word
            (prover/contract-rules tenv assumed-sigs))))

(defn- proof-state
  "What the passes of prove-laws share: their inputs, the signatures and
  definitions the prover reads (each made when first needed), the proofs
  cached before, and the atoms the passes fill."
  [{:keys [opts target spec-ns tenv anns refs] :as in}]
  (let [assumed (:writ.spec/assumed opts)
        st (assoc in
                  :proof-ns (:writ.spec/proof-ns opts)
                  :loops (proof-loops opts)
                  :assumed assumed
                  :libs+refers (delay (proof-libs+refers opts target spec-ns assumed)))
        anns (into {} (map (fn [[k sig]] [k (erase sig refs)])) anns)
        assumed-sigs (into {} (for [[q sig] (:sigs assumed)]
                                [q (plain-sig (erase sig refs))]))
        st (assoc st
                  :anns anns
                  :assumed-sigs assumed-sigs
                  :sigs (into assumed-sigs
                              (for [[nm sig] anns]
                                [(symbol (str target) (str nm)) (plain-sig sig)])))
        st (assoc st :defs (delay (proof-definitions st @(:libs+refers st))))
        ;; what each signed fn returns, proved from its code once: the
        ;; laws' lemmas are instantiated only at terms of their types
        cache-dir (when-not (= false (:cache opts)) (or (:cache-dir opts) ".writ-cache"))
        ;; read once per check: what is saved is keyed by the writ that
        ;; read the cache
        version (or (:writ-version in) (when cache-dir (writ-version)))
        st (assoc st :cache-dir cache-dir :writ-version version)
        st (assoc st :contracts (delay (proof-contracts st (first @(:defs st)))))
        assumption-contracts (into {}
                                   (for [[q sig] assumed-sigs
                                         r (prover/contract-rules tenv {q sig})]
                                     [(:name r) q]))
        ;; a proof found before, from the same law, lemmas and the code it
        ;; reaches, by the same writ, is the same proof
        cached (atom (if cache-dir (load-proofs cache-dir [spec-ns target] version) {:laws {}}))
        ;; traces are read for cached-success replay and cache misses
        traces (delay (atom (if cache-dir (load-traces cache-dir [spec-ns target] version) {})))
        defs (:defs st)]
    (assoc st
           :assumption-contracts assumption-contracts
           :cached cached
           :traces traces
           :fresh (atom false)
           ;; each law's last failed search, by law-id: {:lemmas :result}
           :searched (atom {})
           :evidence (atom [])
           ;; the definitions a law or lemma reaches, by name
           :fns-of (memoize (fn [prop] (set (map first (first (reach (first @defs) prop))))))
           :init (into (vec (:writ.spec/imports opts))
                       (map (fn [{:keys [name] :as lemma}]
                              (assoc lemma :assumptions-used
                                     [(str "assume." spec-ns "/" name)]))
                            (:lemmas assumed))))))

(defn total-fns
  "The fns a law r where nothing may throw takes at their totality: those
  of lemmas proving them total, and a totality law's own fn. A bundle's
  are made again by this fn (writ.bundle), not taken at its word."
  [target r lemmas]
  (cond-> (into {} (for [{n :name} lemmas
                         :let [[_ f] (re-matches #"(.+):total" (name n))]
                         :when f]
                     [(symbol (str target) f) :proved]))
    (:totality r) (assoc (symbol (str target) (str (:fn r))) :self)))

(defn- target-requires
  "The :requires of the target's fns, by qualified name, as params and
  body. One that cannot be read is kept with no body, so a call is never
  taken to meet it."
  [target requires]
  (for [[f form] requires
        :let [q (symbol (str target) (str f))
              ok? (and (seq? form) (= 3 (count form)) (vector? (second form)))]]
    [q {:params (if ok? (vec (second form)) [])
        :body (when ok? (nth form 2))}]))

(defn- law-prover-args
  "What prover/prove-law is given to prove law r from lemmas, replaying
  replay, steered by hint or else the law's own."
  [{:keys [opts refs spec-ns sigs contracts defs tenv target libs+refers assumption-contracts
           assumed assumed-sigs ctx requires]}
   r lemmas replay hint]
  (let [[ds own] @defs
        hint (or hint (get (:writ.spec/hints opts) (:law r)))
        ;; a law's call of a multi-arity target fn is a call of the arity
        ;; its argument count names, the defn the prover has for it
        arities (arity/call-arities target (keys ds))
        by-arity #(arity/rewrite-calls arities target % false)]
    {:prop (prover-prop (:prop r) refs spec-ns target arities)
     :replay replay
     :prover (:prover opts)
     :hint hint
     :fuel (or (:fuel hint) (:fuel opts))
     :total (:total r)
     ;; a termination law, a fact of the spec's own predicates (a ranking's region),
     ;; or an obligation that holds where its transition cannot fire, is proved of no
     ;; code by design
     :allow-vacuous (or (:termination r) (:spec-fact r) (:vacuous-ok r))
     :lemma (:lemma r)
     :sigs sigs :contracts (:rules @contracts)
     :defs ds :tenv tenv
     :target target :spec-ns spec-ns :own (merge own (nth @libs+refers 2))
     :assumption-contracts assumption-contracts
     :assumption-lemmas (set (map :name (:lemmas assumed)))
     ;; a lemma's types erased as the law's are, so a
     ;; refinement in both is the same base type
     :lemmas (mapv #(update % :prop (comp by-arity erase-law) refs spec-ns) lemmas)
     :rets (into {} (for [[f sig] sigs] [f (:ret sig)]))
     :params (into {} (for [[f sig] sigs] [f (:params sig)]))
     ;; where nothing may throw, the fns proved to return on every input
     ;; their anns admit, and a totality law's own fn, whose recursive calls
     ;; are taken at the law: by induction on the measure the static check
     ;; proved each of them descends by
     :total-fns (when (:total r) (total-fns target r lemmas))
     ;; what an assumed fn returns is taken at its word: a
     ;; component's by the spec that checks it
     :trusted-rets (into {} (for [[f sig] assumed-sigs] [f (:ret sig)]))
     :component-requires (into (into {} (for [[q c] (:writ.spec/components opts)
                                              :let [form (get-in c [:requires :form])]
                                              :when form]
                                          [q {:params (vec (second form)) :body (nth form 2)}]))
                               ;; a fn of the target taken at its totality is
                               ;; called on what its :requires admits
                               (when (:total r) (target-requires target requires)))
     :guards (set (for [[_ r] refs] (symbol (str spec-ns) (str (:pred-name r)))))
     ;; a law a test refuted is tried only to catch a
     ;; prover that would prove it: briefly.  One whose
     ;; hypothesis no test met was refuted by nothing
     :sym-budget (when (and (= :failed (:status r)) (not (:no-hypothesis r))) 500)
     ;; a law its tests passed, which the
     ;; solver's counterexample may refute
     :refutes? (when (= :tested (:status r))
                 #(some? (refuted ctx r %)))
     :counterexample-only (:counterexample-only r)
     :profile (:profile opts)}))

(defn- attempt-law
  "One search for a proof of law r; a prover that throws has not proved it."
  [st r lemmas replay & [hint]]
  (try (prover/prove-law (law-prover-args st r lemmas replay hint))
       (catch Throwable e
         {:proved false :reason (str "the prover failed: " (ex-message e))})))

(defn- merged-asked
  "What a lemma would need to change either of two failed searches."
  [pr pr2]
  (when (and (:asked pr) (:asked pr2))
    {:terms (into (:terms (:asked pr)) (:terms (:asked pr2)))
     :no-recursion (or (:no-recursion (:asked pr))
                       (:no-recursion (:asked pr2)))}))

(defn- attempt-law-total
  "A search for a proof of law r, and when a total law is not proved, one
  of its landing alone."
  [st r lemmas replay]
  ;; that a step never throws is proved only by running it
  ;; symbolically, which a recursive fn defeats; its landing is
  ;; then proved by any strategy, and the report says the rest
  ;; was tested
  (let [pr (attempt-law st r lemmas replay)]
    ;; a totality law says nothing but that the fn returns: without
    ;; that part there is nothing left to prove
    (if (or (:proved pr) (not (:total r)) (:totality r))
      pr
      (let [pr2 (attempt-law st (dissoc r :total) lemmas replay)]
        (if (:proved pr2)
          ;; proved as the law with :total dropped, which its evidence says
          (-> (update pr2 :summary str
                      ", and it threw on no test (that it never throws is not proved)")
              (assoc :total-unproved true))
          (assoc pr :asked (merged-asked pr pr2)))))))

(defn- law-proof-args
  "The prover's arguments for law r that its proof's evidence records."
  [st r lemmas]
  (select-keys (law-prover-args st r lemmas nil nil)
               [:prop :defs :tenv :own :sigs :contracts :lemmas :rets
                :trusted-rets :component-requires :guards :hint :fuel :total :allow-vacuous :lemma :target
                :spec-ns :assumption-contracts :assumption-lemmas :params :total-fns]))

(def replayed-arg-keys
  "The prover's arguments a law's replay is held to, as prove-laws makes
  them from the code: all a bundle records but what a proof's search
  picks (its lemmas, hint and fuel, and the fns its lemmas take at their
  totality) and the contracts, which are replayed in their own right."
  [:prop :defs :tenv :own :sigs :rets :trusted-rets :component-requires :guards
   :total :allow-vacuous :lemma :target :spec-ns :assumption-contracts
   :assumption-lemmas :params])

(defn replay-args
  "{law args}: what prove-laws gives the prover for each law of rs
  ({:law :prop …}, the prop as a check runs it), as replayed-arg-keys
  names, made from in as prove-laws is given it (but :results and :ctx)
  and assumed, the assumptions that held ({:sigs :lemmas})."
  [in assumed rs]
  (let [st (-> (proof-state (assoc-in in [:opts :writ.spec/assumed] assumed))
               ;; the contracts are not among the arguments compared
               (assoc :contracts (delay {:rules []})))]
    (into {} (for [r rs]
               [(:law r) (-> (law-prover-args st r [] nil nil)
                             (select-keys replayed-arg-keys)
                             (update :tenv dissoc :writ.spec/refines))]))))

(defn- search-repeats?
  "Would law r, citing lemmas, search as its last failed search (prior,
  citing before) did: no lemma dropped and none added that it asked for."
  [{:keys [refs spec-ns] :as st} r lemmas before prior]
  (and prior (every? (set lemmas) before)
       ;; where nothing may throw, a fn newly proved total is a call the
       ;; search may now take at its totality
       (not (and (:total r)
                 (some #(str/ends-with? (name (:name %)) ":total") (remove (set before) lemmas))))
       (not (prover/lemmas-matter?
              (:asked prior)
              (map #(update % :prop erase-law refs spec-ns)
                   (remove (set before) lemmas))
              (try (law-prover-args st r lemmas nil nil)
                   (catch Throwable _ nil))))))

(defn- search-law
  "Law r's result from a search, keyed k in the cache: a cached success
  replayed, a failed search that would only repeat, or a new search."
  [{:keys [opts searched cached traces] :as st} law-id r lemmas k]
  (let [{before :lemmas prior :result} (get @searched law-id)
        cached-success? (:proved (get-in @cached [:laws k]))
        same-search? (search-repeats? st r lemmas before prior)
        profiles (when (:profile opts) (atom nil))
        pr (binding [sym/*profile* profiles]
             (cond
               cached-success? (assoc (attempt-law-total st r lemmas (get @@traces law-id)) :cached true)
               same-search? prior
               :else (attempt-law-total st r lemmas (get @@traces law-id))))]
    (cond-> pr (and profiles @profiles) (assoc :profile @profiles))))

(defn- attempt-law-cached
  "Law r's proof result citing lemmas, from the cache when it holds a
  failed search, and else searched and noted in the cache."
  [{:keys [opts tenv sigs contracts defs cached traces searched fresh] :as st} r lemmas]
  (let [law-id (hash/pr-full [(:prop r) (get (:writ.spec/hints opts) (:law r)) (:total r)])
        k (hash/pr-full [(:prop r) (get (:writ.spec/hints opts) (:law r)) (:total r) lemmas (:fuel opts) (:prover opts)
                   (reach (first @defs) (:prop r)) tenv sigs (:rules @contracts)])]
    (or (when-let [pr (get-in @cached [:laws k])]
          (when-not (:proved pr) (assoc pr :cached true)))
        ;; a search that failed is kept too: it can only
        ;; say "not proved", and a counterexample in it is
        ;; run on the code again before it is believed.
        ;; A cached success is only a trace candidate: the
        ;; checker must replay it on every check.
        (let [pr (search-law st law-id r lemmas k)]
          (when (and (not (:proved pr)) (:asked pr))
            (swap! searched assoc law-id {:lemmas lemmas :result pr}))
          (swap! cached assoc-in [:laws k]
                 (select-keys pr [:proved :summary :lemmas :reason :counterexample :stuck]))
          (when (:trace pr) (swap! @traces assoc law-id (:trace pr)))
          (reset! fresh true)
          pr))))

(defn- meeting-input
  "An input of law r's bindings bs that meets h, from the solver: a
  counterexample to its negation, run to confirm it; one apart from each
  input in seen."
  [{:keys [ctx] :as st} r bs h seen]
  (let [vars (mapv first bs)
        apart (for [w seen] (cons 'or (for [x vars] (list 'not= x (get w x)))))
        h* (if (seq apart) (list* 'and h apart) h)
        none (reduce (fn [p [x t]] (list 'forall [x t] p)) (list 'not h*) (reverse bs))
        cex (completed ctx bs (:counterexample (attempt-law st {:law (:law r) :prop none :counterexample-only true} [] nil)))]
    (when (and cex (every? #(contains? cex %) vars)
               (every? (fn [[x t]] (conforms? t (get cex x) (:tenv ctx))) bs)
               (= :pass (:result (try (holds (assoc ctx :vars vars) h* cex)
                                      (catch Throwable _ nil)))))
      (select-keys cex vars))))

(defn- law-hyps
  "The hypotheses of a law's body, outermost first."
  [body]
  (loop [p body, hs []]
    (if (head? p "=>") (recur (nth p 2) (conj hs (nth p 1))) hs)))

(defn- hypothesis-witness
  "Inputs that meet law r's hypotheses, found by the solver: one, and then
  others apart from it, so a stand-in that agrees with the code at one
  input is told apart at another."
  [st r]
  (let [[bs body] (leading-foralls (:prop r))
        hyps (law-hyps body)
        h (if (= 1 (count hyps)) (first hyps) (cons 'and hyps))]
    (when (seq hyps)
      (loop [seen []]
        (let [w (when (< (count seen) 3) (meeting-input st r bs h seen))]
          (if w (recur (conj seen w)) (not-empty seen)))))))

(defn- law-number
  "x as an integer when it is one, or names a var holding one."
  [x]
  (cond (integer? x) x
        (and (symbol? x) (namespace x))
        (let [v (try (some-> (resolve x) deref) (catch Throwable _ nil))]
          (when (integer? v) v))))

(defn- boundary-atoms
  "Up to three comparisons in body of a computed term over vars with a
  number: [term number]."
  [body vars]
  (let [uses-var? (fn [x] (and (coll? x) (some vars (tree-seq coll? seq x))))]
    (->> (tree-seq coll? seq body)
         (keep (fn [f]
                 (when (and (seq? f) (contains? '#{< <= > >= =} (first f)) (= 3 (count f)))
                   (let [[_ a b] f]
                     (cond (and (law-number a) (uses-var? b)) [b (law-number a)]
                           (and (law-number b) (uses-var? a)) [a (law-number b)])))))
         distinct (take 3))))

(defn- boundary-refutation
  "Law r, only tested, run where a computed term it compares with a
  number is that number or one either side: the inputs that tell < from
  <=, which a generator reaches only by chance.  Its refutation there."
  [{:keys [ctx] :as st} r]
  (let [[bs body] (leading-foralls (:prop r))
        vars (set (map first bs))
        hyps (law-hyps body)
        atoms (boundary-atoms body vars)]
    (first (for [[t c] atoms, n [(dec c) c (inc c)]
                 :let [w (meeting-input st r bs (cons 'and (conj (vec hyps) (list '= t n))) [])
                       bad (when w (refuted ctx r w))]
                 :when bad]
             (assoc bad :boundary (list '= t n))))))

(defn- turned-clauses
  "Law r with each clause the trials saw come out only one way turned the
  other by the solver: the law run there, and failing or not, the clause
  counted as seen both ways."
  [{:keys [ctx] :as st} r]
  (let [[bs body] (leading-foralls (:prop r))
        hyps (law-hyps body)
        cov (:coverage r)
        one-sided (for [a (law-atoms body (map first bs))
                        side [true false]
                        :when (zero? (get-in cov [a side] 0))]
                    [a side])]
    (loop [[[a side] & more] (take 4 one-sided), r r]
      (if-not a
        r
        (let [w (meeting-input st r bs (cons 'and (conj (vec hyps) (if side a (list 'not a)))) [])
              bad (when w (refuted ctx r w))]
          (cond
            bad (assoc bad :turned [a side])
            w (recur more (update-in r [:coverage a side] (fnil inc 0)))
            :else (recur more r)))))))

(defn- open-law?
  "Is law r still to be tried by the prover?"
  [r]
  (and (:prop r)
       (or (contains? #{:tested :failed} (:status r))
           (and (:termination r) (= :evaluated (:status r))))
       (not (:proof r)) (not (:unproved-final r))))

(defn- step-search
  "Law r's proof result from its loop's certificates, or else from a
  search citing lemmas but those same? says say the same."
  [{:keys [loops] :as st} lemmas r same?]
  (if-let [loop-proof (get loops (:law r))]
    {:proved true :replayed true :assumptions-used []
     :summary (if (get-in loop-proof [:replay :spec :deferred-termination])
                (let [names (loop/deferred-law-names (:replay loop-proof))]
                  (str "by the loop's entry, preservation, and exit certificates; its termination is "
                       (if (= 1 (count names)) "law " "laws ")
                       (str/join ", " (map #(str "`" % "`") names))))
                "by the loop's entry, termination, preservation, and exit certificates")
     :loop-proof loop-proof}
    (attempt-law-cached st r (vec (remove same? lemmas)))))

(defn- cited-proof
  "Proof result pr of law r, or the proved law same says the same when
  the search failed, with the assumptions of the lemmas it cites."
  [lemmas r same pr]
  (let [pr (if (or (:proved pr) (not same) (:totality r))
             pr
             {:proved true
              :assumptions-used (:assumptions-used same)
              :summary (str "as law `" (:name same) "`, which says the same"
                            (when (:total r)
                              ", and it threw on no test (that it never throws is not proved)"))})]
    (cond-> pr
      (:proved pr)
      (assoc :assumptions-used
             (vec (sort (into (set (:assumptions-used pr))
                              (mapcat :assumptions-used
                                      (filter #(contains? (set (:lemmas pr)) (:name %)) lemmas)))))))))

(defn- proof-evidence-entry
  "The evidence of law r's proof pr: its loop certificates, the law that
  says the same, or its trace; nil when it is not proved."
  [{:keys [refs spec-ns] :as st} lemmas r pr same? same]
  (when (:proved pr)
    ;; a law proved with its :total dropped replays so
    (let [r (cond-> r (:total-unproved pr) (dissoc :total))]
    (cond-> (cond
              (:loop-proof pr)
              {:law (:law r) :kind :loop
               :args (law-proof-args st r (vec (remove same? lemmas)))
               :loop (:replay (:loop-proof pr))
               :certificates (:proofs (:loop-proof pr))
               :assumptions-used (:assumptions-used pr)}

              (and same (not (:trace pr)))
              {:law (:law r) :kind :alias :of (:name same)
               :prop (erase-law (:prop r) refs spec-ns)
               :assumptions-used (:assumptions-used same)}

              :else
              {:law (:law r) :kind :proof
               :args (law-proof-args st r (vec (remove same? lemmas)))
               :trace (:trace pr)
               :assumptions-used (:assumptions-used pr)})
      (:termination r) (assoc :termination true)))))

(defn- proved-step
  "A tested law r the prover proved, and the lemma it becomes."
  [opts r pr]
  [(cond-> (-> r (dissoc :unproved :stuck)
               (cond-> (and (:explain opts) (:attempts pr)) (assoc :attempts (:attempts pr)))
               (assoc :status :proved :proof (:summary pr)
                      :assumptions-used (vec (:assumptions-used pr))))
     (:cached pr) (assoc :cached true)
     (:replayed pr) (assoc :replayed true)
     (seq (:lemmas pr)) (assoc :lemmas (:lemmas pr))
     (seq (:tested-rules pr)) (assoc :tested-rules (:tested-rules pr)))
   {:name (:law r) :prop (:prop r)
    :assumptions-used (vec (:assumptions-used pr))}])

(defn- witnessed-step
  "A law r no test met the hypothesis of, proved: it stands, with the
  lemma it becomes, only when the solver finds an input that meets it."
  [st r pr]
  (if-let [w (hypothesis-witness st r)]
    [(cond-> (-> r (dissoc :counterexample :detail :no-hypothesis)
                 (assoc :status :proved
                        :hypothesis-witness w
                        :proof (str (:summary pr) ", and its hypothesis held at "
                                    (str/join " and " (map pr-str w))
                                    ", which the solver found: no generated input met it")
                        :assumptions-used (vec (:assumptions-used pr))))
       (:cached pr) (assoc :cached true)
       (seq (:lemmas pr)) (assoc :lemmas (:lemmas pr))
       (seq (:tested-rules pr)) (assoc :tested-rules (:tested-rules pr)))
     {:name (:law r) :prop (:prop r)
      :assumptions-used (vec (:assumptions-used pr))}]
    [r nil]))

(defn- unproved-step
  "A tested law r the prover could not prove, with the reason."
  [opts r pr]
  [(cond-> (assoc r :unproved (:reason pr))
     (seq (:stuck pr)) (assoc :stuck (:stuck pr))
     (and (:explain opts) (:attempts pr)) (assoc :attempts (:attempts pr))
     ;; outside the model: no lemma changes that
     (str/starts-with? (str (:reason pr)) "outside")
     (assoc :unproved-final true))
   nil])

(defn- step-outcome
  "Law r after its proof result pr, and the lemma it becomes when proved."
  [{:keys [opts ctx] :as st} r pr]
  (cond
    (and (:proved pr) (= :tested (:status r)))
    (proved-step opts r pr)

    ;; a hypothesis no test met: where the solver
    ;; finds the law false, running it there says so
    (and (:no-hypothesis r) (not (:proved pr)) (refuted ctx r (:counterexample pr)))
    [(-> (refuted ctx r (:counterexample pr)) (dissoc :no-hypothesis) (assoc :unproved-final true)) nil]

    ;; a law whose hypothesis never held would be
    ;; true of every input and test nothing; the
    ;; proof stands only when the solver finds an
    ;; input that meets the hypothesis
    (and (:proved pr) (:no-hypothesis r))
    (witnessed-step st r pr)

    (and (:proved pr) (not (thrown? r)))
    [(assoc r :prover-bug true :proof (:summary pr)) nil]

    ;; refuted by the prover's own counterexample: no
    ;; later pass need try it again
    (and (= :tested (:status r)) (refuted ctx r (:counterexample pr)))
    [(assoc (refuted ctx r (:counterexample pr)) :unproved-final true) nil]

    (= :tested (:status r))
    (unproved-step opts r pr)

    :else [(assoc r :unproved-final true) nil]))

(declare prove-step*)

(defn- prove-step
  "One law in a pass: its result, the lemma it becomes when it is proved,
  and its proof's evidence.  It cites only the laws proved before the pass
  began, so the laws of a pass are tried at once."
  [st lemmas r]
  (binding [*unprobed* (boolean (:totality r))]
    (prove-step* st lemmas r)))

(defn- prove-step*
  [st lemmas r]
  (if-not (open-law? r)
    [r nil]
    ;; a proved law that says the same is no proof of this one
    ;; from the code, so it is left out of the search; when
    ;; the search fails, that law is the proof
    (let [same? #(alpha= (:prop %) (:prop r))
          same (first (filter same? lemmas))
          pr (step-search st lemmas r same?)
          r (cond-> r (:profile pr) (assoc :profile (:profile pr)))
          pr (cited-proof lemmas r same pr)
          ;; evidence only of a law the outcome proves: a proof of a law a
          ;; test refuted by a throw, or of one the prover got wrong, proves
          ;; nothing the check stands on
          [r* :as outcome] (step-outcome st r pr)]
      (conj outcome (when (= :proved (:status r*))
                      (proof-evidence-entry st lemmas r pr same? same))))))

(defn- lemma-helps?
  "Can one of the lemmas fresh help prove law r?  A lemma is a rewrite
  rule whose left side must match a term of the proof, so one that
  reaches none of the definitions r reaches never applies; one about
  clojure.core alone might."
  [{:keys [fns-of]} fresh r]
  (let [mine (fns-of (:prop r))]
    (some (fn [l] (let [theirs (fns-of (:prop l))]
                    (or (empty? theirs) (some mine theirs))))
          fresh)))

(defn- proof-pass
  "One pass over the laws rs citing lemmas: the laws and the lemmas with
  those it proved.  A later pass tries again only the laws a lemma proved
  in the pass before it (fresh) might help: the rest would search as
  before.  The evidence is noted in the laws' order, not the order the
  searches finished in, so it is the same each run."
  [{:keys [evidence] :as st} [rs lemmas] fresh]
  (let [steps (par-map #(if (and fresh (not (lemma-helps? st fresh %))) [% nil] (prove-step st lemmas %)) rs)]
    (swap! evidence into (keep #(nth % 2 nil) steps))
    [(mapv first steps) (into lemmas (keep second steps))]))

(defn- run-proof-passes
  "The laws and lemmas once a pass proves nothing new.  A law proved here
  is a lemma for any law proved after it; one that is only tested, or that
  a test refutes, never is.  Passes repeat while they prove something
  new, so a law may cite one that comes later in the spec, and no proof
  can lean on itself: each cites only laws whose proofs were finished
  before it began."
  [{:keys [results init] :as st}]
  ;; the proved laws of the specs this one uses come first
  (loop [[rs lemmas] (proof-pass st [results init] nil), before (count init)]
    (let [[rs2 lemmas2] (proof-pass st [rs lemmas] (subvec lemmas before))]
      (if (= (count lemmas2) (count lemmas))
        [rs2 lemmas2]
        (recur [rs2 lemmas2] (count lemmas))))))

(defn- probe-tested-laws
  "Each law only tested, run at its boundaries and with its one-sided
  clauses turned, refuted there or with its coverage counted."
  [{:keys [opts] :as st} rs]
  (if (false? (:prove opts))
    rs
    (par-map #(binding [*unprobed* (boolean (:totality %))]
                (or (when (and (= :tested (:status %)) (not (:lemma %)))
                      (or (try (boundary-refutation st %) (catch Throwable _ nil))
                          (try (turned-clauses st %) (catch Throwable _ nil))))
                    %))
             rs)))

(defn- suggest-for
  "Law r with a suggested lemma or hint when it is tested, unproved and
  not outside the model."
  [{:keys [opts ctx anns target] :as st} lemmas suggest-options reuse-index r]
  (if (and (= :tested (:status r)) (:unproved r)
           (not (str/starts-with? (str (:unproved r)) "outside")))
    (let [sg (suggest-proof r lemmas (partial attempt-law st) ctx
                            (into {} (for [[nm sig] anns]
                                       [(symbol (str target) (str nm)) (plain (:ret sig))]))
                            (get (:writ.spec/hints opts) (:law r))
                            (assoc suggest-options :reuse-index reuse-index))]
      (cond-> r sg (assoc :suggestion sg)))
    r))

(defn- suggest-proofs
  "The laws rs, each unproved one with a suggestion when :suggest is on,
  and a summary of the lemmas reused: {:final :reuse}."
  [{:keys [opts defs tenv libs+refers] :as st} rs lemmas]
  (let [suggest-options (if (map? (:suggest opts)) (:suggest opts) {})
        reuse-context {:defs (first @defs) :tenv tenv
                       :own (merge (second @defs) (nth @libs+refers 2))}
        reuse-index (when (and (:suggest opts)
                               (not (false? (:reuse suggest-options))))
                      (reuse/index lemmas reuse-context))
        final (if (:suggest opts)
                (mapv #(suggest-for st lemmas suggest-options reuse-index %) rs)
                rs)
        suggestions (keep :suggestion final)]
    {:final final
     :reuse (when (:suggest opts)
              {:indexed (count (:entries reuse-index))
               :lookups (count suggestions)
               :candidates (reduce + 0 (map :reuse-candidates suggestions))
               :quarantined (vec (:quarantined reuse-index))})}))

(defn- proof-evidence
  "The evidence of the proofs: the context they share, once, and each
  law's own."
  [{:keys [opts evidence contracts assumed] :as st} final]
  ;; a law's :component-requires is its own: a law taken at its totality
  ;; has the target's :requires among them, which another law has not
  (let [context-keys [:defs :tenv :own :sigs :contracts :rets
                      :trusted-rets :guards :target
                      :spec-ns :assumption-contracts :assumption-lemmas]
        ;; with no law proved, the context the contracts replay in
        context (-> (or (:args (first (filter :args @evidence)))
                        (law-prover-args st {:prop true} [] nil nil))
                    (select-keys context-keys)
                    (update :tenv dissoc :writ.spec/refines))
        laws (mapv (fn [entry]
                     (if (:args entry)
                       (update entry :args #(apply dissoc % context-keys))
                       entry))
                   @evidence)]
    {:context context
     :contracts @contracts
     :laws laws
     :dependencies (vec (:writ.spec/import-evidence opts))
     :assumptions assumed
     :runtime-evidence
     (vec (for [r final
                :when (contains? #{:evaluated :witnessed} (:status r))]
            (select-keys r [:law :lemma :status :witness])))}))

(defn- finish-proofs
  "The report of the passes' laws rs and lemmas: the proofs saved to the
  cache when any is new, the tested laws probed, suggestions made, and
  the evidence."
  [{:keys [cache-dir fresh cached traces spec-ns target writ-version] :as st} [rs lemmas]]
  (when (and cache-dir @fresh)
    (save-proofs! cache-dir [spec-ns target] writ-version @cached
                  (when (realized? traces) @@traces)))
  (let [rs (probe-tested-laws st (mapv #(dissoc % :unproved-final) rs))
        {:keys [final reuse]} (suggest-proofs st rs lemmas)]
    {:results final
     :reuse reuse
     :evidence (proof-evidence st final)}))

(defn prove-laws
  "Try to prove each law that ran.  A tested law the prover proves becomes
  :proved; a law it cannot prove keeps :tested with the reason.  A law
  that is proved yet refuted by a value (not a throw) is a writ bug.
  Takes {:results :opts :target :spec-ns :tenv :anns :refs :ctx}."
  [{:keys [results opts] :as in}]
  (if (= false (:prove opts))
    {:results results :evidence nil}
    (let [st (proof-state in)]
      (finish-proofs st (run-proof-passes st)))))

(defn validate-law-names! [laws]
  (doseq [[name entries] (group-by :name laws)
          :when (< 1 (count entries))]
    (fail! "law `" name "` is defined more than once; user and generated law names must be unique"))
  nil)

(def ^:private evidence-of
  {:proved :proof, :evaluated :proof, :witnessed :proof, :tested :test})

(defn kernel-proved-total?
  "Is r a fn's totality law that writ's kernel checked?"
  [r]
  (boolean (and (:totality r) (= :kernel-checked (get-in r [:kernel :status])))))

(defn require-evidence
  "Mark each law with the evidence it got (:proof or :test) and what it
  needed.  A law that needs proof and was only tested is :unproved, but
  for a fn's totality law writ's kernel checked: the kernel's proof is
  the proof it needs, and it keeps writ's :status and :evidence (the
  kernel's is its :kernel entry)."
  [results laws level]
  (let [opts (into {} (map (juxt :name :opts)) laws)]
    (mapv (fn [r]
            (let [o (get opts (:law r))
                  ;; a fn's totality needs proof only when the spec asks
                  ;; for :total: an ordinary :proved spec of code that
                  ;; walks a collection would otherwise need what
                  ;; symbolic evaluation cannot give
                  need (or (:require o)
                           (cond (:totality r) (if (= :total level) :proved :tested)
                                 (= :total level) :proved
                                 :else level))
                  ev (if (and (:termination r) (contains? #{:evaluated :witnessed} (:status r)))
                       :test
                       (evidence-of (:status r)))
                  ;; a totality law's need is its own, apart from the
                  ;; spec's level, and its record says so
                  r (cond-> (merge (cond-> r (:totality r) (assoc :require need))
                                   (select-keys o [:require :because]))
                      ev (assoc :evidence ev))]
              (if (and (= :proved need) (= :test ev) (not (kernel-proved-total? r)))
                (assoc r :status :unproved)
                r)))
          results)))

(declare proof-coverage*)

(defn proof-coverage
  "How many of the spec's laws were proved and tested, and of the signed
  fns' totality laws, apart: :total {:proved :tested :fns}, and when the
  kernel ran, :kernel: how many of the proved writ only tested and its
  kernel proved."
  [results level]
  (let [{tot true results false} (group-by #(boolean (:totality %)) results)
        tested (filter #(= :test (:evidence %)) tot)
        kernel (count (filter kernel-proved-total? tested))]
    (cond-> (proof-coverage* results level)
      (seq tot) (assoc :total (cond-> {:proved (+ kernel (count (filter #(= :proof (:evidence %)) tot)))
                                       :tested (- (count tested) kernel)
                                       :fns (count tot)}
                                (some :kernel tot) (assoc :kernel kernel))))))

(defn- proof-coverage* [results level]
  {:require level
   :proved (count (filter #(= :proof (:evidence %)) results))
   ;; of those, the ones about every input: a closed law, run on the values
   ;; it names, is an example however it was proved
   :general (count (filter #(and (= :proof (:evidence %)) (:writ.spec/general %)) results))
   :tested (count (filter #(= :test (:evidence %)) results))
   :laws (count results)})

(defn step-fns
  "The fns a spec's graphs and machines name as steps."
  [e]
  (-> (set (map :step (map second (:machines e))))
      (into (mapcat #(map :f (graph-edges %)) (:graphs e)))
      (into (for [[f _ chains] (:flows e), x (cons f (apply concat chains)) :when (symbol? x)] x))))

(defn ambiguous-names
  "Names a law could read two ways: a public of the target that the spec,
  or its proof namespace, also defines.  A law's free name resolves to
  the target first, so the spec's helper would silently be replaced by
  the code it is meant to judge."
  [e spec-ns]
  (let [target (:target e)
        publics (set (keys (ns-publics (the-ns target))))
        by (fn [where whose nss]
             (for [n (sort (filter publics nss))] {:name n :where where :whose whose}))]
    (vec (concat (by "the spec" "the spec's" (keys (ns-interns (the-ns spec-ns))))
                 (when-let [p (:ns (:writ.spec/proof e))]
                   (by (str "the proof namespace " p) "the proof namespace's" (keys (proof-own p))))))))
