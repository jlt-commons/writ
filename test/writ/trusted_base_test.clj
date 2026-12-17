(ns writ.trusted-base-test
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.hash :as hash]))

(defn- file-bytes [path]
  (let [out (java.io.ByteArrayOutputStream.)]
    (with-open [in (io/input-stream (io/file path))] (io/copy in out))
    (.toByteArray out)))

(defn- manifest [] (edn/read-string (slurp "docs/trusted-base.edn")))

(deftest trusted-base-manifest-pins-current-sources
  (let [manifest (manifest)
        files (:files manifest)
        paths (mapv :path files)]
    (is (= 1 (:version manifest)))
    (is (= paths (vec (sort paths))))
    (is (= (count paths) (count (distinct paths))))
    (doseq [{:keys [path sha256 bytes?]} files]
      (testing path
        (is (.exists (io/file path)))
        (is (= sha256 (if bytes?
                        (hash/sha256-bytes (file-bytes path))
                        (hash/sha256 (slurp path)))))))))

(deftest trusted-base-documentation-refers-to-the-manifest
  (is (str/includes? (slurp "docs/trusted-base.md") "docs/trusted-base.edn")))

(deftest changed-trusted-content-does-not-match-its-pinned-hash
  (let [{:keys [path sha256]} (first (:files (manifest)))
        changed (str (slurp path) "\n;; deliberate trusted-base drift\n")]
    (is (not= sha256 (hash/sha256 changed)))))

;; --- which files the manifest must pin ---------------------------------------
;;
;; The trusted base is what writ's entry points (the manifest's :roots) load,
;; following every writ namespace a file requires, statically or through
;; (requiring-)resolve, and stopping only at a namespace the manifest names
;; under :outside, with the reason it is not trusted. The pinned sources must
;; be exactly that set, so an entry lost in a merge, a new namespace a trusted
;; file starts requiring, and a stale pin or exclusion all fail here.

(defn- ns->path [ns]
  (str "src/" (-> (str ns) (str/replace "-" "_") (str/replace "." "/")) ".clj"))

(defn- libspec-names [spec]
  (cond (symbol? spec) [spec]
        (and (sequential? spec) (seq spec))
        (let [[p & more] spec]
          (if (and (seq more) (or (symbol? (first more)) (sequential? (first more))))
            (mapcat (fn [s] (map #(symbol (str p "." %)) (libspec-names s))) more)
            [p]))
        :else []))

(defn- writ-ns? [s] (str/starts-with? (str s) "writ."))

(defn- static-requires [text]
  (->> (rest (rest (read-string text)))
       (filter #(and (seq? %) (#{:require :use} (first %))))
       (mapcat rest)
       (mapcat libspec-names)))

(defn- dynamic-requires [text]
  (->> (re-seq #"\((?:requiring-resolve|resolve|require)\s+'\[?(writ\.[\w.\-]+?)(?:/|\s|\]|\))" text)
       (map (comp symbol second))))

(defn requires
  "The writ namespaces the source text requires, as paths."
  [text]
  (->> (concat (static-requires text) (dynamic-requires text))
       (filter writ-ns?)
       (map ns->path)
       set))

(defn- resources
  "The files under resources/ the source text names by a string literal."
  [text]
  (->> (re-seq #"\"(writ/[^\"]+)\"" text)
       (map #(str "resources/" (second %)))
       (filter #(.isFile (io/file %)))
       set))

(defn- source-graph []
  (into {} (for [f (file-seq (io/file "src"))
                 :let [p (str f)]
                 :when (str/ends-with? p ".clj")
                 :let [text (slurp p)]]
             [p {:requires (disj (requires text) p) :resources (resources text)}])))

(defn base-problems
  "Why the manifest m's pinned files are not the trusted base of graph, a map of
  source path to {:requires paths :resources paths}."
  [m graph]
  (let [pinned (set (map :path (:files m)))
        outside (set (map ns->path (keys (:outside m))))
        roots (map ns->path (:roots m))
        base (loop [seen #{} todo (vec roots)]
               (if-let [[p & more] (seq todo)]
                 (if (or (seen p) (outside p))
                   (recur seen (vec more))
                   (recur (conj seen p) (into (vec more) (:requires (graph p)))))
                 seen))
        needed (into base (mapcat (comp :resources graph)) base)
        required-by-base (set (mapcat (comp :requires graph) base))]
    (remove
     nil?
     (concat
     (for [r roots :when (not (graph r))] (str "root " r " does not exist"))
     (for [p (sort (set/difference needed pinned))]
       (if (graph p)
         (str p " is loaded by the trusted base but neither pinned nor listed under :outside")
         (str p " is read by the trusted base but not pinned")))
     (for [p (sort (set/difference pinned needed))]
       (str p " is pinned but not reached from :roots"))
     (for [o (sort outside)]
       (cond (not (graph o)) (str o " is listed under :outside but does not exist")
             (pinned o) (str o " is both pinned and listed under :outside")
             (not (required-by-base o))
             (str o " is listed under :outside but no trusted file requires it")))))))

(deftest trusted-base-is-what-the-roots-load
  (let [m (manifest)]
    (is (seq (:roots m)))
    (is (every? (comp seq val) (:outside m)) "each :outside entry gives its reason")
    (is (empty? (base-problems m (source-graph))))))

(deftest a-dropped-or-stale-entry-is-a-problem
  (let [m (manifest)
        graph (source-graph)
        drop-path (fn [p] (update m :files (partial into [] (remove #(= p (:path %))))))]
    (testing "a pinned source lost from the manifest"
      (is (some #(str/includes? % "src/writ/spec/check_scope.clj")
                (base-problems (drop-path "src/writ/spec/check_scope.clj") graph))))
    (testing "a pinned resource lost from the manifest"
      (is (some #(str/includes? % "resources/writ/kernel/init.ndjson.gz")
                (base-problems (drop-path "resources/writ/kernel/init.ndjson.gz") graph))))
    (testing "an exclusion dropped, or one nothing needs"
      (let [[o] (first (:outside m))]
        (is (seq (base-problems (update m :outside dissoc o) graph)))
        (is (seq (base-problems (assoc-in m [:outside 'writ.lean.tactic.simp] "unused") graph)))))))
