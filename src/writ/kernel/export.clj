(ns writ.kernel.export
  "Reading lean4export NDJSON (format 3.0.0 and 3.1.0) into kernel
  declarations.

  An export is one JSON object per line: a {\"meta\": ..} header naming
  the format version, then name ({\"in\": ..}), level ({\"il\": ..}) and
  expression ({\"ie\": ..}) records, each defining an id in terms of ids
  defined before it, interleaved with declaration records.  The tables
  are indexed by id as the file defines them, so an id referenced many
  times resolves to one object every time: the kernel's caches key on
  identity.

  read-declarations streams the declarations in file order, each a
  declaration map as writ.kernel.env describes, except that an inductive
  record is one item, {:kind :inductive-group :types [..] :ctors [..]
  :recs [..]}, because the kernel admits a (mutual) inductive at once, and
  a mutual block of unsafe or partial definitions is one item,
  {:kind :mutual-defs :decls [..]}, for the same reason.

  Ported from Ansatz's export parser (src/ansatz/export/parser.clj,
  Apache 2.0), which reads the format lean4export (Apache 2.0) writes.
  See NOTICE."
  (:require [clojure.data.json :as json]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.kernel.expr :as e]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n])
  (:import [java.util ArrayList HashMap]
           [java.util.zip GZIPInputStream]))

(def supported-format-versions #{"3.0.0" "3.1.0"})

(defn- malformed [msg data] (throw (ex-info msg (assoc data :kind :malformed-export))))

;; ------------------------------------------------------------------
;; Id tables: index -> object, grown as the file defines ids.  lean4export
;; numbers ids densely, but the format does not require it (the arena's
;; sparse-name-index fixture skips ids), so an id far past the end goes in
;; a map rather than padding the list up to it.

(def ^:private max-gap
  "How far past the end of a table an id may land and still be stored in
  the list; past that it is kept in the table's map."
  4096)

(defn- table
  ([] {:dense (ArrayList. 4096) :sparse (HashMap.)})
  ([init] (let [t (table)] (.add ^ArrayList (:dense t) init) t)))

(defn- table-set! [t ^long idx v]
  (when (neg? idx) (malformed "negative id" {:id idx}))
  (let [^ArrayList d (:dense t)]
    (if (< (- idx (.size d)) max-gap)
      (do (while (<= (.size d) idx) (.add d nil))
          (.set d idx v))
      (.put ^HashMap (:sparse t) idx v))))

(defn- lookup [t what idx]
  (or (when (and (int? idx) (<= 0 idx))
        (let [^ArrayList d (:dense t)]
          (or (when (< idx (.size d)) (.get d idx))
              (.get ^HashMap (:sparse t) idx))))
      (malformed (str "unknown " what " id " (pr-str idx)) {:table what :id idx})))

;; ------------------------------------------------------------------
;; Field access

(defn- req [obj k]
  (let [v (get obj k ::missing)]
    (if (identical? v ::missing) (malformed (str "missing field " k) {:field k}) v)))

(defn- nat-field [obj k]
  (let [v (req obj k)]
    (if (and (int? v) (not (neg? v))) v (malformed (str k " must be a natural number") {:field k :value v}))))

(defn- bool-field [obj k]
  (let [v (get obj k false)]
    (if (boolean? v) v (malformed (str k " must be a JSON boolean") {:field k :value v}))))

;; ------------------------------------------------------------------
;; mdata: the KVMap in written order (a map read from JSON keeps no
;; order past eight keys)

(defn- json-value-end
  "The index just past the JSON value starting at i in s."
  ^long [^String s ^long i]
  (let [len (count s)]
    (loop [j i depth 0 in-str false esc false]
      (when (>= j len) (malformed "truncated JSON value in an mdata record" {}))
      (let [c (.charAt s j)]
        (cond
          in-str (cond esc (recur (inc j) depth true false)
                       (= c \\) (recur (inc j) depth true true)
                       (= c \") (if (zero? depth) (inc j) (recur (inc j) depth false false))
                       :else (recur (inc j) depth true false))
          (= c \") (recur (inc j) depth true false)
          ;; a scalar ends at the delimiter after it, the last member's
          ;; at its object's closing brace
          (and (zero? depth) (or (= c \,) (= c \}) (= c \]) (Character/isWhitespace c))) j
          (or (= c \{) (= c \[)) (recur (inc j) (inc depth) false false)
          (or (= c \}) (= c \])) (if (= 1 depth) (inc j) (recur (inc j) (dec depth) false false))
          :else (recur (inc j) depth false false))))))

(defn- ordered-members
  "The members of the JSON object starting at i in s, as [key value]
  pairs in written order."
  [^String s ^long i]
  (let [skip-ws (fn [^long j] (loop [j j] (if (Character/isWhitespace (.charAt s j)) (recur (inc j)) j)))]
    (loop [j (skip-ws (inc i)) out []]
      (if (= \} (.charAt s j))
        out
        (let [k-end (json-value-end s j)
              k (json/read-str (subs s j k-end))
              v-start (skip-ws (inc (skip-ws k-end)))
              v-end (json-value-end s v-start)
              v (json/read-str (subs s v-start v-end))
              j' (skip-ws v-end)
              out (conj out [k v])]
          (if (= \, (.charAt s j'))
            (recur (skip-ws (inc j')) out)
            out))))))

(defn- mdata-entries
  "The exported KVMap as [key string-value] pairs in written order;
  lean4export renders each DataValue, a non-string one as JSON."
  [^String line obj]
  (let [at (str/index-of line "\"data\"")
        kvs (if at
              (let [colon (str/index-of line ":" (+ at 6))
                    start (loop [j (inc colon)] (if (Character/isWhitespace (.charAt line j)) (recur (inc j)) j))]
                (ordered-members line start))
              (vec (get-in obj ["mdata" "data"])))]
    (mapv (fn [[k v]] [(str k) (if (string? v) v (json/write-str v))]) kvs)))

;; ------------------------------------------------------------------
;; Parser state

(defn- new-state []
  {:names (table n/anonymous)
   :levels (table l/zero)
   :exprs (table)
   :meta (volatile! nil)})

(defn- nm [st idx] (lookup (:names st) "name" idx))
(defn- lvl [st idx] (lookup (:levels st) "level" idx))
(defn- ex [st idx] (lookup (:exprs st) "expression" idx))
(defn- names [st ids] (mapv #(nm st %) (or ids [])))

(defn- binder-info [s]
  (case s
    "default" :default
    "implicit" :implicit
    "strictImplicit" :strict-implicit
    "instImplicit" :inst-implicit
    (malformed "unknown binder info" {:binder-info s})))

(defn- parse-name! [st obj]
  (let [idx (nat-field obj "in")
        v (cond
            (contains? obj "str") (let [d (get obj "str")]
                                    (n/mk-str (nm st (req d "pre"))
                                              (let [s (req d "str")]
                                                (if (string? s) s (malformed "name component must be a string" {:str s})))))
            (contains? obj "num") (let [d (get obj "num")] (n/mk-num (nm st (req d "pre")) (nat-field d "i")))
            :else (malformed "unknown name variant" {:keys (keys obj)}))]
    (table-set! (:names st) idx v)))

(defn- parse-level! [st obj]
  (let [idx (nat-field obj "il")
        pair (fn [k] (let [p (get obj k)]
                       (if (and (vector? p) (= 2 (count p))) p (malformed (str k " needs two levels") {k p}))))
        v (cond
            (contains? obj "succ") (l/succ (lvl st (get obj "succ")))
            ;; raw, as Lean's environment holds them: the kernel normalizes
            ;; only when it compares
            (contains? obj "max") (let [[a b] (pair "max")] (l/max-raw (lvl st a) (lvl st b)))
            (contains? obj "imax") (let [[a b] (pair "imax")] (l/imax-raw (lvl st a) (lvl st b)))
            (contains? obj "param") (l/param (nm st (get obj "param")))
            :else (malformed "unknown level variant" {:keys (keys obj)}))]
    (table-set! (:levels st) idx v)))

(defn- binder [st d mk]
  (mk (nm st (req d "name")) (ex st (req d "type")) (ex st (req d "body")) (binder-info (get d "binderInfo" "default"))))

(defn- parse-expr! [st obj line]
  (let [idx (nat-field obj "ie")
        v (cond
            (contains? obj "app") (let [d (get obj "app")] (e/app (ex st (req d "fn")) (ex st (req d "arg"))))
            (contains? obj "forallE") (binder st (get obj "forallE") e/pi)
            (contains? obj "lam") (binder st (get obj "lam") e/lam)
            (contains? obj "const") (let [d (get obj "const")]
                                      (e/const (nm st (req d "name")) (mapv #(lvl st %) (req d "us"))))
            (contains? obj "bvar") (e/bvar (nat-field obj "bvar"))
            (contains? obj "sort") (e/sort (lvl st (get obj "sort")))
            (contains? obj "letE") (let [d (get obj "letE")]
                                     (e/let-expr (nm st (req d "name")) (ex st (req d "type"))
                                                 (ex st (req d "value")) (ex st (req d "body"))
                                                 (bool-field d "nondep")))
            (contains? obj "proj") (let [d (get obj "proj")]
                                     (e/proj (nm st (req d "typeName")) (nat-field d "idx") (ex st (req d "struct"))))
            (contains? obj "natVal") (let [v (get obj "natVal")]
                                       (e/nat-lit (cond (string? v)
                                                        (if (re-matches #"[0-9]+" v)
                                                          (bigint v)
                                                          (malformed "natVal must be a decimal natural" {:natVal v}))
                                                        (and (int? v) (not (neg? v))) v
                                                        :else (malformed "natVal must be a natural" {:natVal v}))))
            (contains? obj "strVal") (let [v (get obj "strVal")]
                                       (if (string? v) (e/str-lit v) (malformed "strVal must be a string" {:strVal v})))
            (contains? obj "mdata") (let [d (get obj "mdata")]
                                      (e/mdata (mdata-entries line obj) (ex st (req d "expr"))))
            :else (malformed "unknown expression variant" {:keys (keys obj)}))]
    (table-set! (:exprs st) idx v)))

;; ------------------------------------------------------------------
;; Declarations

(defn- base [st obj kind]
  {:kind kind
   :name (nm st (req obj "name"))
   :level-params (names st (get obj "levelParams"))
   :type (ex st (req obj "type"))})

(defn- hints [h]
  (cond
    (= h "opaque") :opaque
    (= h "abbrev") :abbrev
    (map? h) (let [k (get h "regular")]
               (if (and (int? k) (not (neg? k))) k (malformed "regular hint needs a height" {:hints h})))
    (nil? h) :opaque
    :else (malformed "unknown reducibility hints" {:hints h})))

(defn- safety [s]
  (case s
    "safe" :safe
    "unsafe" :unsafe
    "partial" :partial
    nil :safe
    (malformed "unknown definition safety" {:safety s})))

(defn- axiom-decl [st o]
  (assoc (base st o :axiom) :unsafe? (bool-field o "isUnsafe")))

(defn- def-decl [st o]
  (assoc (base st o :def)
         :value (ex st (req o "value"))
         :hints (hints (get o "hints"))
         :safety (safety (get o "safety"))
         :all (names st (get o "all"))))

(defn- thm-decl [st o]
  (assoc (base st o :thm) :value (ex st (req o "value")) :all (names st (get o "all"))))

(defn- opaque-decl [st o]
  (assoc (base st o :opaque)
         :value (ex st (req o "value"))
         :all (names st (get o "all"))
         :unsafe? (bool-field o "isUnsafe")))

(defn- quot-decl [st o]
  (assoc (base st o :quot)
         :quot-kind (case (get o "kind")
                      "type" :type "ctor" :ctor "lift" :lift "ind" :ind
                      (malformed "unknown quot kind" {:quot-kind (get o "kind")}))))

(defn- induct-decl [st t]
  (assoc (base st t :induct)
         :num-params (nat-field t "numParams")
         :num-indices (nat-field t "numIndices")
         :all (names st (get t "all"))
         :ctors (names st (get t "ctors"))
         :num-nested (get t "numNested" 0)
         :rec? (bool-field t "isRec")
         :reflexive? (bool-field t "isReflexive")
         :unsafe? (bool-field t "isUnsafe")))

(defn- ctor-decl [st c]
  (assoc (base st c :ctor)
         :induct (nm st (req c "induct"))
         :cidx (nat-field c "cidx")
         :num-params (nat-field c "numParams")
         :num-fields (nat-field c "numFields")
         :unsafe? (bool-field c "isUnsafe")))

(defn- rec-decl [st r]
  (assoc (base st r :rec)
         :all (names st (get r "all"))
         :num-params (nat-field r "numParams")
         :num-indices (nat-field r "numIndices")
         :num-motives (nat-field r "numMotives")
         :num-minors (nat-field r "numMinors")
         :rules (mapv (fn [rule] {:ctor (nm st (req rule "ctor"))
                                  :nfields (nat-field rule "nfields")
                                  :rhs (ex st (req rule "rhs"))})
                      (get r "rules"))
         :k? (bool-field r "k")
         :unsafe? (bool-field r "isUnsafe")))

(defn- rec-suffix
  "Nested recursors in order, rec before rec_1 before rec_2: rule
  validation of a nested recursor reads the ones before it."
  [r]
  (let [s (n/string (:name r))]
    (if-let [[_ k] (and s (re-matches #"rec_(\d+)" s))] (parse-long k) 0)))

(defn- inductive-group [st o]
  (let [types (get o "types" (get o "inductiveVals" []))
        ctors (get o "ctors" (get o "constructorVals" []))
        recs (get o "recs" (get o "recursorVals" []))]
    (when (empty? types)
      (malformed "invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type" {}))
    {:kind :inductive-group
     :types (mapv #(induct-decl st %) types)
     :ctors (mapv #(ctor-decl st %) ctors)
     :recs (vec (sort-by rec-suffix (map #(rec-decl st %) recs)))}))

(defn- one-or-many [st d f]
  (if (vector? d) (mapv #(f st %) d) [(f st d)]))

(defn- parse-decl [st obj]
  (cond
    (contains? obj "def") (one-or-many st (get obj "def") def-decl)
    (contains? obj "thm") (one-or-many st (get obj "thm") thm-decl)
    (contains? obj "inductive") [(inductive-group st (get obj "inductive"))]
    (contains? obj "axiom") [(axiom-decl st (get obj "axiom"))]
    (contains? obj "opaque") [(opaque-decl st (get obj "opaque"))]
    (contains? obj "quot") [(quot-decl st (get obj "quot"))]
    :else (malformed "unknown export record" {:keys (keys obj)})))

(defn- parse-meta! [st obj]
  (let [version (get-in obj ["meta" "format" "version"])]
    (when-not (contains? supported-format-versions version)
      (throw (ex-info (str "unsupported lean4export format version " (pr-str version))
                      {:kind :unsupported-export-format :version version
                       :supported supported-format-versions})))
    (vreset! (:meta st) (get obj "meta"))))

(defn- parse-line
  "The declarations a line yields; none for a table record."
  [st ^String line ^long lineno]
  (try
    (let [obj (json/read-str line)]
      (when-not (map? obj) (malformed "a record must be a JSON object" {}))
      (cond
        (contains? obj "ie") (if @(:meta st)
                               (do (parse-expr! st obj line) nil)
                               (malformed "a record before the meta header" {}))
        (contains? obj "meta") (do (parse-meta! st obj) nil)
        (nil? @(:meta st)) (malformed "a record before the meta header" {})
        (contains? obj "in") (do (parse-name! st obj) nil)
        (contains? obj "il") (do (parse-level! st obj) nil)
        :else (parse-decl st obj)))
    (catch Exception ex
      (let [data (ex-data ex)]
        (throw (ex-info (str "line " lineno ": " (ex-message ex))
                        (merge {:kind :malformed-export} data {:line lineno})
                        ex))))))

(defn- mutual-head?
  "d opens a block environment::add_mutual admits: an unsafe or partial
  definition declared with others, or a partial one alone (Lean adds partial
  definitions only through add_mutual; add_definition would check one as
  safe, without itself)."
  [d]
  (and (= :def (:kind d)) (not= :safe (:safety d))
       (or (> (count (:all d)) 1) (= :partial (:safety d)))))

(defn- group-mutual
  "items with each run of consecutive unsafe or partial definitions that
  share one :all of several names made one {:kind :mutual-defs :decls [..]}
  item, closed when every name of :all is in it: Lean admits such a block
  at once (environment::add_mutual), its members referring to each other."
  [items]
  (lazy-seq
   (when-let [s (seq items)]
     (let [d (first s)]
       (if-not (mutual-head? d)
         (cons d (group-mutual (rest s)))
         (let [all (:all d)
               [block more] (loop [block [d], more (rest s)]
                              (let [x (first more)]
                                (if (and (< (count block) (count all)) x (mutual-head? x) (= all (:all x)))
                                  (recur (conj block x) (rest more))
                                  [block more])))]
           (cons {:kind :mutual-defs :decls block} (group-mutual more))))))))

(defn- read-declarations*
  [reader]
  (let [st (new-state)
        step (fn step [lines ^long lineno]
               (lazy-seq
                (loop [lines lines lineno lineno]
                  (when-let [s (seq lines)]
                    (let [line (str/trim (first s))]
                      (if (empty? line)
                        (recur (rest s) (inc lineno))
                        (let [ds (parse-line st line lineno)]
                          (if (seq ds)
                            (concat ds (step (rest s) (inc lineno)))
                            (recur (rest s) (inc lineno))))))))))]
    (step (line-seq (io/reader reader)) 1)))

(defn read-declarations
  "The declarations of the export read from reader (anything
  clojure.java.io/reader opens), lazily and in file order.  Consume the
  sequence before closing the reader."
  [reader]
  (group-mutual (read-declarations* reader)))

(defn read-file
  "Every declaration of the export at path, as a vector; a path ending in
  .gz is gunzipped."
  [path]
  (with-open [in (if (str/ends-with? (str path) ".gz")
                   (GZIPInputStream. (io/input-stream path))
                   (io/input-stream path))]
    (vec (read-declarations in))))
