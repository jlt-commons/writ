(ns writ.lean.matchers
  "Lean's matcher metadata (Match.MatcherInfo) in the env's :matcher-info extension, the basis
  for compiling, splitting and unfolding matchers.  The kernel export carries types and values
  only, so the metadata of Init's matchers comes from a separate corpus dumped by the toolchain
  that produced the export (resources/writ/lean/init-matchers.ndjson.gz for the Init writ
  ships).  Only matchers that are constants of the env are kept.

  Each entry (keyed by matcher name string) is a map:
    {:num-params N :num-discrs N :u-elim-pos (Option Nat) :discrs [hName? ...]
     :overlaps [[overlapping overlapped] ...] :alts [{:num-fields N :num-overlaps N :unit-thunk bool} ...]}
  A non-overlapping matcher (no overlaps, every :num-overlaps 0) is its own splitter (Lean
  MatchEqs.lean); the overlapping ones carry the metadata mkMatcher needs.

  Ported from Ansatz's src/ansatz/matchers.clj (Apache 2.0). See NOTICE."
  (:require [clojure.data.json :as json]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.lean.env :as env]
            [writ.lean.meta.match.matcher-info :as mi]
            [writ.lean.name :as name]
            [writ.lean.state :as state]))

(defn- parse-info
  "One NDJSON line as [name-string info-map], or nil."
  [line]
  (when (and line (not (str/blank? line)))
    (let [j (json/read-str line :key-fn keyword)]
      [(:name j)
       {:num-params (:numParams j)
        :num-discrs (:numDiscrs j)
        :u-elim-pos (:uElimPos j)                 ; nil = Prop-only
        :discrs (vec (:discrs j))                 ; hName? per discriminant (nil = no `h:`)
        :overlaps (mapv vec (:overlaps j))        ; [[overlapping overlapped] ...]
        :alts (mapv (fn [a] {:num-fields (:numFields a)
                             :num-overlaps (:numOverlaps a)
                             :unit-thunk (:unitThunk a)})
                    (:alts j))}])))

(def ^:private bundled-resource "writ/lean/init-matchers.ndjson.gz")

(defn parse-matcher-lines
  "NDJSON lines -> {matcher-name-str -> MatcherInfo map}, no presence filtering."
  [lines]
  (into {} (keep (fn [line] (try (parse-info line) (catch Exception _ nil))) lines)))

(defn install
  "`env` with an already-filtered {name -> info} map in its :matcher-info extension."
  [env m]
  (mi/install env m))

(defn install!
  "install into the current env (writ.lean.state/lean-env)."
  [m]
  (swap! state/lean-env install m)
  (count m))

(defn- bundled-lines []
  (let [res (or (io/resource bundled-resource)
                (throw (ex-info "bundled matcher metadata missing from the classpath"
                                {:resource bundled-resource})))]
    (with-open [in (java.util.zip.GZIPInputStream. (io/input-stream res))]
      (str/split-lines (slurp in)))))

(defn bundled-matchers
  "The bundled Init matcher corpus as {name -> info}."
  []
  (parse-matcher-lines (bundled-lines)))

(defn import-matchers
  "[env' stats]: `env` with the matcher-info of `ndjson` (a path or a seq of lines) in its
  :matcher-info extension, keeping only matchers `present?` says are constants (default:
  env/lookup)."
  ([env ndjson] (import-matchers env ndjson {}))
  ([env ndjson {:keys [present?]}]
   (let [lines (if (sequential? ndjson) ndjson (str/split-lines (slurp ndjson)))
         present? (or present? (fn [n] (some? (env/lookup env (name/from-string n)))))]
     (reduce (fn [[e stats] line]
               (if-let [[nm info] (try (parse-info line) (catch Exception _ nil))]
                 (if (present? nm)
                   [(mi/add-matcher-info e nm info) (update stats :loaded (fnil inc 0))]
                   [e (update stats :skipped (fnil inc 0))])
                 [e stats]))
             [env {}]
             lines))))

(defn import-matchers!
  "Load the matcher-info of `ndjson` into the current env.  The load stats."
  ([ndjson] (import-matchers! ndjson {}))
  ([ndjson opts]
   (let [stats (atom nil)]
     (swap! state/lean-env (fn [e] (let [[e' s] (import-matchers e ndjson opts)] (reset! stats s) e')))
     @stats)))

(defn load-bundled-matchers!
  "Import the bundled Init matcher corpus into the current env."
  ([] (load-bundled-matchers! {}))
  ([opts] (import-matchers! (bundled-lines) opts)))

(defn matcher-info
  "The MatcherInfo of matcher `nm` (a string) in `env`, or nil."
  [env nm]
  (mi/get-matcher-info-core? env nm))

(defn non-overlapping?
  "Has the matcher no overlapping alternatives (its splitter is itself)?"
  [info]
  (mi/non-overlapping? info))
