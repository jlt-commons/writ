(ns writ.spec.generated
  "The laws writ generates, where the spec's author writes none: the
  deferred termination laws the static check collects from the target's
  source (f:decreases:N, its :requires and :nat companions and a loop's
  f:loop-decreases:N), and each signed fn's f:ensures and f:total. A check
  runs them; writ.bundle/verify makes them again, by these same fns, from
  the target's source text and the spec a bundle carries (`evidence`), and
  holds the bundle's laws of those names to them (`regenerate`)."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.arity :as arity]
            [writ.hash :as hash]
            [writ.spec.graph :refer [ensures-laws graph-obligations total-laws]]
            [writ.spec.laws :refer [qualify-with]]
            [writ.spec.prop :refer [desugar eliminate-exists]]
            [writ.spec.prove :refer [prover-prop]]
            [writ.spec.static :refer [refines-of static-check]]
            [writ.termination :as termination]))

(defn termination-laws
  "The deferred termination laws of a passing static check of e: one per
  obligation it collected, in its order."
  [e static]
  (mapv #(termination/law % (get (:anns e) (:fn %))) (:decreases-obligations static)))

(defn spec-laws
  "Each signed fn's :ensures law and totality law."
  [e]
  (into (ensures-laws e) (total-laws e)))

(defn graph-laws
  "The obligations of each of the spec's graphs, refs its refinements."
  [e refs]
  (vec (mapcat #(graph-obligations % refs (:invariants e) (:contracts e)) (:graphs e))))

(def ^:private env-keys
  "What of a spec's entry the static check, spec-laws and graph-laws read."
  [:target :anns :data :contracts :laws :loop-specs :records :assumes :refines
   :writ.spec/uses-refines :clauses :writ.spec/uses-data :graphs :invariants])

(defn env
  "The part of spec entry e the generated laws are made from, as data."
  [e]
  (-> (select-keys e env-keys)
      (update :laws #(mapv (fn [l] (select-keys l [:name :prop])) %))
      (assoc :writ.spec/proof (select-keys (:writ.spec/proof e) [:decreases-via :ns]))))

(defn- regex? [x] (instance? java.util.regex.Pattern x))

(defn- encode-regexes
  "x with each regex, which EDN cannot write, as (writ/regex source)."
  [x]
  (walk/postwalk #(if (regex? %) (list 'writ/regex (str %)) %) x))

(defn- decode-regexes
  "x with each (writ/regex source) a regex again."
  [x]
  (walk/postwalk #(if (and (seq? %) (= 'writ/regex (first %)) (= 2 (count %)) (string? (second %)))
                    (re-pattern (second %))
                    %)
                 x))

(defn evidence
  "What a bundle carries to make its generated laws again: the target's
  source text, the spec's entry as env reads it, and the names and
  helpers a law's proposition is read with (writ.spec.laws/spec-names,
  and the spec's one-expression helpers); a regex in them as
  (writ/regex source)."
  [e source names helpers]
  (encode-regexes {:source source :env (env e) :names (assoc names :helpers helpers)}))

(defn- stated-prop
  "Law prop as the check states it to the prover: read through the
  spec's helpers and names (as writ.spec.check/checked-law reads it),
  then as writ.spec.prove/prover-prop gives it."
  [prop {:keys [names refs spec-ns target arities]}]
  (let [p (eliminate-exists (desugar prop) (:helpers names))
        qp (qualify-with p names target spec-ns)]
    (prover-prop qp refs spec-ns target arities)))

(defn- valid-evidence? [ev]
  (and (map? ev) (string? (:source ev)) (map? (:env ev)) (map? (:names ev))
       (every? #(set? (get-in ev [:names %])) [:publics :interns :privates])
       (map? (get-in ev [:names :aliases])) (map? (get-in ev [:names :helpers]))))

(defn regenerate
  "The generated laws of a bundle, {:ok true :deferred {name prop} :spec
  {name prop} :loops {fn loop}}, its loops as the static check reads
  them, made from its :static evidence ev, its target and spec
  namespace, the sha256 of the target's source it was made from, and its
  defs (the multi-arity fns a call is sent to); or {:ok false :error k
  :detail d} when the source is not the one hashed or does not pass the
  static check. Needs the target's namespace, whose macros its source is
  lowered with, as writ.loop/replay does."
  [ev {:keys [target spec-ns source-hash defs]}]
  (cond
    (not (valid-evidence? ev))
    {:ok false :error :invalid-static-evidence :detail {}}

    (not= source-hash (hash/sha256 (:source ev)))
    {:ok false :error :source-mismatch
     :detail {:expected source-hash :actual (hash/sha256 (:source ev))}}

    (not= target (get-in ev [:env :target]))
    {:ok false :error :invalid-static-evidence :detail {:target (get-in ev [:env :target])}}

    :else
    (let [ev (decode-regexes ev)
          _ (when-not (find-ns target) (require target))
          e (assoc (:env ev) :writ.spec/source (:source ev))
          static (static-check e)]
      (if-not (:ok static)
        {:ok false :error :static-check-failed :detail {:message (:error static)}}
        (let [refs (refines-of e)
              ctx {:names (:names ev) :refs refs :spec-ns spec-ns :target target
                   :arities (arity/call-arities target defs)}
              props (fn [laws] (into {} (map (fn [l] [(:name l) (stated-prop (:prop l) ctx)])) laws))]
          {:ok true
           ;; each loop as the check certified it: fn -> {:target :form :spec :sig}
           :loops (:loop-evidence static)
           :deferred (props (termination-laws e static))
           :spec (props (into (spec-laws e) (graph-laws e refs)))})))))

(defn generated-name?
  "Whether law name n is of a form writ gives the generated laws of spec
  entry e: f:total, f:ensures, f:decreases:N, f:requires:N, f:nat:N:i or
  f:loop-decreases:N of a signed fn f, or g:… of one of its graphs g."
  [e n]
  (let [s (str n)
        under (fn [x] (let [p (str x ":")] (when (str/starts-with? s p) (subs s (count p)))))]
    (boolean
      (or (some (fn [f]
                  (when-let [rest (under f)]
                    (re-matches #"total|ensures|(decreases|requires|loop-decreases):\d+|nat:\d+:\d+" rest)))
                (keys (:anns e)))
          (some #(under (first %)) (:graphs e))))))
