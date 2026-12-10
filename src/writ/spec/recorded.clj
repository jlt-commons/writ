(ns writ.spec.recorded
  "Calls recorded from real use, checked against the spec.  `record` logs
  the target's outermost calls of its signed fns to an EDN file; a spec's
  `recorded` form names such a file, and the check holds each call to the
  spec: its fn is signed, its arguments and result fit the ann and its
  contracts, its result agrees with the fn's fails forms, and the code
  still gives that result."
  (:require [clojure.edn :as edn]
            [writ.spec.laws :refer [qualify]]
            [writ.spec.instrument :refer [unwrap! wrap!]]))

(def ^:dynamic ^:private *depth* 0)

(defn- logged
  "f, appending each outermost call of it to log."
  [nm f log]
  (fn [& args]
    (if (pos? *depth*)
      (apply f args)
      (let [r (binding [*depth* 1]
                (try {:result (apply f args)}
                     (catch Throwable e {:error (or (ex-message e) (str e)) :thrown e})))]
        (swap! log conj (cond-> {:fn nm :args (vec args)}
                          (contains? r :result) (assoc :result (:result r))
                          (:error r) (assoc :error (:error r))))
        (if (:thrown r) (throw (:thrown r)) (:result r))))))

(defn record-calls
  "Call thunk with the target's signed fns logging their outermost calls,
  appended to the EDN vector at path; returns what thunk returns."
  [{:keys [target anns]} path thunk]
  (let [log (atom [])
        vars (into {} (for [nm (keys anns)
                            :let [v (ns-resolve (the-ns target) nm)]
                            :when v]
                        [v nm]))
        orig (into {} (for [v (keys vars)] [v @v]))]
    (try
      (doseq [[v nm] vars] (alter-var-root v (fn [f] (logged nm f log))))
      (thunk)
      (finally
        (doseq [[v f] orig] (alter-var-root v (constantly f)))
        (let [old (try (edn/read-string (slurp path)) (catch Throwable _ []))]
          (spit path (pr-str (into (vec old) @log))))))))

(defn- tag-of
  "The failure tag of value v: a keyword, a vector's keyword head, or a
  map's :error."
  [v]
  (cond (keyword? v) v
        (and (vector? v) (keyword? (first v))) (first v)
        (map? v) (:error v)))

(defn- fails-of
  "f's fails forms, in order, as [tag pred-fn]."
  [e f]
  (let [sns (:writ.spec/ns e), target (:target e)]
    (distinct
      (for [{fl :fails} (:laws e)
            :when (= f (:fn fl))
            :let [pred (:pred fl)
                  q (qualify pred (set (second pred)) (set (keys (ns-publics (the-ns target))))
                             (set (keys (ns-interns (the-ns sns)))) target sns)]]
        [(:tag fl) (binding [*ns* (the-ns sns)] (eval q))]))))

(defn- fails-error
  "How recorded result r of (f args) disagrees with f's fails forms."
  [e f args r shown]
  (let [fs (fails-of e f)
        due (first (keep (fn [[tag p]] (when (try (apply p args) (catch Throwable _ false)) tag)) fs))
        got (tag-of r)]
    (cond
      (and due (not= due got))
      (str shown " returned " (pr-str r) ", but (fails " f " " due " ...) holds of its arguments")
      (and (not due) (some #{got} (map first fs)))
      (str shown " returned " (pr-str r) ", but the condition of (fails " f " " got " ...) does not hold of its arguments"))))

(defn- call-errors
  "What is wrong with recorded call c, the spec's signed fns wrapped."
  [{:keys [target anns] :as e} {f :fn args :args :as c}]
  (let [shown (str "recorded " (pr-str (apply list f args)))]
    (if-not (contains? anns f)
      [(str shown " is of `" f "`, which the spec does not sign")]
      (let [now (try {:result (apply @(ns-resolve (the-ns target) f) args)}
                     (catch Throwable ex {:error (or (ex-message ex) (str ex))}))]
        (if (:error now)
          [(str shown ": " (:error now))]
          (keep identity
                [(when (contains? c :result) (fails-error e f args (:result c) shown))
                 (cond
                   (:error c)
                   (str shown " threw " (pr-str (:error c)) ", but `" f "` now returns "
                        (pr-str (:result now)))
                   (and (contains? c :result) (not= (:result c) (:result now)))
                   (str shown " returned " (pr-str (:result c)) ", but `" f "` now returns "
                        (pr-str (:result now))))]))))))

(defn check-recorded
  "Each call of the spec's recorded files: [{:call c :status :errors}]."
  [{:keys [recordings] :as e}]
  (when (seq recordings)
    (let [calls (vec (mapcat #(edn/read-string (slurp %)) recordings))
          wrapped (wrap! e)]
      (try
        (mapv (fn [c]
                (let [errs (vec (call-errors e c))]
                  (cond-> {:call (select-keys c [:fn :args]) :status (if (seq errs) :failed :ok)}
                    (seq errs) (assoc :errors errs))))
              calls)
        (finally (unwrap! wrapped))))))
