(ns writ.prove.returns.asking
  "The questions the return check asks of a fn: what type its calls have,
  and whether they return, at arguments of some types.

  Both are read from the fn's code alone, under a context that knows its
  parameters' types and nothing of the goal, so an answer is kept and
  given again: in ctx's :return-cache, which lives as long as one check of
  a spec, or one search or replay on its own, and holds each answer under
  all it was read from.  A question of a recursive fn asks itself again.
  The answer it then gets is one for as long as it is under way, so what
  leans on that is kept only for when it is under way again."
  (:require [writ.prove.returns.types :as ty]
            [writ.prove.rewrite :as rw]))

(def ^:private fuel
  "The rewrites each question may take.  It is the question's own, so what
  was asked before, and is known, changes no answer."
  100000)

(defn start
  "ctx, to ask about a term whose facts are those of calls ran."
  [ctx ran]
  (assoc ctx :asking {:names (atom 0) :leans (atom #{}) :ran ran :typing {} :judging #{}}
         :fuel (atom fuel) :burned nil))

(defn fresh-vars [ctx n]
  (let [k (swap! (get-in ctx [:asking :names]) inc)]
    (mapv #(symbol (str "%r" k "_" %)) (range n))))

(defn under
  "ctx with vars of types tys as well."
  [ctx vars tys]
  (-> ctx
      (update :types merge (zipmap vars (map #(if (= 'None %) 'Any %) tys)))
      (assoc :memo (atom {}) :int-memo (atom {}) :stuck (atom #{}))))

(defn- body-ctx
  "ctx for the body of a fn whose parameters are vars, of types tys: of
  ctx's variables, facts and hypotheses, nothing."
  [ctx vars tys]
  (-> (assoc ctx :types {} :facts {} :unran-facts nil :ih [] :fuel (atom fuel))
      (under vars tys)))

(defn lean!
  "Note that the answer being worked out took x from the questions it is
  part of: one under way that it took an answer of, or :deep, that it was
  given up on for their number."
  [ctx x]
  (swap! (get-in ctx [:asking :leans]) conj x))

(defn- known
  "The cache of answers for all a fn's answer is read from."
  [ctx]
  (let [world (mapv ctx [:defs :tenv :sig-params :trusted-rets :ret-types :recognizers :generalized? :lemmas])
        same? (fn [[w _]] (every? true? (map #(or (identical? %1 %2) (= %1 %2)) world w)))
        cache (:return-cache ctx)]
    (or (second (first (filter same? @cache)))
        (let [answers (atom {})]
          (swap! cache #(vec (take 4 (cons [world answers] %))))
          answers))))

(defn uses!
  "Note for the law to cite that ctx's answer takes f to give a value of
  its declared type: assumed, or proved as its contract."
  [ctx f]
  (if (get-in ctx [:trusted-rets f])
    (some-> (:trusted-used ctx) (swap! conj f))
    (some-> (:lemmas-used ctx) (swap! conj (symbol (str (name f) "%contract"))))))

(defn note!
  "Note what an answer used, as noting gives it, as ctx's."
  [ctx {:keys [lemmas trusted]}]
  (some-> (:lemmas-used ctx) (swap! into lemmas))
  (some-> (:trusted-used ctx) (swap! into trusted)))

(defn noting
  "[(ask ctx) used], used the contracts and assumptions it stood on."
  [ctx ask]
  (let [lemmas (atom #{}), trusted (atom #{})
        answer (ask (assoc ctx :lemmas-used lemmas :trusted-used trusted))]
    [answer {:lemmas @lemmas :trusted @trusted}]))

(defn- in-fuel
  "(ask), or otherwise when it runs out of fuel."
  [ask otherwise]
  (try (ask)
       (catch clojure.lang.ExceptionInfo e
         (if (::rw/fuel (ex-data e)) otherwise (throw e)))))

(defn ask-body
  "The answer to question q about a fn, asked while the questions under
  way, its own entry in them own, are asked: (work ctx vars), under a
  context for its body that knows its parameters vars to be of types tys;
  otherwise when that runs out of fuel."
  [ctx {:keys [q tys under-way own otherwise]} work]
  (let [cache (known ctx)
        {:keys [answer used leans]}
        (or (get @cache [q nil]) (get @cache [q under-way])
            (let [leans (atom #{})
                  ctx (update ctx :asking assoc :names (atom 0) :leans leans :ran nil)
                  vars (fresh-vars ctx (count tys))
                  [answer used] (noting (body-ctx ctx vars tys)
                                        (fn [ctx] (in-fuel #(work ctx vars) otherwise)))
                  leans (disj @leans own)
                  entry {:answer answer :used used :leans leans}]
              (swap! cache assoc [q (when (seq leans) under-way)] entry)
              entry))]
    (note! ctx used)
    (doseq [x leans] (lean! ctx x))
    answer))
