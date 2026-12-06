(ns writ.loop
  "Certified entry, preservation, termination, and exit checks for one loop."
  (:require [clojure.walk :as walk]
            [writ.lower :as l]
            [writ.measure :as measure]
            [writ.solve :as solve]))

(defn- fail! [stage msg model]
  (throw (ex-info (str "Writ: " stage msg
                       (when (seq model) (str "; counterexample " (pr-str model))))
                  {:writ/error true :loop/stage stage})))

(defn- lower [form locals]
  (binding [l/*locals* locals] (l/lower form)))

(defn- positional [form params]
  (let [[_ bs body] form
        temps (mapv #(gensym (str "loop-param%" % "-")) (range (count bs)))
        body (reduce (fn [b [p t]] (l/subst-var b p t)) body (map vector bs temps))]
    (reduce (fn [b [t p]] (l/subst-var b t p)) body (map vector temps params))))

(defn- loop-expression [form bindings actual-bindings]
  (let [temps (mapv #(gensym (str "loop-binding%" % "-")) (range (count bindings)))
        form (reduce (fn [f [b t]] (l/subst-var f b t)) form (map vector bindings temps))]
    (reduce (fn [f [t b]] (l/subst-var f t b)) form (map vector temps actual-bindings))))

(defn- infer-type [ast outer]
  (cond
    (= :lit (:op ast)) (let [v (:val ast)] (when (integer? v) (if (neg? v) 'Int 'Nat)))
    (= :ref (:op ast)) (get outer (:name ast))
    (= :invoke (:op ast))
    (let [h (get-in ast [:fn :name])
          ts (map #(infer-type % outer) (:args ast))]
      (when (every? some? ts)
        (cond
          (and (= h 'inc) (= 1 (count ts)) (= 'Nat (first ts))) 'Nat
          (and (= h '+) (every? #{'Nat} ts)) 'Nat
          (every? #{'Nat 'Int} ts) 'Int
          :else nil)))
    :else nil))

(defn- context [params bindings inits sig]
  (let [outer (zipmap params (:params sig))
        types (merge outer (into {} (map (fn [[b init]] [b (infer-type init outer)]) (map vector bindings inits))))
        locals (into (set params) bindings)]
    (assoc (measure/context locals)
           :bound locals
           :values locals
           :value-types types
           :return-type (:ret sig)
           :typed? true)))

(defn- and-form [xs]
  (if (seq xs) (into [:and] xs) true))

(defn- optional [x]
  (if x [x] []))

(defn- nat-facts [types]
  (vec (for [[v t] types :when (= 'Nat t)] [:>= v 0])))

(defn- formula [env form]
  (:form (measure/formula form env)))

(defn- term [env form]
  (:form (measure/term form env)))

(def ^:dynamic *collect-obligations*
  "Build obligation formulas without invoking the solver."
  false)

(defn- guidance [stage]
  (case stage
    "loop invariant fails on entry"
    "Check the initial loop bindings and the invariant clauses that must hold on entry."

    "loop invariant is not preserved"
    "Under the current invariant and loop guard, the `recur` arguments must re-establish the invariant; fix those arguments or the invariant."

    "recur does not decrease the loop measure"
    "Make the first changed measure component nonnegative and strictly smaller, with earlier components unchanged, on this guard path."

    "recur does not keep a Nat binding nonnegative"
    "Change the `recur` argument, or add a guard or invariant clause that proves the new Nat value nonnegative."

    "loop exit does not satisfy :ensures"
    "Inspect the negated loop guard, invariant, return expression, and :ensures; the counterexample does not identify one unique culprit."

    "Simplify the obligation to the documented linear integer fragment."))

(defn- prove [& [stage formula decls model]]
  (if *collect-obligations*
    {:stage stage :formula formula :decls decls :model model}
    (let [r (measure/valid? formula decls)]
      (case (:result r)
        :valid {:formula formula :decls decls :certificate (:certificate r)}
        :invalid (fail! stage (str " is not satisfied; obligation " (pr-str formula)
                                   ". " (guidance stage))
                        (:model r))
        (fail! stage (str " could not be proved: " (:reason r)
                          ". " (guidance stage))
               {})))))

(defn- lex-cases [old new]
  (mapv (fn [k]
          (and-form
            (concat (map (fn [j] [:= (nth old j) (nth new j)]) (range k))
                    [[:>= (nth new k) 0] [:< (nth new k) (nth old k)]])))
        (range (count old))))

(defn- ast-not [test]
  {:op :invoke :fn {:op :ref :name 'not} :args [test]})

(defn- loop-body [if-ast]
  (let [test (:test if-ast)
        then-branch (:then if-ast)
        else-branch (:else if-ast)
        recur? (fn [x] (and (map? x) (= :recur (:op x))))
        in-then? (some recur? (tree-seq coll? seq then-branch))]
    {:test (if in-then? test (ast-not test))
     :exit-test (if in-then? (ast-not test) test)
     :recurred (if in-then? then-branch else-branch)
     :exit-expr (if in-then? else-branch then-branch)}))

(defn- entry-obligation [env invariant-form req]
  (let [hyps (vec (concat (nat-facts (:value-types env)) (optional req)))]
    (prove "loop invariant fails on entry"
           [:=> (and-form hyps) (formula env invariant-form)]
           @(:decls env) {})))

(defn- preservation-obligation [env invariant-form test req recurred actual-bindings recur-args]
  (when recurred
    (let [current-inv (formula env invariant-form)
          test-form (formula env test)
          next-env (assoc env :subst (zipmap actual-bindings recur-args))
          hyps (vec (concat (nat-facts (:value-types env)) (optional req) [current-inv test-form]))]
      (prove "loop invariant is not preserved"
             [:=> (and-form hyps) (formula next-env invariant-form)]
             @(:decls env) {}))))

(defn- termination-obligation [env measures invariant-form test req recurred actual-bindings recur-args]
  (when recurred
    (let [old (mapv #(term env %) measures)
          next-env (assoc env :subst (zipmap actual-bindings recur-args))
          new (mapv #(term next-env %) measures)
          cases (lex-cases old new)
          goal (if (= 1 (count cases)) (first cases) (into [:or] cases))
          current-inv (formula env invariant-form)
          test-form (formula env test)
          hyps (vec (concat (nat-facts (:value-types env)) (optional req) [current-inv test-form]))]
      (prove "recur does not decrease the loop measure"
             [:=> (and-form hyps) goal]
             @(:decls env) {}))))

(defn- nat-preservation-obligation [env invariant-form test req recurred actual-bindings recur-args]
  (when recurred
    (let [next-env (assoc env :subst (zipmap actual-bindings recur-args))
          current-inv (formula env invariant-form)
          test-form (formula env test)
          hyps (vec (concat (nat-facts (:value-types env)) (optional req) [current-inv test-form]))]
      (mapv (fn [[b t]]
              (prove "recur does not keep a Nat binding nonnegative"
                     [:=> (and-form hyps) [:>= (term next-env {:op :ref :name b}) 0]]
                     @(:decls next-env) {}))
            (filter #(= 'Nat (second %)) (:value-types env))))))

(defn- exit-obligation [env ensures-form invariant-form test req exit-expr]
  (when ensures-form
    (let [exit-env (assoc env :subst {'result exit-expr}
                          :values (conj (:values env) 'result)
                          :value-types (assoc (:value-types env) 'result (:return-type env)))
          current-inv (formula env invariant-form)
          test-form (formula env test)
          hyps (vec (concat (nat-facts (:value-types env)) (optional req) [current-inv test-form]))]
      (prove "loop exit does not satisfy :ensures"
             [:=> (and-form hyps) (formula exit-env ensures-form)]
             @(:decls exit-env) {}))))

(defn- check-fn [spec anns contracts]
  (let [{:keys [bindings opts body]} spec
        sig (get anns (:fn spec))
        params (vec (get spec :params))
        raw-bindings (vec (take-nth 2 (second body)))
        loop-ast (lower body (into (set params) raw-bindings))
        actual-bindings (mapv first (:bindings loop-ast))
        env (context params actual-bindings (mapv second (:bindings loop-ast)) sig)
        requires (get-in contracts [(:fn spec) :requires])
        ensures (get-in contracts [(:fn spec) :ensures])
        requires-form (when requires (lower (positional requires params) (set params)))
        invariant-form (lower (positional (:invariant opts) actual-bindings) (into (set params) actual-bindings))
        {:keys [test exit-test recurred exit-expr]} (loop-body (:body loop-ast))
        recur-args (when recurred (:args recurred))
        entry-env (assoc env :subst (zipmap actual-bindings (mapv second (:bindings loop-ast))))
        ensures-form (when ensures (lower (positional ensures (conj params 'result)) (into (set params) actual-bindings)))]
    {:entry (entry-obligation entry-env invariant-form (when requires-form (formula env requires-form)))
     :termination (termination-obligation env (mapv #(lower (loop-expression % bindings actual-bindings) (into (set params) actual-bindings)) (:decreases opts)) invariant-form test (when requires-form (formula env requires-form)) recurred actual-bindings recur-args)
     :preservation (preservation-obligation env invariant-form test (when requires-form (formula env requires-form)) recurred actual-bindings recur-args)
     :nat-preservation (nat-preservation-obligation env invariant-form test (when requires-form (formula env requires-form)) recurred actual-bindings recur-args)
     :exit (exit-obligation env ensures-form invariant-form exit-test (when requires-form (formula env requires-form)) exit-expr)}))

(defn- spec-obligations [specs anns contracts forms]
  (into {}
        (map (fn [spec]
               (let [f (first (filter #(and (seq? %) (= (:fn spec) (second %))) forms))
                     body (first (drop 3 f))]
                 [(:fn spec) (check-fn (assoc spec :body body :params (nth f 2)) anns contracts)]))
             specs)))

(defn check-specs [specs anns contracts forms]
  (spec-obligations specs anns contracts forms))

(defn- law-parts [prop]
  (when-not (and (seq? prop) (= 'forall (first prop)))
    (fail! "loop evidence" " has a non-universal law proposition" {}))
  (loop [p prop, binders []]
    (if (and (seq? p) (= 'forall (first p)))
      (recur (nth p 2) (into binders (partition 2 (second p))))
      {:binders binders :body p})))

(defn- law-contracts [prop target f]
  (let [{:keys [binders body]} (law-parts prop)
        params (mapv first binders)
        implication? (and (seq? body) (= '=> (first body)))
        requires (when implication? (list 'fn params (nth body 1)))
        post (if implication? (nth body 2) body)
        call (apply list (symbol (str target) (str f)) params)
        ensures (list 'fn (conj (vec params) 'result)
                      (walk/postwalk #(if (= call %) 'result %) post))]
    {:param-types (mapv second binders)
     :contracts (cond-> {:ensures ensures}
                  requires (assoc :requires requires))}))

(defn- replay-obligation [expected provided]
  (cond
    (or (nil? expected) (nil? provided)) (= expected provided)
    (vector? expected) (and (vector? provided)
                            (= (count expected) (count provided))
                            (every? true? (map replay-obligation expected provided)))
    :else (and (= (:formula expected) (:formula provided))
               (= (:decls expected) (:decls provided))
               (solve/verify (:formula expected) (:decls expected) (:certificate provided)))))

(defn replay
  "Replay every loop certificate against obligations regenerated from the law
  proposition and implementation form, without running proof search."
  [{:keys [target form spec sig prop certificates]}]
  (try
    (let [f (second form)
          {:keys [contracts param-types]} (law-contracts prop target f)
          expected (when (= param-types (vec (:params sig)))
                     (get (binding [*collect-obligations* true]
                            (spec-obligations [spec] {f sig} {f contracts} [form])) f))]
      (and (map? expected)
           (= (set (keys expected)) (set (keys certificates)))
           (every? true? (map #(replay-obligation (get expected %) (get certificates %))
                              (keys expected)))))
    (catch Throwable _ false)))
