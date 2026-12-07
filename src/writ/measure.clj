(ns writ.measure
  "Translate explicit termination measures to certified linear-integer goals."
  (:require [writ.lower :as l]
            [writ.solve :as solve]))

(defn- fail! [& msg]
  (throw (ex-info (str "Writ: " (apply str msg)) {:writ/error true})))

(defn context
  ([locals] (context locals {}))
  ([locals subst]
   {:bound (set locals) :values (set locals) :binds {} :subst (or subst {}) :decls (atom {})}))

(declare term* formula*)

(defn- declare! [env n kind]
  (swap! (:decls env) assoc n kind)
  n)

(defn- core-head [t env]
  (when (and (= :invoke (:op t)) (= :ref (:op (:fn t))))
    (let [s (:name (:fn t))]
      (when (and (or (nil? (namespace s)) (= "clojure.core" (namespace s)))
                 (not (contains? (:bound env) s)))
        (symbol (name s))))))

(defn- result [env form]
  {:form form :decls @(:decls env)})

(defn- unsupported [t]
  (throw (ex-info (str "Writ: unsupported termination measure form: " (pr-str t)
                       "; use integer parameters and the documented arithmetic fragment")
                  {:writ/error true :measure/unsupported true :form t})))

(defn- aliased [env n]
  (get (:binds env) n))

(defn- typed-ref! [env n kinds label]
  (when (:typed? env)
    (let [t (get (:value-types env) n)]
      (when-not (contains? kinds t)
        (fail! "termination measure parameter `" n "` must be " label ", had " (pr-str t)))))
  n)

(defn- term-ref [t env]
  (let [n (:name t)]
    (cond
      (contains? (:binds env) n) (term* (aliased env n) env)
      (contains? (:subst env) n) (term* (get (:subst env) n) (assoc env :subst {}))
      (contains? (:values env) n)
      (declare! env (typed-ref! env n '#{Nat Int} "an integer parameter (Nat or Int)") :int)
      :else (fail! "termination measure names unknown or non-integer value `" n "`"))))

(defn- let-env [env bindings]
  (reduce (fn [e [b init]]
            (when-not (symbol? b) (unsupported init))
            (-> e (assoc-in [:binds b] init) (update :values conj b)))
          env bindings))

(defn- lit-int? [a]
  (and (= :lit (:op a)) (integer? (:val a))))

(defn- term-mul [args ts]
  (when (= 2 (count args))
    (let [[a b] args
          [ta tb] ts]
      (cond
        (lit-int? a) [:* (:val a) tb]
        (lit-int? b) [:* (:val b) ta]
        :else nil))))

(defn- const-divisor?
  "Whether a two-arg division has a nonzero integer literal divisor, the only
  shape the linear fragment can express."
  [args]
  (and (= 2 (count args))
       (lit-int? (second args))
       (not (zero? (:val (second args))))))

(defn- term-rem [args ts]
  (let [d (:val (second args))]
    [:- (first ts) [:* d [:quot (first ts) d]]]))

(defn- term-invoke [t env]
  (let [h (core-head t env)
        args (:args t)
        ts (map #(term* % env) args)
        one #(first ts)]
    (case h
      + (when (seq ts) (into [:+] ts))
      - (case (count ts) 1 [:neg (one)] (when (seq ts) (into [:-] ts)))
      inc (when (= 1 (count ts)) [:+ (one) 1])
      dec (when (= 1 (count ts)) [:- (one) 1])
      * (term-mul args ts)
      (quot mod) (when (const-divisor? args)
                   [(keyword (name h)) (first ts) (second ts)])
      rem (when (const-divisor? args) (term-rem args ts))
      nil)))

(defn- term* [t env]
  (case (:op t)
    :lit (if (integer? (:val t)) (:val t) (unsupported t))
    :ref (term-ref t env)
    :invoke (or (term-invoke t env) (unsupported t))
    :let (term* (:body t) (let-env env (:bindings t)))
    (unsupported t)))

(defn term [t env]
  (result env (term* t env)))

(defn- comparison [op args env]
  (when (<= 2 (count args))
    (into [op] (map #(term* % env) args))))

(defn- formula-invoke [t env]
  (let [h (core-head t env)
        args (:args t)]
    (case h
      = (comparison := args env)
      not= (when (= 2 (count args)) [:not (comparison := args env)])
      < (comparison :< args env)
      <= (comparison :<= args env)
      > (comparison :> args env)
      >= (comparison :>= args env)
      zero? (when (= 1 (count args)) [:= (term* (first args) env) 0])
      pos? (when (= 1 (count args)) [:> (term* (first args) env) 0])
      neg? (when (= 1 (count args)) [:< (term* (first args) env) 0])
      not (when (= 1 (count args)) [:not (formula* (first args) env)])
      and (when (seq args) (into [:and] (map #(formula* % env) args)))
      or (when (seq args) (into [:or] (map #(formula* % env) args)))
      nil)))

(defn- short-circuit [t env]
  (when (and (= :let (:op t)) (= 1 (count (:bindings t))))
    (let [[[g x]] (:bindings t)
          body (:body t)
          gref? #(and (= :ref (:op %)) (= g (:name %)))]
      (when (= :if (:op body))
        (cond
          (and (gref? (:test body)) (gref? (:else body)))
          [:and (formula* x env) (formula* (:then body) env)]
          (and (gref? (:test body)) (gref? (:then body)))
          [:or (formula* x env) (formula* (:else body) env)])))))

(defn- formula* [t env]
  (cond
    (boolean? t) t
    (= :lit (:op t)) (if (boolean? (:val t)) (:val t) (unsupported t))
    (= :ref (:op t))
    (let [n (:name t)]
      (cond
        (contains? (:binds env) n) (formula* (aliased env n) env)
        (contains? (:subst env) n) (formula* (get (:subst env) n) (assoc env :subst {}))
        (contains? (:values env) n)
        (declare! env (typed-ref! env n '#{Bool} "a Bool precondition parameter") :bool)
        :else (unsupported t)))
    (= :invoke (:op t)) (or (formula-invoke t env) (unsupported t))
    (= :if (:op t)) [:or [:and (formula* (:test t) env) (formula* (:then t) env)]
                     [:and [:not (formula* (:test t) env)] (formula* (:else t) env)]]
    (= :let (:op t)) (or (short-circuit t env)
                         (formula* (:body t) (let-env env (:bindings t))))
    :else (unsupported t)))

(defn formula [t env]
  (result env (formula* t env)))

(defn valid?
  "Return a valid solver result only when its certificate replays."
  [f decls]
  (let [r (solve/valid? f decls {})]
    (if (= :valid (:result r))
      (if (try (solve/verify f decls (:certificate r)) (catch Throwable _ false))
        r
        (fail! "the termination solver returned a certificate that did not replay"))
      r)))


(defn- lower-form [form locals]
  (l/uniquify (binding [l/*locals* locals] (l/lower form))))

(defn- measure-env [params info]
  (let [locals (into (set params) (keys (:binds info)))]
    (assoc (context locals)
           :bound (:bound info)
           :values (into locals (:loops info))
           :binds (:binds info)
           :value-types (:param-types info)
           :typed? true)))

(defn- contract-body [requires params]
  (let [[_ binders body] requires
        temps (mapv (fn [i] (symbol (str "measure-requires%" i))) (range (count binders)))
        body (reduce (fn [b [p t]] (l/subst-var b p t)) body (map vector binders temps))]
    (reduce (fn [b [t p]] (l/subst-var b t p)) body (map vector temps params))))

(defn validate!
  "Reject a malformed or unsupported measure even when the fn never recurses."
  [measures params info]
  (let [params (vec (remove #{'&} params))
        env (measure-env params info)]
    (doseq [m measures]
      (term* (lower-form m (set params)) env))
    nil))

(defn- path-formulas [path env]
  (keep (fn [[t positive?]]
          (try
            (let [f (formula* t env)]
              (if positive? f [:not f]))
            (catch Throwable _ nil)))
        path))

(defn- and-form [fs]
  (if (seq fs) (into [:and] fs) true))

(defn- prove! [nm what f decls params]
  (let [r (valid? f decls)
        model (when (= :invalid (:result r))
                (select-keys (:model r) params))]
    (case (:result r)
      :valid nil
      :invalid (fail! "recursive call to `" nm "` " what
                      (when (seq model) (str "; counterexample " (pr-str model))))
      (fail! "recursive call to `" nm "` " what "; the termination solver could not prove it"
             (when-let [why (:reason r)] (str ": " why))))))

(defn- simple-params [params]
  (let [params (vec (remove #{'&} params))]
    (when-not (every? symbol? params)
      (fail! "explicit termination measures need simple parameter names"))
    params))

(defn- lower-requires [requires params]
  (when-let [body (when requires (contract-body requires params))]
    (lower-form body (set params))))

(defn- nat-param-names [params info]
  (filterv #(= 'Nat (get (:param-types info) %)) params))

(defn- caller-requires
  "The caller's :requires as a formula. A :nat-only check runs without it
  when the solver fragment cannot express it."
  [ast env only]
  (when ast
    (try
      (formula* ast env)
      (catch clojure.lang.ExceptionInfo e
        (if (and (= :nat only) (:measure/unsupported (ex-data e)))
          nil
          (throw e))))))

(defn check-companions!
  "Prove next-entry :requires and Nat preservation for one self-call. `site`
  holds :nm, :params, :args, :info, :path and :requires."
  ([site preserve-nats?]
   (check-companions! site preserve-nats? :all))
  ([{:keys [nm params args info path requires]} preserve-nats? only]
   (let [params (simple-params params)
         requires-ast (lower-requires requires params)
         env (measure-env params info)
         nat-params (nat-param-names params info)
         nat (map (fn [n] [:>= n 0]) nat-params)
         old-requires (caller-requires requires-ast env only)
         hyps (vec (concat nat (path-formulas path env) (when old-requires [old-requires])))
         next-env (assoc env :subst (zipmap params args))]
     (when (and requires-ast (not= :nat only))
       (let [new-requires (formula* requires-ast next-env)]
         (prove! nm (str "does not preserve its :requires " (pr-str (nth requires 2)))
                 [:=> (and-form hyps) new-requires] @(:decls env) params)))
     (when (and preserve-nats? (not= :requires only))
       (doseq [p nat-params
               :let [i (first (keep-indexed #(when (= p %2) %1) params))
                     actual (term* (nth args i) env)]]
         (prove! nm (str "does not keep Nat parameter `" p "` nonnegative")
                 [:=> (and-form hyps) [:>= actual 0]] @(:decls env) params)))
     nil)))

(defn check!
  "Prove one explicit-measure self-call under its arithmetic path. `site`
  holds :nm, :measures, :params, :args, :info, :path and :requires."
  [{:keys [nm measures params args info path requires] :as site} preserve-nats?]
  (let [params (simple-params params)
        old-asts (mapv #(lower-form % (set params)) measures)
        requires-ast (lower-requires requires params)
        env (measure-env params info)
        nat (map (fn [n] [:>= n 0]) (nat-param-names params info))
        old-requires (when requires-ast (formula* requires-ast env))
        hyps (vec (concat nat (path-formulas path env) (when old-requires [old-requires])))
        old (mapv #(term* % env) old-asts)
        next-env (assoc env :subst (zipmap params args))
        new (mapv #(term* % next-env) old-asts)
        cases (mapv (fn [k]
                      (and-form
                        (concat (map (fn [j] [:= (nth old j) (nth new j)]) (range k))
                                [[:>= (nth new k) 0] [:< (nth new k) (nth old k)]])))
                    (range (count old)))]
    (check-companions! (assoc site :params params) preserve-nats?)
    (prove! nm (str "does not decrease " (pr-str measures)
                    "; substituted measure " (pr-str new))
            [:=> (and-form hyps) (if (= 1 (count cases)) (first cases) (into [:or] cases))]
            @(:decls env) params)
    nil))
