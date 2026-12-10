(ns writ.spec.returns
  "What a step fn's code can return, read from its source without running
  it.  The fn is lowered (writ.lower, through Jolt's own macroexpansion)
  and each return path followed: through if, case, let, do, loop and try,
  into the target's own fns it calls, and through a local to what it was
  bound to.  A path that throws returns nothing.

  Each path ends in one of:

    {:tag :found ...}  a tagged vector, [:found x] or (vector :found x)
    {:plain true ...}  a value that is no tagged vector: a map, a set,
                       nil, a number, a fn
    {:open why ...}    a value the code does not show: an argument, the
                       result of a call writ does not read, a tag that is
                       computed

  and carries :form, the returned form, :when, the tests on the way to
  it, and :in, the target's fn it is in when that is not the step."
  (:require [clojure.string :as str]
            [writ.arity :as arity]
            [writ.book :as book]
            [writ.lower :as l]
            [writ.spec.surface :refer [defn-parts source-url]]))

;; --- the AST back as a form, to name a path -----------------------------------------

(defn form-of
  "Lowered ast as the Clojure form it reads as."
  [ast]
  (case (:op ast)
    :ref (:name ast)
    :lit (let [v (:val ast)] (if (or (symbol? v) (seq? v)) (list 'quote v) v))
    :vec (mapv form-of (:items ast))
    :set (set (map form-of (:items ast)))
    :map (zipmap (map form-of (:keys ast)) (map form-of (:vals ast)))
    :invoke (apply list (form-of (:fn ast)) (map form-of (:args ast)))
    :if (list 'if (form-of (:test ast)) (form-of (:then ast)) (form-of (:else ast)))
    :do (apply list 'do (concat (map form-of (:stmts ast)) [(form-of (:ret ast))]))
    (:let :loop) (list (if (= :let (:op ast)) 'let 'loop)
                       (vec (mapcat (fn [[b i]] [b (form-of i)]) (:bindings ast)))
                       (form-of (:body ast)))
    :recur (apply list 'recur (map form-of (:args ast)))
    :fn (list 'fn (vec (:params ast)) (form-of (:body ast)))
    :case (list 'case (form-of (:scrut ast)) '...)
    (symbol (str "<" (name (or (:op ast) :form)) ">"))))

(defn- negate
  "The test that form is false: (not form), or form when it already is one."
  [form]
  (if (and (seq? form) (= 'not (first form)) (= 2 (count form))) (second form) (list 'not form)))

;; --- following the return paths -------------------------------------------------------

(def ^:private max-calls
  "How deep a path is followed into the target's fns it calls."
  8)

(declare paths)

(defn- leaf [ctx ast m]
  [(merge {:form (form-of ast) :when (:when ctx)} (when (:in ctx) {:in (:in ctx)}) m)])

(defn- vec-paths
  "A returned vector: tagged when its first item is a literal keyword (on
  every path to it), plain when it is no keyword, open when it is
  computed."
  [ctx ast]
  (let [head (first (:items ast))]
    (cond
      (nil? head) (leaf ctx ast {:plain true})
      (and (= :lit (:op head)) (keyword? (:val head))) (leaf ctx ast {:tag (:val head)})
      (= :lit (:op head)) (leaf ctx ast {:plain true})
      :else (for [t (paths (assoc (dissoc ctx :when) :tag-of true) head)]
              (cond (:tag t) (merge {:form (form-of ast) :when (into (vec (:when ctx)) (:when t))}
                                    (when (:in ctx) {:in (:in ctx)})
                                    {:tag (:tag t)})
                    :else (first (leaf ctx ast {:open (str "the tag is computed, "
                                                          (pr-str (form-of head)))})))))))

(defn- call-paths
  "A returned call: a vector built by `vector`, or a fn of the target
  followed into; any other call is open."
  [ctx ast]
  (let [f (:fn ast)
        nm (when (= :ref (:op f)) (:name f))
        bare (when (symbol? nm) (symbol (name nm)))]
    (cond
      (contains? '#{vector clojure.core/vector} nm) (vec-paths ctx {:op :vec :items (:args ast)})
      (and bare (not (contains? (:locals ctx) nm))
           (or (nil? (namespace nm)) (= (namespace nm) (str (:target ctx))))
           (contains? (:defns ctx) bare)
           (not (contains? (:seen ctx) bare))
           (< (count (:seen ctx)) max-calls))
      (let [{:keys [params body]} (get (:defns ctx) bare)]
        (paths (assoc ctx :in bare :seen (conj (:seen ctx) bare) :env {}
                      :locals (set params))
               body))
      :else (leaf ctx ast {:open (str "it is the result of " (pr-str (form-of ast))
                                      ", a call whose result is not read")}))))

(defn- bind
  "ctx with let bindings bs in scope: each name to its init, for a
  returned name to be followed."
  [ctx bs]
  (reduce (fn [c [b init]]
            (if (symbol? b)
              (-> c (assoc-in [:env b] [init (:env c)]) (update :locals disj b))
              c))
          ctx bs))

(defn- unbind
  "ctx with names bound to what the code does not show: params, loop
  bindings."
  [ctx names]
  (-> ctx
      (update :env #(apply dissoc % names))
      (update :locals into names)))

(defn- shown
  "Test ast as a form, a macro's own local (if-let's temp) as what it was
  bound to."
  [ctx ast]
  (let [[init] (when (= :ref (:op ast)) (get (:env ctx) (:name ast)))]
    (if (and init (str/includes? (name (:name ast)) "__"))
      (form-of init)
      (form-of ast))))

(defn- if-paths [ctx {:keys [test then else] :as ast}]
  (cond
    ;; a try: its body and each catch
    (:writ/try? ast) (concat (paths ctx then) (paths ctx else))
    (= :lit (:op test)) (paths ctx (if (:val test) then else))
    :else (let [t (shown ctx test)]
            (concat (paths (update ctx :when (fnil conj []) t) then)
                    (paths (update ctx :when (fnil conj []) (negate t)) else)))))

(defn- case-paths [ctx {:keys [scrut clauses default]}]
  (let [s (form-of scrut)]
    (concat (mapcat (fn [{:keys [test body]}]
                      (paths (update ctx :when (fnil conj []) (list '= s (if (seq? test) (list 'quote test) test))) body))
                    clauses)
            (when default (paths (update ctx :when (fnil conj []) (list 'not (list 'case s '...))) default)))))

(defn- tag-of-leaf
  "A path of the first item of a returned vector: the keyword it is, or
  open."
  [ctx ast]
  (if (and (= :lit (:op ast)) (keyword? (:val ast)))
    [{:tag (:val ast) :when (:when ctx)}]
    [{:open true}]))

(defn- throw? [ast]
  (and (= :invoke (:op ast)) (contains? '#{throw clojure.core/throw} (:name (:fn ast)))))

(defn- end-paths
  "A path's end, ast, that is no branch: nothing for a throw, a tag (in
  a vector's first item) or else the value it returns."
  [ctx ast]
  (cond
    (throw? ast) []
    (:tag-of ctx) (tag-of-leaf ctx ast)
    :else (case (:op ast)
            :vec (vec-paths ctx ast)
            :invoke (call-paths ctx ast)
            :ref (leaf ctx ast {:open (str "it is " (:name ast) ", a value the code is given")})
            (leaf ctx ast {:plain true}))))

(defn paths
  "The return paths of lowered ast, in ctx: {:target :defns :env :locals
  :when :in :seen}, and :tag-of when ast is a returned vector's first
  item, whose paths end in its tags."
  [ctx ast]
  (case (:op ast)
    :if (if-paths ctx ast)
    :do (paths ctx (:ret ast))
    :let (paths (bind ctx (:bindings ast)) (:body ast))
    :loop (paths (unbind ctx (map first (:bindings ast))) (:body ast))
    :recur []
    :case (case-paths ctx ast)
    :ref (if-let [[init env] (get (:env ctx) (:name ast))]
           (paths (assoc ctx :env env) init)
           (end-paths ctx ast))
    (end-paths ctx ast)))

;; --- the target's fns -----------------------------------------------------------------

(defn- lower-defn
  "{:params :body} of defn form f lowered in target's namespace, or nil
  when it is not a fn of one parameter list."
  [target f]
  (let [{:keys [params body]} (defn-parts f)]
    (when (vector? params)
      (let [ast (binding [*ns* (or (find-ns target) *ns*)]
                  (l/lower (list* 'fn params body)))]
        {:params (:params ast) :body (:body ast)}))))

(defn target-defns
  "name -> {:params :body}, lowered, for each defn of target, a
  multi-arity fn's arities by their arity names."
  [target]
  (require target)
  (into {} (for [f (arity/split-forms (book/read-forms (source-url target)) target)
                 :when (and (seq? f) (contains? '#{defn defn-} (first f)))
                 :let [d (try (lower-defn target f) (catch Throwable _ nil))]
                 :when d]
             [(second f) d])))

(defn returns-of
  "The return paths of fn form (fn [params] body), read on its own."
  [form]
  (let [ast (l/lower form)]
    (vec (paths {:locals (set (:params ast)) :defns {} :env {}} (:body ast)))))

(defn step-returns
  "The return paths of step fn step of target, or nil when the target has
  no fn of one parameter of that name.  defns, when given, are the
  target's (target-defns)."
  ([target step] (step-returns target step (target-defns target)))
  ([target step defns]
   (let [nm (if (contains? defns step) step (arity/arity-name step 1))]
     (when-let [{:keys [params body]} (get defns nm)]
       (vec (paths {:target target :defns defns :env {} :locals (set params) :seen #{nm}} body))))))

(defn show-path
  "A return path as text: its form, the fn it is in, and its tests."
  [{:keys [form in] tests :when}]
  (str (pr-str form)
       (when in (str " in `" in "`"))
       (when (seq tests) (str ", when " (str/join " and " (map pr-str tests))))))
