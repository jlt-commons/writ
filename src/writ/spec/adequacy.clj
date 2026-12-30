(ns writ.spec.adequacy
  "Adequacy: does the spec pin the code down?  Each signed fn is swapped
  for impostors and mutants, and one that every law still accepts is a gap
  in the spec."
  (:require [clojure.string :as str]
            [writ.arity :as arity]
            [writ.book :as book]
            [writ.pattern :as p]
            [writ.check :as ck]
            [clojure.test.check.generators :as gen]
            [writ.spec.check-scope :as scope]
            [writ.spec.state-search :as ss]
            [writ.spec.surface :refer [defn-parts source-url]]
            [writ.spec.prop :refer [conforms? plain quant?]]
            [writ.spec.gen :refer [draw par-map type->gen]]
            [writ.spec.laws :refer [eval-in holds leading-foralls]]
            [writ.spec.static :refer [static-check]]))

;; --- adequacy: does the spec pin the code down? ------------------------------

(defn- other-value
  "A fn from a result to a different value of type `ret`, or nil when the
  type has only one value.  Types with no perturbation of their own take
  the first of a few generated values that differs from the result."
  [ret tenv seed]
  (let [h (if (seq? ret) (first ret) ret)]
    (case h
      (Nat Int) inc
      Bool not
      String #(str % "x")
      (Unit Any) nil
      (let [g (type->gen ret tenv)
            cands (distinct (map #(gen/generate g (* 3 %) (+ seed %)) (range 8)))]
        (when (next cands)
          (fn [r] (or (first (remove #(= r %) cands)) r)))))))

(defn- pinned-args
  "{i #{values}} for each argument position of `f` that every law calls it
  with a literal at: the laws say what `f` does there and nowhere else.
  Empty when some law uses `f` as a value rather than calling it, since
  then its arguments cannot be read off the law."
  [props f n]
  (let [forms (mapcat #(tree-seq coll? seq %) props)
        calls (filter #(and (seq? %) (= f (first %))) forms)
        lit? #(or (number? %) (string? %) (keyword? %) (char? %) (boolean? %) (nil? %))]
    (if (or (empty? calls) (not= (count calls) (count (filter #{f} forms))))
      {}
      (into {} (for [i (range n)
                     :let [as (map #(nth % (inc i) :writ.spec/none) calls)]
                     :when (every? #(and (not= :writ.spec/none %) (lit? %)) as)]
                 [i (set as)])))))

(defn- perturbed-impostor
  "The impostor that returns the real result passed through f."
  [desc f]
  {:desc desc :kind :perturbed
   :make (fn [real] (fn [& args] (f (apply real args))))})

(defn- collection-perturbations
  "The real result of collection head h changed a little: reversed, an
  element dropped, or el added when there is one."
  [h el]
  (case h
    List (cond-> [(perturbed-impostor "returns the real result reversed" reverse)
                  (perturbed-impostor "returns the real result without its first element" rest)
                  (perturbed-impostor "returns the real result without its last element" #(or (butlast %) ()))]
           (some? el) (conj (perturbed-impostor (str "returns the real result with " (pr-str el) " added") #(cons el %))))
    Vec (cond-> [(perturbed-impostor "returns the real result reversed" #(vec (reverse %)))
                 (perturbed-impostor "returns the real result without its first element" #(vec (rest %)))
                 (perturbed-impostor "returns the real result without its last element" #(vec (butlast %)))]
          (some? el) (conj (perturbed-impostor (str "returns the real result with " (pr-str el) " added") #(conj (vec %) el))))
    Set (cond-> [(perturbed-impostor "returns the real result without one of its elements" #(if (seq %) (disj % (first (sort-by pr-str %))) %))]
          (some? el) (conj (perturbed-impostor (str "returns the real result with " (pr-str el) " added") #(conj (set %) el))))))

(defn- result-perturbations
  "The real result, changed a little: the mistakes that keep its type --
  one off, an element dropped or added, a field changed."
  [ret tenv seed other]
  (let [h (if (seq? ret) (first ret) ret)
        el (when (and (seq? ret) (contains? '#{List Vec Set} h))
             (try (gen/generate (type->gen (second ret) tenv) 3 seed) (catch Throwable _ nil)))]
    (case h
      Nat [(perturbed-impostor "returns one more than the real result" inc)
           (perturbed-impostor "returns one less than the real result (one more at 0)" #(if (pos? %) (dec %) 1))]
      Int [(perturbed-impostor "returns one more than the real result" inc)
           (perturbed-impostor "returns one less than the real result" dec)]
      Bool [(perturbed-impostor "returns the opposite of the real result" not)]
      String [(perturbed-impostor "returns the real result with a character appended" #(str % "x"))]
      (List Vec Set) (collection-perturbations h el)
      (if (and (map? ret) (seq ret) (every? keyword? (keys ret)))
        ;; a record: each field, changed alone
        (vec (for [[k kt] (sort-by (comp str key) ret)
                   :let [o (other-value (plain kt) tenv seed)]
                   :when o]
               (perturbed-impostor (str "returns the real result with its " k " changed")
                                   #(if (map? %) (update % k o) %))))
        (when other [(perturbed-impostor "returns a different value than the real result" other)])))))

(defn- off-pin-impostors
  "For each argument pins fixes to a set of literals, the impostor that
  returns the real result on those literals and other's change of it
  everywhere else.  A Bool pinned to both its values is not pinned."
  [sig pins other arg-name]
  (for [[i vs] (sort-by key pins)
        :when (not (and (= 'Bool (plain (nth (:params sig) i nil)))
                        (= #{true false} vs)))
        :let [shown (str/join ", " (map pr-str (sort-by (fn [v] [(if (number? v) 0 1)
                                                                 (if (number? v) v 0)
                                                                 (pr-str v)])
                                                        vs)))
              vs (vec vs)]]
    {:desc (str "returns a different value whenever `" (arg-name i)
                "` is not one of " shown)
     :kind :off-pin
     :make (fn [real]
             (fn [& args]
               (let [r (apply real args)]
                 (if (some #(= % (nth args i)) vs) r (other r)))))}))

(defn impostors
  "Well-typed stand-ins for fn `nm` with signature `sig`: {:desc :kind
  :make}, where (make real-fn) is the impostor.  Constants of the return
  type, each argument of the return type passed through, the real result
  perturbed, and -- for each argument `pins` fixes to a set of literals --
  the real result on those literals and a different one everywhere else.
  A spec that means something rejects every one of them."
  [nm sig argn tenv seed & [pins]]
  (let [ret (plain (:ret sig))
        g (type->gen ret tenv)
        consts (distinct [(gen/generate g 0 seed) (gen/generate g 5 (inc seed))])
        other (other-value ret tenv seed)
        arg-name #(nth argn % (str "arg" %))]
    (concat
      (for [v consts]
        {:desc (str "always returns " (pr-str v)) :kind :constant :make (fn [_] (fn [& _] v))})
      (keep-indexed (fn [i t]
                      (when (= (plain t) ret)
                        {:desc (str "returns its argument `" (arg-name i) "` unchanged")
                         :kind :pass-through
                         :make (fn [_] (fn [& args] (nth args i)))}))
                    (:params sig))
      (result-perturbations ret tenv seed other)
      (when other
        (off-pin-impostors sig pins other arg-name)))))

(def ^:private swaps
  "What a mutant puts in place of an operator: the mistake a slip of the
  hand makes."
  '{< <=, <= <, > >=, >= >, = not=, not= =, inc dec, dec inc, + -, - +, and or, or and,
    first last, rest butlast, pos? neg?, zero? pos?, empty? seq, max min, min max})

(defn- mutation-sites
  "The places in form a mutant changes, as [path replacement desc]: an
  operator swapped, an integer one off, an if's branches swapped.  A
  quoted form is data, and is left alone."
  [form]
  (letfn [(sites [f path parent]
            (cond
              (and (seq? f) (= 'quote (first f))) []
              (seq? f)
              (let [[h & args] f]
                (concat
                  (when-let [r (and (symbol? h) (get swaps (symbol (name h))))]
                    [[(conj path 0) r (str "uses `" r "` for `" h "` in " (pr-str f))]])
                  (when (and (contains? '#{if clojure.core/if} h) (= 4 (count f)))
                    [[path (list h (nth f 1) (nth f 3) (nth f 2)) (str "swaps the branches of " (pr-str f))]])
                  (mapcat (fn [i x] (sites x (conj path i) f)) (range 1 (count f)) args)))
              (vector? f) (mapcat (fn [i x] (sites x (conj path i) f)) (range) f)
              (and (integer? f) (not (boolean? f)))
              (for [x [(inc f) (dec f)]]
                [path x (str "has " x " for " f (when parent (str " in " (pr-str parent))))])
              :else []))]
    (sites form [] nil)))

(defn- put-at
  "form with the part at path replaced by x; lists stay lists."
  [form path x]
  (if (empty? path)
    x
    (let [[i & more] path
          v (vec form)
          v (assoc v i (put-at (nth v i) more x))]
      (if (vector? form) v (with-meta (apply list v) (meta form))))))

(defn- mutant-static-ok?
  "Does writ's static check pass defn f of nm with its body body*, and
  certify outright that it terminates?  A mutant whose termination rests
  on laws still to prove may not terminate, and running it could hang."
  [e f nm params body*]
  (let [f* (apply list (concat (take-while #(not= params %) f) [params] body*))
        s (static-check (assoc e :writ.spec/forms-override {nm f*}))]
    (and (:ok s)
         (not-any? #(= nm (:fn %)) (:decreases-obligations s)))))

(defn- run-caught
  "{:ok result} of g on args, or ::threw."
  [g args]
  (try {:ok (apply g args)} (catch Throwable _ :writ.spec/threw)))

(defn- mutant-differs
  "The first of 200 drawn inputs on which g and the real fn differ, as
  {param value} with the arguments in order under ::args in its meta;
  nil when none does, or when the params have no generators."
  [ctx sig params seed gens real g]
  (when gens
    (first (for [i (range 200)
                 :let [args (map-indexed (fn [j t] (draw ctx t (mod i 20) (+ seed i (* 31 j)))) (:params sig))]
                 :when (not= (run-caught real args) (run-caught g args))]
             (with-meta (zipmap (map-indexed (fn [i _] (nth params i (symbol (str "arg" i)))) (:params sig)) args)
               {:writ.spec/args (vec args)})))))

(defn- eval-mutant
  "The fn nm of params with body body*, evaluated in target; nil when it
  does not compile."
  [target nm params body*]
  (try (binding [*ns* (the-ns target)]
         (eval (list* 'fn nm params body*)))
       (catch Throwable _ nil)))

(defn- mutant-impostor
  "Mutant g as an impostor, when differ finds an input that tells it
  from the real fn."
  [g desc differ]
  (when-let [d (differ g)]
    {:desc (str desc ", and it differs from the real fn on " (pr-str d))
     :kind :mutant
     :args (:writ.spec/args (meta d))
     :make (fn [_] g)}))

(defn mutants
  "Mutants of signed fn nm, as impostors: its source changed at one place,
  kept only when writ's static check still passes it -- so it is
  well-typed and terminates -- and when some input tells it from the
  real fn, which :distinguish holds.  A mutant no input tells apart is the
  same fn, and never a gap.  At most budget of them."
  [e target nm sig ctx seed budget]
  (let [forms (book/read-forms (source-url target))
        f (first (filter #(and (ck/defn-form? %) (= nm (second %))) forms))
        {:keys [params body]} (when f (defn-parts f))]
    (when (and f (vector? params))
      (let [gens (try (mapv #(type->gen % (:tenv ctx)) (:params sig)) (catch Throwable _ nil))
            real @(ns-resolve (the-ns target) nm)
            differ #(mutant-differs ctx sig params seed gens real %)]
        (->> (mutation-sites (vec body))
             (take (* 4 budget))
             (keep (fn [[path x desc]]
                     (let [body* (seq (put-at (vec body) path x))]
                       (when (mutant-static-ok? e f nm params body*)
                         (some-> (eval-mutant target nm params body*)
                                 (mutant-impostor desc differ))))))
             (take budget))))))

(defn- holds-sampled?
  "Does `prop` hold on `n` deterministic samples?  Existentials never
  reject an impostor; a law's own failure is what adequacy looks for."
  [ctx prop n seed]
  (let [[bs body] (leading-foralls prop)]
    (cond
      (and (empty? bs) (not (quant? body)))
      (not= :fail (:result (holds (assoc ctx :vars []) body {})))

      (empty? bs) true

      :else
      (let [vars (mapv first bs)
            ctx* (assoc ctx :vars vars)]
        ;; each variable its own seed: with one seed, two variables of a
        ;; type get the same value every time, and a law relating them
        ;; never sees them differ
        (and (every? (fn [i]
                       (not= :fail (:result (holds ctx* body
                                                   (zipmap vars (map-indexed
                                                                  (fn [j [_ t]] (draw ctx t (mod i 30)
                                                                                          (+ seed i (* 7919 j))))
                                                                  bs))))))
                     (range n))
             ;; the inputs the solver found to meet a hypothesis no sample meets
             (every? #(not= :fail (:result (holds ctx* body %))) (:writ.spec/witness (meta prop))))))))

(defn- match-arg
  "The law variables argument form f pins when the call is made at value
  v, added to m, or nil when f cannot give v: a variable is v (the same v
  wherever it appears), a vector literal is a vector of as many, each
  part matched, a literal is itself, and an expression of none of the
  law's variables is any value."
  [f v vars m]
  (cond
    (contains? vars f) (p/bind m f v)
    (vector? f) (when (vector? v) (p/match-parts #(match-arg %1 %2 vars %3) f v m))
    (or (keyword? f) (number? f) (string? f) (nil? f) (boolean? f) (char? f)) (when (= f v) m)
    (and (seq? f) (= 'quote (first f))) (when (= (second f) v) m)
    (not-any? vars (tree-seq coll? seq f)) m
    :else nil))

(defn pin-sites
  "The calls of fn qnm in law prop at which the law can be run at given
  arguments of qnm: each as a fn of the arguments to the law variables
  they pin, or nil where that call cannot be made at them.  A call whose
  arguments are the law's variables, or are built of them,
  (size [:add a b]), at [:add [:num 1] [:var :x]] pins a and b."
  [prop qnm n]
  (let [[bs body] (leading-foralls prop)
        vars (set (map first bs))]
    (vec (for [forms (distinct
                       (for [c (tree-seq coll? seq body)
                             :when (and (seq? c) (= qnm (first c)) (= n (count (rest c))))
                             :let [forms (vec (rest c))]
                             :when (some #(some vars (tree-seq coll? seq %)) forms)
                             :when (every? #(or (contains? vars %) (vector? %)
                                                (not-any? vars (tree-seq coll? seq %)))
                                           forms)]
                         forms))]
             (fn [args]
               (let [m (reduce (fn [m [f a]] (or (match-arg f a vars m) (reduced nil)))
                               {} (map vector forms args))]
                 (when (seq m) m)))))))

(defn- rejects-at?
  "Does law prop fail when run with fn qnm's arguments set to args, at a
  call that takes them straight from the law's variables, the law's
  other variables drawn n times?  A pinned value its variable's type
  does not take is no input of the law."
  [ctx prop qnm args n seed]
  (let [[bs body] (leading-foralls prop)
        vars (mapv first bs)
        types (into {} bs)
        ctx* (assoc ctx :vars vars)]
    (boolean
      (some (fn [site]
              (let [pinned (site args)]
                (when (and pinned (every? (fn [[v x]] (conforms? (get types v) x (:tenv ctx))) pinned))
                  (let [rest-bs (remove #(contains? pinned (first %)) bs)]
                    (some (fn [i]
                            (= :fail (:result
                                       (holds ctx* body
                                              (merge (zipmap (map first rest-bs)
                                                             (map-indexed (fn [j [_ t]] (draw ctx t (mod i 30) (+ seed i (* 7919 j))))
                                                                          rest-bs))
                                                     pinned)))))
                          (range n))))))
            (pin-sites prop qnm (count args))))))

(defn rejects-at-env
  "Where law prop fails with fn qnm's arguments set to args, its other
  variables drawn n times: {:env :detail}, or nil."
  [ctx prop qnm args n seed]
  (let [[bs body] (leading-foralls prop)
        vars (mapv first bs)
        types (into {} bs)
        ctx* (assoc ctx :vars vars)]
    (first
      (for [site (pin-sites prop qnm (count args))
            :let [pinned (site args)]
            :when (and pinned (every? (fn [[v x]] (conforms? (get types v) x (:tenv ctx))) pinned))
            :let [rest-bs (remove #(contains? pinned (first %)) bs)]
            i (range n)
            :let [env (merge (zipmap (map first rest-bs)
                                     (map-indexed (fn [j [_ t]] (draw ctx t (mod i 30) (+ seed i (* 7919 j))))
                                                  rest-bs))
                             pinned)
                  h (holds ctx* body env)]
            :when (= :fail (:result h))]
        {:env env :detail (:detail h)}))))

(def ^:dynamic *stand-ins*
  "var -> the fn a stand-in puts in its place, on this thread: a var
  adequacy dispatches calls it while it judges stand-ins, so threads judge
  different ones at once."
  {})

(defn- dispatching
  "In place of fn real at var v: the stand-in this thread has for v, or real."
  [v real]
  (fn [& args]
    (if-let [g (get *stand-ins* v)]
      (apply g args)
      (apply real args))))

(def ^:dynamic *named-only*
  "When true, adequacy judges only the implementations the spec rejects:
  the stand-ins are off, but what the spec names as wrong is not."
  false)

(defn named-wrong
  "fn name -> the stand-ins the spec's `rejects` name for it: each the
  wrong implementation, evaluated in the spec namespace."
  [e spec-ns]
  (reduce (fn [m {f :fn impl :impl}]
            (let [g (binding [*ns* (the-ns spec-ns)] (eval impl))]
              (update m f (fnil conj [])
                      {:desc (str "is the implementation the spec rejects, " (pr-str impl))
                       :kind :named-wrong
                       :make (fn [_] g)})))
          {} (:rejects e)))

(declare adequacy*)

(defn- fn-var
  "[var n] of signed fn nm of target: its var, and n nil -- or, for an
  arity f%n of a multi-arity fn, f's var and n."
  [target nm]
  (let [v (ns-resolve (the-ns target) nm)]
    (if (var? v)
      [v nil]
      (let [[b n] (arity/split-name nm)
            bv (when b (ns-resolve (the-ns target) b))]
        (when (var? bv) [bv n])))))

(defn- through-var
  "Multi-arity fn nm of target, rebuilt from its source as a fn with no
  name of its own, so a call of one of its arities from another goes
  through its var -- and so to a stand-in there -- as Clojure's defn
  compiles it; nil when its source cannot be read so."
  [target nm]
  (try
    (when-let [as (some #(when (and (ck/defn-form? %) (= nm (second %))) (arity/arities-of %))
                        (book/read-forms (source-url target)))]
      (binding [*ns* (the-ns target)]
        (eval (cons 'fn (for [[ps body] as] (cons ps body))))))
    (catch Throwable _ nil)))

(defn- one-arity
  "A stand-in's make, for arity n of a multi-arity fn: the stand-in
  answers calls of n arguments, the fn it is made from the rest -- whose
  code, calling arity n, calls the stand-in."
  [make n]
  (fn [base]
    (let [s (make base)]
      (fn [& a] (apply (if (= n (count a)) s base) a)))))

(def ^:dynamic *target-originals*
  "Uninstrumented target fns available while adequacy judges stand-ins."
  {})

(defn adequacy
  "Swap each signed public fn for its impostors, and run every law against
  each.  The impostors of every fn are judged at once, each on its own
  thread's view of the fns.  Returns, per fn, [{:fn f :laws n :rejected
  [impostor] :survivors [desc]}]: a survivor is a gap in the spec."
  [ctx target fns anns props {:keys [trials seed]} & [extra]]
  (let [rebuilt (memoize #(through-var target %))
        vars (into {} (for [nm fns
                            :let [[v n] (fn-var target nm)]
                            ;; a multimethod is no fn?, but is called as one
                            :when (and (var? v) (ifn? @v))
                            :let [own (when n (rebuilt (first (arity/split-name nm))))]]
                        [nm [v (or own @v) (or own (get *target-originals* v @v))]]))
        ;; the arities of one fn share its var: dispatched once
        installs (distinct (for [[_ [v current]] vars] [v current]))]
    (try
      (doseq [[v current] installs] (alter-var-root v (constantly (dispatching v current))))
      (adequacy* {:ctx ctx :target target :fns fns :anns anns :props props
                  :trials trials :seed seed :extra extra :vars vars})
      (finally
        (doseq [[v current] installs] (alter-var-root v (constantly current)))))))

(defn- standin-judges
  "The laws that judge stand-in imp.  A stand-in off an example is judged
  by the other laws: the example's own law rejects it, and says nothing
  of them."
  [props imp]
  (if (= :off-example (:kind imp)) (remove #(:writ.spec/example (meta %)) props) props))

(defn- standin-verdict
  "Do the laws that judge stand-in imp all hold with s* in v's place:
  sampled, and run at the arguments imp names, if any?  In a scope of its
  own, as a check of other code: a search kept from the real fn's runs, or
  another stand-in's, says nothing of this one's."
  [{:keys [ctx props trials seed]} v qnm imp s*]
  (let [judges (standin-judges props imp)]
    (binding [*stand-ins* {v s*}]
      (scope/within
        (ss/with-samples seed
          (fn []
            (and (every? #(holds-sampled? ctx % trials seed) judges)
                 (not (and (:args imp)
                           (some #(rejects-at? ctx % qnm (:args imp) 10 seed) judges))))))))))

(defn- standin-survives?
  "Does stand-in imp of fn entry f survive the laws, so that it shows a
  gap in them?  A mutant is told apart at the input that shows it: when
  the samples miss it, each law that calls the fn on its own variables
  is run there, so a survivor is a gap in the laws, not in the data."
  [job {:keys [v real baseline qnm]} imp]
  (try
    (let [s ((:make imp) (if (= :mutant (:kind imp)) real baseline))
          calls (atom [])
          s* (fn [& a]
               (let [x (apply s a)]
                 (swap! calls conj [a x])
                 x))
          verdict (standin-verdict job v qnm imp s*)
          ;; compare after restoring ordinary dispatch, so a recursive
          ;; baseline cannot re-enter the stand-in
          differed (and verdict
                        (some (fn [[a x]]
                                (not= x (try (apply baseline a) (catch Throwable _ :writ.spec/threw))))
                              @calls))]
      (and verdict
           ;; one off the laws' pins differs where they do not
           ;; look, and that is the gap it shows
           ;; and one no law calls is a gap of the plainest kind
           (or (some? (:args imp)) (contains? #{:off-pin :off-example :named-wrong} (:kind imp))
               differed (empty? @calls))))
    (catch Throwable _ false)))

(defn- example-standin
  "A stand-in for fn nm off example law p, written in namespace sns: it
  agrees with the real fn except at the example's arguments, where it
  returns (other out); nil when that is out itself or the example cannot
  be read."
  [nm other [p {forms :args sns :spec-ns}]]
  ;; an example may name the spec's own values
  ;; or call the target, (example f [(g sample)]
  ;; ...): the stand-in is off at what they are,
  ;; read from the law, whose names are qualified
  (let [[_ call out] p
        vs (try (mapv #(eval-in sns %) (cons out (rest call)))
                (catch Throwable _ nil))]
    (when vs
      (let [[out & args] vs, args (vec args), wrong (other out)]
        (when (not= wrong out)
          {:desc (str "agrees with the real fn except at " (pr-str (list* nm forms))
                      ", where it returns " (pr-str wrong) " -- the example says "
                      (pr-str out) ", and no other law says what `" nm "` returns there")
           :kind :off-example
           :args args
           :make (fn [real] (fn [& a] (if (= (vec a) args) wrong (apply real a))))})))))

(defn- off-example-standins
  "A stand-in for fn nm, of signature sig, off each example law of it."
  [{:keys [ctx props seed]} nm sig]
  (let [ret (plain (:ret sig))
        other (other-value ret (:tenv ctx) seed)]
    (when other
      (keep #(example-standin nm other %)
            (keep #(let [x (:writ.spec/example (meta %))]
                     (when (= nm (:fn x)) [% x]))
                  props)))))

(defn- standin-gap
  "What surviving stand-in imp of fn nm says is missing from the laws."
  [props nm qnm imp]
  (if (and (:args imp) (not= :off-example (:kind imp)))
    (str (:desc imp)
         (if (some #(seq (pin-sites % qnm (count (:args imp)))) props)
           ", and no law tells it apart, even run there"
           (str ", and no law calls `" nm "` on its own variables, so none could be run there")))
    (:desc imp)))

(defn- fn-standins
  "Signed fn nm, as adequacy judges it: its var, the real fn and the
  baseline a stand-in is made from, its qualified name, and its
  stand-ins."
  [{:keys [ctx target anns props seed extra vars] :as job} nm]
  (let [[v n] (fn-var target nm)
        real (or (second (get vars nm)) @v)
        baseline (or (nth (get vars nm) 2) real)
        sig (get anns nm)
        k (count (:params sig))
        argn (vec (take k (or (first (filter #(= k (count %)) (:arglists (meta v))))
                              (first (:arglists (meta v))))))
        ;; the laws call an arity by its fn's name
        qnm (symbol (name target) (name (if n (first (arity/split-name nm)) nm)))
        pins (pinned-args props qnm k)
        off-examples (off-example-standins job nm sig)
        imps (if *named-only*
               (vec (filter #(= :named-wrong (:kind %)) (when extra (extra nm sig))))
               (vec (concat (impostors nm sig argn (:tenv ctx) seed pins)
                            off-examples
                            (when extra (extra nm sig)))))
        imps (if n (mapv #(update % :make one-arity n) imps) imps)]
    {:nm nm :v v :real real :baseline baseline :qnm qnm :imps imps}))

(defn- warm-draws
  "Draw the values every stand-in is judged on, first and at once: judged
  at once, the stand-ins would all wait on the same draw."
  [{:keys [ctx props trials seed]}]
  (par-map (fn [[t size sd]] (try (draw ctx t size sd) (catch Throwable _ nil)))
           (distinct (for [p props
                           :let [[bs] (leading-foralls p)]
                           i (range trials)
                           [j [_ t]] (map-indexed vector bs)]
                       [t (mod i 30) (+ seed i (* 7919 j))]))))

(defn- verdicts-by-fn
  "The flat verdicts, split into one vector per fn entry, by its count of
  stand-ins."
  [verdicts per-fn]
  (loop [vs verdicts, fs per-fn, out []]
    (if-let [f (first fs)]
      (let [n (count (:imps f))]
        (recur (drop n vs) (rest fs) (conj out (vec (take n vs)))))
      out)))

(defn- credit-standin
  "done, with each law about fn v not credited yet that, on its own,
  tells rejected stand-in imp apart; reduced once every law is."
  [{:keys [ctx trials seed]} v real about done imp]
  (let [open (remove #(or (nil? (:writ.spec/law (meta %))) (contains? done (:writ.spec/law (meta %))))
                     about)]
    (if (empty? open)
      (reduced done)
      (try
        (binding [*stand-ins* {v ((:make imp) real)}]
          (into done (keep #(when-not (holds-sampled? ctx % trials seed)
                              (:writ.spec/law (meta %)))
                           open)))
        (catch Throwable _ done)))))

(defn- adequacy-row
  "Adequacy's report on fn entry f, whose stand-ins got verdicts vs."
  [{:keys [props] :as job} {:keys [nm v real qnm imps]} vs]
  (let [{survived true rejected false} (group-by first (map vector vs imps))
        survived (map second survived)
        rejected (map second rejected)
        ;; which laws, each on its own, tell some stand-in apart: a
        ;; law that tells none says no more than the types do
        about (filter #(some #{qnm} (tree-seq coll? seq %)) props)
        credited (reduce #(credit-standin job v real about %1 %2) #{} rejected)]
    {:fn nm
     :laws (count about)
     :about (set (keep #(:writ.spec/law (meta %)) about))
     :credited credited
     :impostors (+ (count rejected) (count survived))
     :rejected (mapv #(dissoc % :make :args) rejected)
     :survivors (mapv #(standin-gap props nm qnm %) survived)}))

(defn- adequacy*
  "Adequacy over job, {:ctx :target :fns :anns :props :trials :seed :extra
  :vars}, once each fn of vars dispatches to this thread's stand-in."
  [{:keys [fns] :as job}]
  (let [per-fn (mapv #(fn-standins job %) fns)
        _ (warm-draws job)
        ;; every stand-in of every fn, judged at once
        verdicts (par-map (fn [[i imp]] (standin-survives? job (nth per-fn i) imp))
                          (for [[i f] (map-indexed vector per-fn), imp (:imps f)] [i imp]))
        verdicts (verdicts-by-fn verdicts per-fn)]
    (mapv #(adequacy-row job %1 %2) per-fn verdicts)))
