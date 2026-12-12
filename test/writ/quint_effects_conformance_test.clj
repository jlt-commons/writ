(ns writ.quint-effects-conformance-test
  "Quint's effect tests as writ conformance tests: the cases of quint/test/effects
  (inferrer.test.ts, modeChecker.test.ts, MultipleUpdatesChecker.test.ts,
  NondetChecker.test.ts; Copyright 2022 Informal Systems, Apache-2.0), each Quint
  definition translated to a Clojure fn over the state vars x, y and channel
  (writ.spec-demo.quint-effects) and its expected effect to what writ infers of the fn
  (writ.spec.behaviour-vars/step-effects: the vars it reads, the vars it updates and how
  many times on its longest path, and its mode, :pure, :view or :action) or to what writ
  refuses.

  Where writ means something else than Quint the test asserts writ's meaning and says
  why:

  - Quint allows one update of a var per step (QNT202); a Clojure step may update a var
    several times, each update over the value the one before left (sequential
    composition, as the state-passing model reads it), and writ counts them.
  - Quint requires every branch of an action to update the same vars; in writ a var a
    branch does not update keeps its value (a frame), so such branches are accepted.
  - Quint's actions are booleans its `and`, `or` and `not` may not combine; Clojure's
    `and` and `or` are evaluation in order, so writ reads them as the code runs.
  - Quint's modes are declared (pure def, def, action, ...) and checked; writ infers a
    step's mode and the only declaration it checks it against is a `changes` frame, which
    bounds what a step may update (a frame of no vars declares a view).

  The Quint cases writ has no counterpart for (temporal formulas and fairness, `nondet`,
  effect unification, instances' constant overrides, operator qualifiers of vals and
  defs) are listed in bd writ-c7d.15."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.lean.clj-model.laws :as ml]
            [writ.lean.clj-model.state :as st]
            [writ.spec :as spec]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.vars :as sv]
            [writ.spec-demo.quint-effects :as qe]))

(def ^:private steps
  '[assign-x and-x and-consts fold-x fold-x-local let-in constants op-constant underscore
    apply-g apply-g-twice nested-defs min-by cool-action foo-1356 map-assign f-id returns-op
    match-update inc-x dec-x not-pos pick inc-or-true plus-x ident not-y x-plus-1 nested-read
    poly map-f nested-param tuples-in guarded-assign either-assign negated-assign exists-assign
    set-of-action my-not not-of-action and-in-any my-exists my-forall assign-xy assign-xyy
    assign-xxx inc-x-twice])

(def ^:private n (atom 0))

(defn- load-spec
  "A fresh behaviour spec of writ.spec-demo.quint-effects, every fn of `steps` a step, over
  the vars x, y and channel, with the extra forms; its name."
  [& forms]
  (let [nm (symbol (str "writ.quint-effects-conformance-test.s" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (doseq [f (list* (list 'ns nm '(:require [writ.spec :refer [spec graph vars changes at ensures]]))
                       '(spec writ.spec-demo.quint-effects {:in {:p Any} :out {:done Any}})
                       (cons 'graph (mapcat (fn [s] [s {:ok :done}]) steps))
                       '(vars {x Int, y Boolean, channel Int})
                       forms)]
        (eval f)))
    nm))

(def ^:private fx (delay (let [nm (load-spec)] (bvars/step-effects (get @spec/registry nm)))))

(defn- effect [step] (get @fx step))

(defn- errors [& forms]
  (let [nm (apply load-spec forms)]
    (bvars/var-errors nm (get @spec/registry nm))))

(def ^:private pure {:reads #{} :updates {} :mode :pure})
(defn- reads [& vs] {:reads (set vs) :updates {} :mode :view})

;; --- inferrer.test.ts -----------------------------------------------------------------------

(deftest inferrer
  (testing "infers simple operator effect: def a(p) = x' = p"
    (is (= {:reads #{} :updates '{x 1} :mode :action} (effect 'assign-x))))
  (testing "infers application of multiple arity operators: and(p, x), and(p, 1, 2)"
    (is (= (reads 'x) (effect 'and-x)))
    (is (= pure (effect 'and-consts))))
  (testing "infers references to operators: foldl(x, p, iadd)"
    (is (= (reads 'x) (effect 'fold-x))))
  (testing "infers references to user-defined operators: def my_add = iadd { foldl(x, p, my_add) }"
    (is (= (reads 'x) (effect 'fold-x-local))))
  (testing "infers effects for operators defined with let-in: val b = val m = x { m }"
    (is (= (reads 'x) (effect 'let-in))))
  (testing "infers pure effect for literals and value constants: val b = N + 1"
    (is (= pure (effect 'constants))))
  (testing "infers arrow effect for operator constants: val b = MyOp(x)"
    (is (= (reads 'x) (effect 'op-constant))))
  (testing "handles underscore: val b = N.map(_ => 1)"
    (is (= pure (effect 'underscore))))
  (testing "polymorphic and monomorphic high order operators: a fn passed in is a value, the
            step's own code touches no var"
    (is (= pure (effect 'apply-g)))
    (is (= pure (effect 'apply-g-twice))))
  (testing "keeps track of substitutions with nested defs, and with lambdas and applications"
    (is (= pure (effect 'nested-defs)))
    (is (= pure (effect 'min-by))))
  (testing "regression on #1091: any { all { b, channel' = channel }, all { not(b), channel' = channel } }
            reads and updates channel once, on either branch"
    (is (= {:reads '#{channel} :updates '{channel 1} :mode :action} (effect 'cool-action))))
  (testing "avoids invalid cyclical binding error (regression on #1356)"
    (is (= pure (effect 'foo-1356))))
  (testing "returns error when operator signature is not unifiable with args: S.map(p => x' = p);
            writ refuses an update inside a fn literal, which runs when it is called"
    (is (re-find #"a fn, loop" (str (:unread (effect 'map-assign))))))
  (testing "returns error when lambda returns an operator: in Clojure a fn may return a fn, and
            this one touches no var"
    (is (= pure (effect 'returns-op)))
    (is (= pure (effect 'f-id))))
  (testing "returns error when `match` branches update different variables: in writ a var a
            branch leaves alone keeps its value, so the match updates x"
    (is (= {:reads #{} :updates '{x 1} :mode :action} (effect 'match-update))))
  (testing "infers temporal effect for negation of an action: val b = not(x > 0) reads x"
    (is (= (reads 'x) (effect 'not-pos))))
  (testing "infers effects for if-then-else with actions: action d = if (x > 0) A else B reads x
            and updates it once, whichever branch runs"
    (is (= {:reads '#{x} :updates '{x 1} :mode :action} (effect 'pick))))
  (testing "finds errors for if-then-else with branches updating different variables:
            if (x > 0) A else true; in writ the else branch leaves x as it was"
    (is (= {:reads '#{x} :updates '{x 1} :mode :action} (effect 'inc-or-true)))))

(defn- rewrite-body [body]
  (try (:form (st/rewrite-law-body body 'writ.quint-effects-conformance-test ml/find-source))
       (catch clojure.lang.ExceptionInfo e (:why (ex-data e)))))

(def b1-x (atom 0))
(create-ns 'writ.quint-effects-conformance-test.b2)
(intern 'writ.quint-effects-conformance-test.b2 'b1-x (atom 0))

(deftest variables-of-different-instances-are-different
  ;; Quint: import base(N=1) as B1, import base(N=2) as B2, val a = B1::x + B2::x reads
  ;; both. writ's state keys a var by its name, so two vars of one name in two namespaces
  ;; cannot both be in the model's state: the rewrite refuses them (the law is then tested,
  ;; where the two are told apart), rather than read them as one
  (let [body '(writ.spec.vars/with-vars [writ.quint-effects-conformance-test/b1-x 1
                                         writ.quint-effects-conformance-test.b2/b1-x 2]
                (+ @writ.quint-effects-conformance-test/b1-x @writ.quint-effects-conformance-test.b2/b1-x))]
    (is (= 3 (eval body)))
    (is (re-find #"two vars of one name" (str (rewrite-body body)))))
  (testing "and vars-now, which keys the vars by name, refuses them too"
    (is (thrown-with-msg? Exception #"two vars of one name"
                          (macroexpand '(writ.spec.vars/vars-now
                                          [writ.quint-effects-conformance-test/b1-x
                                           writ.quint-effects-conformance-test.b2/b1-x]))))))

;; --- modeChecker.test.ts --------------------------------------------------------------------

(defn- frame-error? [errs step var]
  (some #(re-find (re-pattern (str "`changes " step "` does not let it update `" var "`")) %) errs))

(deftest mode-checker
  (testing "finds mode errors between action and def: def a(p) = x' = p; a frame of no vars
            declares a step that updates none"
    (is (frame-error? (errors '(changes assign-x {:ok []})) 'assign-x 'x)))
  (testing "finds no errors for correct action: action a(p) = x' = p"
    (is (empty? (errors '(changes assign-x {:ok [x]})))))
  (testing "checks invariants and observations as vals: an invariant may read the vars"
    (is (empty? (errors '(at and-x (fn [s v] (pos? (:x v))))
                        '(at and-x (fn [s v] (pos? @writ.spec-demo.quint-effects/x)))
                        '(at and-x (fn [s] (pos? (count #{1}))))))))
  (testing "finds mode errors for invariants: invariant inv = x' = 1 may not update x"
    (is (some #(re-find #"`at and-x` updates `x`" %)
              (errors '(at and-x (fn [s v] (pos? (reset! writ.spec-demo.quint-effects/x 1)))))))
    (testing "nor through a fn it calls, nor in an ensures"
      (is (some #(re-find #"`at and-x` updates `x`" %)
                (errors '(at and-x (fn [s] (pos? (writ.spec-demo.quint-effects/inc-x)))))))
      (is (some #(re-find #"`ensures and-x` updates `channel`" %)
                (errors '(ensures and-x (fn [s s'] (some? (swap! writ.spec-demo.quint-effects/channel inc)))))))))
  (testing "points to nondet when exists over an action is used in an action:
            Set(1, 2).exists(i => x' = i) is an update inside a fn literal, refused"
    (is (re-find #"a fn, loop" (str (:unread (effect 'exists-assign))))))
  (testing "negating an action, or passing it to another operator, in an action: in Clojure the
            update runs and its value is negated or passed on"
    (is (= {:reads #{} :updates '{x 1} :mode :action} (effect 'negated-assign)))
    (is (= {:reads #{} :updates '{x 1} :mode :action} (effect 'set-of-action)))
    (is (= {:reads #{} :updates '{x 1} :mode :action} (effect 'not-of-action))))
  (testing "combining actions with `and` and `or` in actions: Clojure's and and or run in
            order, the updates they reach counted on their longest path"
    (is (= {:reads '#{x} :updates '{x 1} :mode :action} (effect 'guarded-assign)))
    (is (= {:reads #{} :updates '{x 2} :mode :action} (effect 'either-assign)))
    (is (= '#{x} (:reads (effect 'and-in-any))))
    (is (= :action (:mode (effect 'and-in-any)))))
  (testing "finds no errors for pure defs passing an argument to not, exists or forall"
    (is (= pure (effect 'my-not)))
    (is (= pure (effect 'my-exists)))
    (is (= pure (effect 'my-forall))))
  (testing "finds no errors for pure def using polymorphic operator"
    (is (= pure (effect 'poly))))
  (testing "finds suggestions: writ infers the mode a Quint qualifier would declare"
    (is (= (reads 'x) (effect 'plus-x)))          ; action a(p) = x + p: def
    (is (= pure (effect 'constants)))             ; val a = 1: pure val
    (is (= pure (effect 'ident))))                ; def a(p) = p: pure def
  (testing "pure val v = x + 1, pure def f(p) = not(y), pure val a = { val m = x + 1 { m } }
            read vars: writ infers views (it has no declaration that a step reads none)"
    (is (= (reads 'x) (effect 'x-plus-1)))
    (is (= (reads 'y) (effect 'not-y)))
    (is (= (reads 'x) (effect 'nested-read))))
  (testing "finds no error with proper high order operators, keeps track of parameters in
            nested definitions, finds correct equalities between entity unions (#808)"
    (is (= pure (effect 'map-f)))
    (is (= pure (effect 'nested-param)))
    (is (= pure (effect 'tuples-in)))))

;; --- MultipleUpdatesChecker.test.ts ----------------------------------------------------------

(defn- model-run
  "[value state'] of the state-passing rewrite of qe/nm on args, from state s."
  [nm s & args]
  (let [vs (into {} (for [v [#'qe/x #'qe/y #'qe/channel]] [v {:key (st/var-key v) :kind (st/kind-of v)}]))
        root (ns-resolve 'writ.spec-demo.quint-effects nm)
        t (st/touching (set (keys vs)) ml/find-source #{root})
        srcs (for [f t] [(:name (meta f)) (:form (st/state-source f (ml/find-source f) vs t))])
        f (binding [*ns* (the-ns 'writ.spec-demo.quint-effects)]
            (eval (list 'letfn (vec (for [[n [_ _ ps body]] srcs] (list n ps body))) nm)))]
    (apply f (concat args [s]))))

(deftest multiple-updates
  (testing "returns empty map for effects with no problems: Update['x'], Update['x', 'y']"
    (is (= {:reads #{} :updates '{x 1} :mode :action} (effect 'assign-x)))
    (is (= {:reads #{} :updates '{x 1, y 1} :mode :action} (effect 'assign-xy))))
  (testing "Update['x', 'y', 'y'] and Update['z', 'z', 'z'], errors in Quint, are sequential
            updates in writ, counted"
    (is (= {:reads #{} :updates '{x 1, y 2} :mode :action} (effect 'assign-xyy)))
    (is (= {:reads #{} :updates '{x 3} :mode :action} (effect 'assign-xxx)))
    (testing "and an update in a fn called twice is two"
      (is (= {:reads #{} :updates '{x 2} :mode :action} (effect 'inc-x-twice)))))
  (testing "each update runs over the value the one before left, in the code and in its model"
    (is (= [3 {:x 3 :y false :channel 0}] (model-run 'assign-xxx {:x 0 :y false :channel 0})))
    (is (= [true {:x 5 :y true :channel 0}] (model-run 'assign-xyy {:x 0 :y true :channel 0} 5 false))
        "y is set to false, then negated")
    (is (= [3 3] (sv/with-vars* [[#'qe/x 0]] #(vector (qe/assign-xxx) @qe/x)))
        "the real fn agrees")
    (is (= [true 5 true] (sv/with-vars* [[#'qe/x 0] [#'qe/y true]] #(vector (qe/assign-xyy 5 false) @qe/x @qe/y))))))

;; --- NondetChecker.test.ts ----------------------------------------------------------------------
;; writ has no `nondet` / `oneOf`: a step's code is deterministic, and its inputs are chosen by
;; the laws' generators. Each of the six cases is listed as pending in bd writ-c7d.15.
