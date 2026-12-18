(ns writ.spec.action-live
  "□◇⟨A⟩_v, a step of A that changes the view v infinitely often, as a `temporal` states
  it: quint's always(eventually(A.mustChange(v))), TLA+'s []<><<A>>_v.  quint's
  testFixture/apalache/actionProperties.qnt (Apache-2.0, Copyright 2022 Informal Systems)
  gives the examples, its notes module's machineInfinitelyOften*.

    (infinitely-often (must-change A v))     □◇⟨A⟩_v, also (always (eventually ..))
    (infinitely-often (must-change A))       □◇⟨A⟩_state: A and the state changed

  A is (fn [s s'] ..) or a fn's name, as for always-action (writ.spec.action); v is a
  vector of the value's keys or (fn [s] ..) of it.  ⟨A⟩_v is the dual of [A]_v: a step
  meets it when A holds of it and the view changes, so no stutter does.

  Pure: the form, what ⟨A⟩_v says of one step of a state graph, and the search's verdict
  (writ.spec.liveness searches): a counterexample is a fair lasso whose loop never takes
  a ⟨A⟩_v step, which is writ.spec.action's search for a ◇□[B]_v premise with B the
  steps that are no ⟨A⟩_v step and no state to avoid.  Its proof by a rank is
  writ.spec.action-live-rank's."
  (:require [writ.prove.term :as pterm]
            [writ.spec.action :as action]))

(defn- form? [x h n] (and (seq? x) (= h (first x)) (= n (count x))))

(defn must-change?
  "Is x a (must-change A ..) form?"
  [x]
  (and (seq? x) (= 'must-change (first x))))

(defn- bad! [form why]
  (throw (ex-info (str "`" (pr-str form) "`: " why) {::bad form})))

(defn parse-must-change
  "(must-change A v?) as {:act A :keep v}, :keep absent for the whole state."
  [form]
  (let [[_ a v & more] form]
    (when (or (nil? a) (seq more))
      (bad! form "takes an action, (fn [s s'] ..), then a view, [:x] or (fn [s] ..), or none for the whole state"))
    ;; read as always-action reads an action and its view
    (action/parse-always-action (cond-> (list 'always-action a) (some? v) (concat [:keep v])))))

(defn- recurrent
  "The (must-change ..) of (infinitely-often x) or (always (eventually x)), or nil."
  [f]
  (cond (form? f 'infinitely-often 2) (second f)
        (and (form? f 'always 2) (form? (second f) 'eventually 2)) (second (second f))))

(defn parse
  "Formula f as □◇⟨A⟩_v, {:kind :action-recurrent :act :keep}; nil when it names no
  must-change; throws on a must-change anywhere else."
  [f]
  (let [m (recurrent f)]
    (cond
      (must-change? m) (assoc (parse-must-change m) :kind :action-recurrent)
      (and (seq? f) (some must-change? (tree-seq seqable? seq f)))
      (bad! f (str "nests must-change where writ reads none: (infinitely-often (must-change A v)) "
                   "or (always (eventually (must-change A v)))")))))

(defn goal-fn
  "Does the step from node u to node w meet ⟨A⟩_v?  A fn of u and w; A or the view
  throwing is a step that does not.  pred-fn makes a fn of a form."
  [{:keys [act keep]} pred-fn]
  (let [a (pred-fn act)
        view (action/view-fn keep pred-fn)]
    (fn [u w]
      (boolean (try (and (not (pterm/same (view u) (view w))) (a (action/value-of u) (action/value-of w)))
                    (catch Throwable _ false))))))

(defn violation
  "The search's verdict on □◇⟨A⟩_v, f parsed, over state graph g under fairness fs:
  {:verdict :holds} or {:verdict :violated :positions :loop}, a fair lasso whose loop
  takes no ⟨A⟩_v step (its fairness enabled by any step, writ.spec.action/restrict)."
  [g f fs pred-fn]
  (let [goal? (goal-fn f pred-fn)]
    (action/violation g {:kind :action-infinitely-often} fs (fn [u w] (not (goal? u w))) (constantly false))))
