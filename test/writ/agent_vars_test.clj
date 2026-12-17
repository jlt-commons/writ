(ns writ.agent-vars-test
  "Agents as state vars (writ-c7d.10): an agent's state is its value and the actions sent
  to it that have not run.  A step's send is held in the queue, and the agent runs the
  first action pending as a move of its own, between the steps, as Clojure runs an agent's
  actions later, on another thread, one at a time, in the order they were sent.  The state
  search, the induction and the model check's certificate take those moves; the kernel
  checks the certificate."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.model-search :as ms]
            [writ.spec.vars :as vars]
            [writ.spec-demo.jar-odd]
            [writ.spec-demo.tip-jar :as t]
            [writ.spec-demo.tip-jar-spec]
            [writ.spec-demo.tip-jar-eager-spec]
            [writ.spec-demo.tip-jar-induction-spec]))

(use-fixtures :once core-support/isolated-session)

(defn- check [s & [opts]] (spec/check s (merge {:seed 1 :adequacy false} opts)))

(defn- by-law [r] (into {} (map (juxt :law identity) (:laws r))))

(defn- summary [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(def ^:private n (atom 0))

(defn- load-spec
  "A fresh spec namespace over writ.spec-demo.jar-odd holding forms; its name."
  [& forms]
  (let [nm (symbol (str "writ.agent-vars-test.s" (swap! n inc) "-" (System/nanoTime) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'vars ~'at]]))
                 (~'spec writ.spec-demo.jar-odd {:in {:n Int} :out {:done Any}})
                 ~@forms)))
    nm))

(defn- errors [spec-ns]
  (let [e (get @spec/registry spec-ns)] (bvars/var-errors spec-ns e)))

(deftest a-send-is-held-until-the-agent-runs-it
  (testing "within with-vars a send runs nothing: it is pending in the agent's state"
    (is (= {:value 1 :pending [[:clojure.core/+ 2]]}
           (vars/with-vars* [[#'t/total 0] [#'t/jar {:value 1 :pending []}]]
             (fn [] (t/tip nil 2) (vars/state-of #'t/jar))))))
  (testing "the agent runs its first action, its sends held after the rest"
    (is (= [{:value 3 :pending [[:clojure.core/+ 4]]} {:value 7 :pending []}]
           (vars/with-vars* [[#'t/jar {:value 1 :pending [[:clojure.core/+ 2] [:clojure.core/+ 4]]}]]
             (fn [] [(do (vars/run-next! #'t/jar) (vars/state-of #'t/jar))
                     (do (vars/run-next! #'t/jar) (vars/state-of #'t/jar))])))))
  (testing "the program's agent is as it was"
    (is (= 0 @t/jar))
    (is (= 0 @t/total))))

(deftest the-search-runs-the-agents-actions-as-moves
  (let [g (ms/explore 'writ.spec-demo.tip-jar-spec {})
        labels (frequencies (map #(dissoc (:label %) :with) (:edges g)))]
    (is (= {:kind :explored-all-reachable-states} (:termination g)))
    (is (= 20 (count (:states g))))
    (is (= 14 (get labels '{:step system :agent jar :action :clojure.core/+})))
    (testing "a tip's action is pending in the state after it, the count ahead of the jar"
      (is (some #(= {:total 2 :jar {:value 0 :pending [[:clojure.core/+ 1] [:clojure.core/+ 1]]}} (:vars %)) (:states g))))))

(deftest settled-is-model-checked-and-kernel-checked
  ;; the count is the jar's value and what its pending actions will add: true in each of
  ;; the 20 states the runs reach, and the certificate, the agent's moves among its
  ;; transitions, is kernel-checked
  (let [r (check 'writ.spec-demo.tip-jar-spec {:kernel {}})
        s (summary r 'settled)
        laws (by-law r)]
    (is (:ok r) (:message r))
    (is (= 20 (:states s)))
    (is (= :proved (:verdict s)) (:text s))
    (is (= :kernel-checked (get-in s [:kernel :status])))
    (is (= :kernel-checked (get-in laws ['tip-jar#model:settled:system:jar.+ :kernel :status])))))

(deftest a-jar-up-to-date-with-the-count-is-broken
  ;; a send's action runs later: after a tip, before its action runs, the jar is behind
  (let [r (check 'writ.spec-demo.tip-jar-eager-spec)]
    (is (not (:ok r)))
    (is (= :violated (:verdict (summary r 'eager))))
    (is (re-find #"broken by a run of 3 states: start :ready -> system :tip \{:n 1\} \(from outside\) -> system"
                 (:message r)))))

(deftest settled-is-inductive
  ;; its obligations range over every state of the vars' shapes: a tip and each action
  ;; the agent runs keep it
  (let [r (check 'writ.spec-demo.tip-jar-induction-spec)
        laws (by-law r)]
    (is (:ok r) (:message r))
    (is (contains? #{:tested :proved} (:status (get laws 'tip-jar#invariant:settled:system:jar.+))))
    (is (contains? #{:tested :proved} (:status (get laws 'tip-jar#invariant:settled:system:tip))))
    (is (re-find #"inductive" (:text (summary r 'settled))))))

(deftest the-agents-uses-are-checked
  (testing "an agent declared without its actions"
    (is (some #(re-find #"`jar` holds an agent: give its shape as \(Agent T" %)
              (let [s (load-spec '(graph tip-step {:ok :done}) '(vars {jar Nat, seen Nat}))]
                (bvars/declaration-errors nil (get @spec/registry s))))))
  (testing "a step that reads the agent after sending to it is no single move"
    (is (some #(re-find #"step `peek-after` is no single move over agent `jar`: it reads the agent after it sends to it" %)
              (errors (load-spec '(graph peek-after {:ok :done}) '(vars {jar (Agent Int {+ [Int]}), seen Nat}))))))
  (testing "a send of an action the shape does not declare"
    (is (some #(re-find #"step `subtract` sends `jar` :clojure.core/-, which its shape does not declare" %)
              (errors (load-spec '(graph subtract {:ok :done}) '(vars {jar (Agent Int {+ [Int]}), seen Nat}))))))
  (testing "an action that reads a var a step may change at once"
    (is (some #(re-find #"action :writ.spec-demo.jar-odd/nosy touches `seen`" %)
              (errors (load-spec '(graph send-nosy {:ok :done}) '(vars {jar (Agent Int {nosy [Int]}), seen Nat})))))))

(deftest a-step-after-one-that-touches-an-agent-has-no-composed-laws
  ;; the agent's actions may run between tip and peek-step, which composing them leaves out
  (let [s (load-spec '(graph tip-step {:ok peek-step} peek-step {:ok :done}) '(vars {jar (Agent Int {+ [Int]}), seen Nat}))
        e (get @spec/registry s)
        ctx (bh/law-ctx e)]
    (is (re-find #"`tip-step`, a step before it, touches agent `jar`" (str (:none (bh/reach-of ctx 1 'peek-step)))))))
