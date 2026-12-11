(ns writ.retired-forms-test
  "The forms the behaviour-graph DSL replaced -- `machine`, `flow`,
  `invariant` and a graph named by a symbol with a map of rules -- fail
  with a message that points at the migration doc, and the forms that
  replace them check what the old ones did."
  (:require [clojure.test :refer [deftest is]]
            [clojure.string :as str]
            [writ.spec :as spec]))

(def ^:private doc "docs/migrating-to-behaviour-graphs.md")

(defn- expansion-error
  "The message of expanding form in a fresh spec namespace of target
  writ.spec-demo.gauge, nil when it expands."
  [form]
  (let [nm (gensym "writ.retired-probe")]
    (binding [*ns* (create-ns nm)]
      (refer 'clojure.core :exclude '[when])
      (refer 'writ.spec)
      (eval '(spec writ.spec-demo.gauge))
      (try (macroexpand form) nil
           (catch Throwable e (ex-message e))))))

(deftest each-retired-form-points-at-the-migration-doc
  (doseq [form '[(machine turnstile {:step step :start [:Locked] :transitions {}})
                 (flow handle [req] [req respond :result])
                 (invariant gauge :hot [g] (even? (second g)))
                 (graph gauge {:final [Cold]})
                 (graph gauge {:states {} :edges {}})]]
    (let [msg (expansion-error form)]
      (is (some? msg) (pr-str form))
      (is (str/includes? (str msg) doc) (str (pr-str form) " => " msg))
      (is (str/includes? (str msg) "bin/migrate_behaviour.clj") msg))))

(deftest a-graph-of-types-refuses-the-old-rule-keys
  (is (str/includes? (expansion-error '(graph {:never [[Hot Cold]]})) "(never A B)"))
  (is (str/includes? (expansion-error '(graph {:final [Cold]} Hot {:x Cold})) "has no rows")))

(deftest a-graph-of-values-checks-its-rows
  (is (str/includes? (expansion-error '(graph {:step cool} Hot {[:a] [:b]})) "a row's state is a value"))
  (is (str/includes? (expansion-error '(graph {:step cool})) "takes its rows"))
  (is (str/includes? (expansion-error '(graph {:step cool :never []} [:a] {})) "`never` and `before`"))
  (is (str/includes? (expansion-error '(graph {:step cool} [:a] {} [:a] {})) "two rows for one state")))

(deftest a-pattern-outside-a-behaviour-spec-is-a-path-rule
  (is (nil? (expansion-error '(never Hot Cold))))
  (is (nil? (expansion-error '(before [:a] [:b]))))
  (is (str/includes? (expansion-error '(always Hot)) "in a spec without :in or :out"))
  (is (str/includes? (expansion-error '(never Hot [:b])) "two types or two values")))

;; --- a graph of values is checked as the machine was -----------------------------

(deftest a-value-rule-naming-no-graph-state-fails
  (let [nm (gensym "writ.retired-probe")]
    (binding [*ns* (create-ns nm)]
      (refer 'clojure.core :exclude '[when])
      (refer 'writ.spec)
      (eval '(spec writ.spec-demo.turnstile))
      (eval '(data State Locked Unlocked Broken))
      (eval '(data Event Coin Push Kick Repair))
      (eval '(ann step [State Event -> State]))
      (eval '(graph {:step step} [:Locked] {[:Coin] [:Unlocked]}))
      (eval '(never [:Locked] [:Nowhere]))
      (is (str/includes? (str (:graph-error (get @spec/registry nm)))
                         "names a state no `graph` of values has")))))

;; --- at and the path rules of a graph of types are its invariants and rules ------

(deftest an-at-of-a-type-is-an-invariant-of-its-state
  (require 'writ.spec-demo.gauge-spec)
  (is (= '[[gauge :hot [g] (even? (second g))]]
         (map #(vec (take 4 %)) (:invariants (get @spec/registry (quote writ.spec-demo.gauge-spec))))))
  (let [r (spec/check 'writ.spec-demo.gauge-spec {:seed 42})]
    (is (:ok r) (:message r))))
