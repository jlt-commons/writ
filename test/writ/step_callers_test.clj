(ns writ.step-callers-test
  "Code outside the target that drives its steps or updates its vars, found across the
  project's sources (writ-c7d.42): a driver in another namespace, one reaching a step
  through resolve, one updating a var between the steps, each leave the verdict short of
  :proved; the spec's own namespace, a test and writ.run do not."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour-induction :as ind]
            [writ.spec.step-callers :as callers]
            [writ.spec-demo.ev-outside-spec]
            [writ.spec-demo.ev-dynamic-spec]
            [writ.spec-demo.ev-clean :as clean]
            [writ.spec-demo.ev-clean-spec]
            [writ.spec-demo.route-outside-spec]
            [writ.spec-demo.event-counter-inv-spec]
            [writ.spec-demo.inv-route-spec]))

(defn- check [s] (spec/check s {:seed 1 :adequacy false}))

(defn- proved-summary
  "Spec s's first invariant summary with every law of its check proved."
  [s]
  (let [r (check s)]
    (first (:summaries (ind/results-with s (get @spec/registry s)
                                         (mapv #(assoc % :status :proved) (:laws r)) {})))))

(defn- reasons [s] (str/join "\n" (:unstated (proved-summary s))))

(deftest a-driver-in-another-namespace-is-not-the-environment
  (let [s (proved-summary 'writ.spec-demo.ev-outside-spec)]
    (is (= :unproved (:verdict s)))
    (is (re-find #"`writ.spec-demo.ev-outside-driver/go` calls the step `start` of `writ.spec-demo.ev-outside`"
                 (str/join "\n" (:unstated s))))))

(deftest a-step-reached-through-resolve-is-a-driver
  (let [rs (reasons 'writ.spec-demo.ev-dynamic-spec)]
    (testing "resolve of the step's quoted name: the fn is named"
      (is (re-find #"`writ.spec-demo.ev-dynamic-driver/go` calls the step `start`" rs)))
    (testing "a name built at run time, in code that names the target: writ cannot read it"
      (is (re-find #"`writ.spec-demo.ev-dynamic-driver/by-name` resolves a name at run time" rs))))
  (is (= :unproved (:verdict (proved-summary 'writ.spec-demo.ev-dynamic-spec)))))

(deftest another-namespace-driving-an-entry-routed-spec
  (let [s (proved-summary 'writ.spec-demo.route-outside-spec)
        rs (str/join "\n" (:unstated s))]
    (is (= :unproved (:verdict s)))
    (testing "a second driver, taking the steps out of the graph's order"
      (is (re-find #"`writ.spec-demo.route-outside-driver/backwards` calls the steps `bump`, `start`" rs))
      (is (re-find #"the spec's :entry `go` does not reach" rs)))
    (testing "a second driver of the target's own, which the :entry does not reach"
      (is (re-find #"`writ.spec-demo.route-outside/again` calls the step `start` of `writ.spec-demo.route-outside`, a second driver" rs))
      (is (not (re-find #"`writ.spec-demo.route-outside/go`" rs))))
    (testing "a fn updating a declared var outside the steps"
      (is (re-find #"`writ.spec-demo.route-outside-driver/poke` updates the var `total`" rs)))))

(deftest the-spec-a-test-and-writ-run-are-no-drivers
  (testing "this test calls the step itself"
    (is (= [:ready 0] (clean/start nil))))
  (let [found (callers/find-callers (get @spec/registry 'writ.spec-demo.ev-clean-spec)
                                    'writ.spec-demo.ev-clean-spec nil)]
    (is (= {} found)))
  (let [s (proved-summary 'writ.spec-demo.ev-clean-spec)]
    (is (= :proved (:verdict s)) (str (:unstated s)))
    (is (not-any? #(re-find #"writ\.run|step-callers-test|ev-clean-spec" %) (:unstated s))))
  (testing "the specs that were proved before still are"
    (is (= :proved (:verdict (proved-summary 'writ.spec-demo.event-counter-inv-spec))))
    (is (= :proved (:verdict (proved-summary 'writ.spec-demo.inv-route-spec))))))

(deftest the-search-scope
  (let [roots (set (map str (callers/roots 'writ.spec-demo.ev-clean)))]
    (testing "the project's :paths and the target's own source root, not writ's own source"
      (is (some #(str/ends-with? % "/test") roots))
      (is (not-any? #(str/ends-with? % "/src") roots)))))

(defn- write-tree!
  "A fresh directory holding files {relative-path text}."
  [files]
  (let [dir (java.io.File/createTempFile "step-callers" "")]
    (.delete dir)
    (doseq [[p text] files
            :let [f (java.io.File. dir p)]]
      (.mkdirs (.getParentFile f))
      (spit f text))
    (.getCanonicalPath dir)))

(deftest every-way-of-naming-a-step-is-read
  (let [e (get @spec/registry 'writ.spec-demo.ev-clean-spec)
        dir (write-tree!
              {"a/prefix.clj" "(ns a.prefix (:require [writ.spec-demo [ev-clean :as c]])) (defn f [] (c/start 1))"
               "a/all.clj" "(ns a.all (:require [writ.spec-demo.ev-clean :refer :all])) (defn f [] (start 1))"
               "a/uses.clj" "(ns a.uses (:use writ.spec-demo.ev-clean)) (defn f [] (start 1))"
               "a/varq.clj" "(ns a.varq (:require [writ.spec-demo.ev-clean :as c])) (def f #'c/start)"
               "a/string.clj" "(ns a.string) (defn f [] ((requiring-resolve (symbol \"writ.spec-demo.ev-clean/start\")) 1))"
               "a/load.clj" "(ns a.load (:require [writ.spec-demo.ev-clean :as c])) (c/start 1)"
               "a/kw.clj" "(ns a.kw (:require [writ.spec-demo.ev-clean :as c])) (defn f [] [::c/k #?(:clj (c/start 1) :cljs nil)])"
               "a/reads.clj" "(ns a.reads (:require [writ.spec-demo.ev-clean :as c])) (defn f [] (c/step (c/reset 3)))"
               "a/other.clj" "(ns a.other) (defn start [x] x) (defn f [] (resolve (symbol \"a\" \"b\")))"
               "a/broken.clj" "(ns a.broken (:require [writ.spec-demo.ev-clean :as c])) (defn f [] (c/start"
               "a/broken_test.clj" "(ns a.broken-test (:require [clojure.test :refer [deftest]] [writ.spec-demo.ev-clean :as c])) (deftest t (c/start 1))"})
        found (with-redefs [callers/roots (constantly [dir])]
                (callers/find-callers e 'writ.spec-demo.ev-clean-spec nil))]
    (testing "a prefix list, :refer :all, :use, #'var, a string name, the namespace's load, ::alias/k"
      (is (= '#{a.prefix/f a.all/f a.uses/f a.varq/f a.string/f a.load/<load> a.kw/f}
             (set (keys (dissoc found :unread)))))
      (is (every? #(= '#{writ.spec-demo.ev-clean/start} (:steps %)) (vals (dissoc found :unread)))))
    (testing "the events' fns, a step of another namespace's own and a resolve that names no target are none"
      (is (not-any? #(contains? found %) '[a.reads/f a.other/f])))
    (testing "a file that names the target and cannot be read"
      (is (= 1 (count (:unread found))))
      (is (str/ends-with? (key (first (:unread found))) "a/broken.clj")))))

(deftest what-is-left-out-is-narrow
  ;; review of #113: requiring writ.spec, or a test-like name, under the project's :paths
  ;; must not hide a driver; only writ.spec's own forms in a namespace defining a spec are
  ;; left out, and test namespaces only outside :paths
  (let [e (get @spec/registry 'writ.spec-demo.ev-clean-spec)
        dir (write-tree!
              {"src/app/wired.clj"
               "(ns app.wired (:require [writ.spec :as ws] [writ.spec-demo.ev-clean :as c]))
                (ws/ann f [Int -> Any])
                (defn f [x] (c/start x))"
               "src/app/foo_test.clj"
               "(ns app.foo-test (:require [clojure.test :refer [deftest]] [writ.spec-demo.ev-clean :as c]))
                (defn f [x] (c/start x))"
               "src/app/mixed_spec.clj"
               "(ns app.mixed-spec (:require [writ.spec :refer [spec graph on invariant]]
                                             [writ.spec-demo.ev-clean :as c :refer [start step]]))
                (spec writ.spec-demo.ev-clean {:in {} :out {}})
                (graph start {:ready system} system {:step system})
                (on system {:step {:when (fn [s] (< s 3)) :by (fn [s] (start s))}})
                (invariant bounded {system (fn [s] (<= 0 (second (start s)) 3))})
                (defn helper [x] (c/start x))"
               "test/app/bar_test.clj"
               "(ns app.bar-test (:require [clojure.test :refer [deftest]] [writ.spec-demo.ev-clean :as c]))
                (deftest t (c/start 1))"})
        found (with-redefs [callers/roots (constantly [(str dir "/src") (str dir "/test")])
                            callers/project-paths (constantly [(str dir "/src")])]
                (callers/find-callers e 'writ.spec-demo.ev-clean-spec nil))]
    (testing "a src namespace requiring writ.spec that drives a step"
      (is (contains? found 'app.wired/f)))
    (testing "a src namespace named like a test, requiring clojure.test"
      (is (contains? found 'app.foo-test/f)))
    (testing "a defn of a spec namespace that calls a step; its spec, graph, event and law forms do not"
      (is (= '#{app.wired/f app.foo-test/f app.mixed-spec/helper} (set (keys found)))))
    (testing "a test namespace outside :paths is left out"
      (is (not-any? #(= "app.bar-test" (namespace %)) (keys found)))))
  (testing "under the real project, the spec's referred `start` in its graph is no caller"
    (is (= {} (callers/find-callers (get @spec/registry 'writ.spec-demo.ev-clean-spec)
                                    'writ.spec-demo.ev-clean-spec nil)))))
