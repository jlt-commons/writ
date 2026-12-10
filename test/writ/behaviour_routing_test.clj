(ns writ.behaviour-routing-test
  "Where a behaviour spec's graph is routed in the code, the transitions
  the code makes, and the check that they are the graph's edges."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]))

(def ^:private n (atom 0))

(defn- load-spec
  "A fresh spec namespace holding forms; its name."
  [& forms]
  (let [nm (symbol (str "writ.behaviour-routing-test.s" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'outcomes]]))
                 ~@forms)))
    nm))

(defn- load-error [& forms]
  (try (apply load-spec forms) nil (catch Throwable e (ex-message e))))

(defn- entry [spec-ns] (require spec-ns) (get @spec/registry spec-ns))

(defn- static-error [spec-ns]
  (let [r (spec/check spec-ns {:seed 42 :adequacy false :prove false :trials 5})]
    (when-not (:ok (:static r)) (:error (:static r)))))

(defn- edges
  "The edges of the transitions routing found, as [from outcome to]."
  [spec-ns]
  (set (map (juxt :from :outcome :to) (:transitions (bh/routing (entry spec-ns))))))

(def ^:private ticket-edges
  '#{[:start nil reserve] [reserve :held pay] [reserve :taken :refused]
     [pay :paid issue] [pay :short :refused] [issue :issued :booked]})

;; --- where the routing is ---------------------------------------------------------

(deftest the-routing-is-found
  (testing "a driver the spec names by :entry"
    (is (= '{:kind :driver :fn sell}
           (select-keys (bh/routing (entry 'writ.spec-demo.ticket-desk-spec)) [:kind :fn]))))
  (testing "a driver named run, handle, or for the graph"
    (is (= '{:kind :driver :fn run}
           (select-keys (bh/routing (entry 'writ.spec-demo.ticket-loop-spec)) [:kind :fn])))
    (is (= '{:kind :driver :fn handle}
           (select-keys (bh/routing (entry 'writ.spec-demo.ticket-detour-spec)) [:kind :fn])))
    (is (= '{:kind :driver :fn ticket-gap}
           (select-keys (bh/routing (entry 'writ.spec-demo.ticket-gap-spec)) [:kind :fn]))))
  (testing "steps that call each other"
    (is (= :steps (:kind (bh/routing (entry 'writ.spec-demo.ticket-chain-spec))))))
  (testing "code that does not route: nothing to check"
    (is (= :none (:kind (bh/routing (entry 'writ.spec-demo.onboarding-spec)))))))

(deftest entry-names-a-fn
  (is (re-find #":entry names the fn that routes the graph, a symbol, had \"sell\""
               (load-error '(spec writ.spec-demo.ticket-desk {:in {:seat Int} :out {:booked Any} :entry "sell"}))))
  (is (re-find #"`:entry nope`: `writ.spec-demo.ticket-desk` defines no fn `nope`"
               (static-error (load-spec '(spec writ.spec-demo.ticket-desk
                                           {:in {:seat Int, :paid Int} :out {:booked Any :refused Any} :entry nope})
                                        '(graph reserve {:held pay, :taken :refused}
                                                pay     {:paid issue, :short :refused}
                                                issue   {:issued :booked})
                                        '(outcomes pay {:paid (fn [r] (contains? r :receipt))
                                                        :short (fn [r] (contains? r :owed))}))))))

;; --- the transitions --------------------------------------------------------------

(deftest a-driver-with-case-on-the-tag-routes-the-graph
  (testing "every edge, and the routes its test of pay's result leaves to laws"
    (is (= (into ticket-edges '#{[pay :short issue] [pay :paid :refused]})
           (edges 'writ.spec-demo.ticket-desk-spec))))
  (is (nil? (static-error 'writ.spec-demo.ticket-desk-spec))))

(deftest a-loop-routes-the-graph
  (is (= ticket-edges (edges 'writ.spec-demo.ticket-loop-spec)))
  (is (nil? (static-error 'writ.spec-demo.ticket-loop-spec))))

(deftest steps-that-call-each-other-route-the-graph
  (testing "a call is an edge, and so is a tagged return"
    (is (= (disj ticket-edges '[:start nil reserve]) (edges 'writ.spec-demo.ticket-chain-spec))))
  (is (nil? (static-error 'writ.spec-demo.ticket-chain-spec))))

(deftest a-route-the-graph-lacks-is-a-static-error
  (let [err (static-error 'writ.spec-demo.ticket-detour-spec)]
    (is (str/includes? err "`handle` sends reserve's :taken to `pay`, but the graph sends it to :refused: [:booked")
        err)
    (is (str/includes? err "the graph sends reserve's :taken to :refused, but no path of `handle` does")
        err)))

(deftest an-edge-the-code-misses-is-a-static-error
  (let [err (static-error 'writ.spec-demo.ticket-gap-spec)]
    (is (= "the graph sends reserve's :taken to :refused, but no path of `ticket-gap` does" err))))

(deftest a-route-decided-by-data-is-left-to-a-law
  (let [r (bh/routing (entry 'writ.spec-demo.ticket-desk-spec))
        open (:laws r)]
    (testing "sell tests (:receipt p), not pay's predicates: whether that is the graph's routing is a law"
      (is (= '#{[pay :short issue] [pay :paid :refused]}
             (set (map (juxt :from :outcome :to) open))))
      (is (= '[(not (:receipt r))] (:when (first (filter #(= :refused (:to %)) open))))))))
