(ns writ.behaviour-temporal-test
  "Temporal patterns over the runs of a behaviour graph: the monitor
  (writ.spec.temporal), what the graph alone decides, and the laws made
  for what the values decide."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.temporal :as t]))


;; --- the monitor -------------------------------------------------------------------

(def ^:private onboarding
  '{parse-request    {:ok validate-session, :bad :error}
    validate-session {:authorized fetch-profile, :unauthorized :error}
    fetch-profile    {:found :done, :not-found :error}})

(defn- run
  "The positions of a run: [step outcome ...] then the end."
  [& xs]
  (let [[hops end] [(partition 2 (butlast xs)) (last xs)]]
    (concat (mapcat (fn [[s o]] [{:kind :step :step s :v nil} {:kind :outcome :step s :outcome o :v nil}]) hops)
            [{:kind :end :out end :v nil}])))

(defn- verdict [form & xs]
  (t/run-verdict (t/parse form) (apply run xs) (fn [_ _] true) true))

(deftest patterns-on-finished-runs
  (let [ok ['parse-request :ok 'validate-session :authorized 'fetch-profile :found :done]
        unauth ['parse-request :ok 'validate-session :unauthorized :error]]
    (is (= :holds (apply verdict '(never :error) ok)))
    (is (= :violated (apply verdict '(never :error) unauth)))
    (is (= :holds (apply verdict '(once fetch-profile) ok)))
    (is (= :violated (apply verdict '(once fetch-profile) unauth)))
    (is (= :holds (apply verdict '(before validate-session fetch-profile) ok)))
    (is (= :holds (apply verdict '(after :validate-session/authorized :done) ok)))
    (is (= :violated (apply verdict '(after validate-session :done) unauth)))
    (is (= :holds (apply verdict '(always (or parse-request validate-session fetch-profile)) ok)))
    (is (= :violated (apply verdict '(always (or parse-request validate-session)) ok)))
    (testing "scopes"
      (is (= :holds (apply verdict '(never :error (after :fetch-profile/found)) ok)))
      (is (= :holds (apply verdict '(never fetch-profile (before validate-session)) ok)))
      (is (= :violated (apply verdict '(never validate-session (before fetch-profile)) ok)))
      (is (= :holds (apply verdict '(never validate-session (before fetch-profile)) unauth)))
      (is (= :violated (apply verdict '(once fetch-profile (between parse-request validate-session)) ['parse-request :ok 'fetch-profile :x 'validate-session :done 'parse-request :ok 'validate-session :done :done])))
      (is (= :holds (apply verdict '(once fetch-profile (between parse-request :done)) ['parse-request :ok :error])))
      (is (= :violated (apply verdict '(once fetch-profile (after parse-request :until :done)) ['parse-request :ok :error]))))
    (testing "(never a b) is b never after a"
      (is (= :violated (verdict '(never validate-session :error) 'parse-request :ok 'validate-session :unauthorized :error)))
      (is (= :holds (verdict '(never validate-session :error) 'parse-request :bad :error))))))

(deftest a-cut-off-run-is-decided-only-when-every-continuation-agrees
  (let [p (t/parse '(never :error))
        cut (butlast (run 'parse-request :ok 'validate-session :authorized :done))]
    (is (= :inconclusive (t/run-verdict p cut (fn [_ _] true) false))))
  (let [p (t/parse '(once validate-session))
        cut (butlast (run 'parse-request :ok 'validate-session :authorized :done))]
    (is (= :holds (t/run-verdict p cut (fn [_ _] true) false))))
  (let [p (t/parse '(before validate-session fetch-profile))
        cut (butlast (run 'parse-request :ok 'fetch-profile :found :done))]
    (is (= :violated (t/run-verdict p cut (fn [_ _] true) false)))))

(deftest predicates-on-the-values-flowing
  (let [p (t/parse '(never (fetch-profile (fn [s] (neg? (:user-id s))))))
        ps [{:kind :step :step 'fetch-profile :v {:user-id -1}}]]
    (is (= :violated (t/run-verdict p ps (fn [f v] ((eval f) v)) true)))
    (is (= :holds (t/run-verdict p (assoc-in ps [0 :v :user-id] 3) (fn [f v] ((eval f) v)) true)))))

(deftest the-forms-are-checked
  (is (thrown-with-msg? Exception #"takes a and b, events"
                        (t/parse '(before a))))
  (is (thrown-with-msg? Exception #"is not a scope"
                        (t/parse '(never a (between b)))))
  (is (thrown-with-msg? Exception #"is not an event"
                        (t/parse '(never 3))))
  (is (= ["pattern `g#never`, (never nope): the graph has no step `nope`"]
         (t/errors (t/parse '(never nope)) "g#never" onboarding #{:done :error})))
  (is (= ["pattern `g#once`, (once :fetch-profile/lost): `fetch-profile` has no outcome :lost in the graph"]
         (t/errors (t/parse '(once :fetch-profile/lost)) "g#once" onboarding #{:done :error}))))

;; --- over the graph -------------------------------------------------------------------

(defn- analyze [form] (t/analyze (t/parse form) onboarding 'parse-request (constantly true)))

(deftest the-graph-decides-what-it-can
  (is (= {:verdict :holds} (analyze '(before validate-session fetch-profile))))
  (is (= {:verdict :holds} (analyze '(never :error (after :fetch-profile/found)))))
  (is (= {:verdict :holds} (analyze '(leads-to parse-request (or :done :error)))))
  (is (= {:verdict :holds} (analyze '(never :error :done))))
  (testing "broken whatever the values: every way to the edge breaks it"
    (is (= {:verdict :broken :run "parse-request :ok -> validate-session :authorized -> fetch-profile :not-found -> :error"}
           (analyze '(never :error (after :validate-session/authorized)))))
    (is (= {:verdict :broken :run "parse-request :bad -> :error"}
           (analyze '(once fetch-profile)))))
  (testing "left to the values: a law"
    (is (= {:verdict :law :steps '#{fetch-profile} :start false}
           (analyze '(never (fetch-profile (fn [s] (neg? (:user-id s))))))))))

(deftest leads-to-waits-on-loops
  (let [g '{a {:again a, :on b} b {:ok :done}}]
    (is (= {:verdict :holds} (t/analyze (t/parse '(after a :done)) g 'a (constantly true))))
    (is (= :law (:verdict (t/analyze (t/parse '(leads-to a :done)) g 'a (constantly true)))))
    (is (= '[a a] (:loop (t/analyze (t/parse '(leads-to a :done)) g 'a (constantly true)))))))
