(ns writ.lean.system-budget-test
  "A spec's system (writ.lean.reachable, .temporal, .action, .action-live) is built and
  kernel-checked under a heartbeat budget and a wall-clock safety stop, as one build
  (writ-c7d.70): past the budget it stops and commits none of its declarations. The work off
  the clock, the libraries every system shares, spends neither (writ-c7d.71, writ-49w)."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.kernel.reduce :as kr]
            [writ.lean.action :as act]
            [writ.lean.action-live :as al]
            [writ.lean.clj-model.laws :as laws]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.reachable :as rch]
            [writ.lean.temporal :as tl]))

(use-fixtures :once core-support/isolated-session)

(def ^:private ps '[a b :done])
(def ^:private ts [{:from 'a :to 'b} {:from 'b :to 'a} {:from 'b :to :done}])

(defn- declared? [n] (some? (env/lookup (a/env) (name/from-string (str n)))))

(defn- stop-at
  "f, but with the heartbeat budget spent when it starts."
  [f]
  (fn [& args]
    (vreset! kr/*heartbeats* 0)
    (config/check-system!)
    (apply f args)))

(deftest a-system-past-its-budget-commits-nothing
  (laws/ensure-session!)
  (doseq [[label build! check-var thm]
          [["temporal" #(tl/spec-system! 'budget-tl ps ts #{0 2} :eventually false false) #'tl/check-live! ".live"]
           ["action" #(act/spec-system! 'budget-act ps ts false) #'act/check-always! ".always"]
           ["action-live" #(al/recurrent-system! 'budget-al ps ts #{0} false false) #'al/check-live! ".live"]
           ["reachable" #(rch/spec-system! 'budget-rch ps ts) #'rch/check-holds! ".holds"]]]
    (testing label
      (let [r (with-redefs-fn {check-var (stop-at @check-var)}
                #(rch/budgeted! config/*max-heartbeats* config/*timeout-ms* build!))]
        (is (:budget? r) (pr-str r))
        (is (= :heartbeats (:limit r)) (pr-str r))
        (is (config/budget-error? (:thrown r)))
        (is (integer? (:ms r)))
        (let [ok (rch/budgeted! config/*max-heartbeats* config/*timeout-ms* build!)
              G (:system (:value ok))]
          (is (some? G) (pr-str ok))
          (testing "the stopped build left nothing: built again, within its budget, it checks"
            (is (= (str G thm) (:theorem (:value ok))))
            (is (declared? (str G thm)))))))))

(deftest a-stopped-build-leaves-no-declaration
  (laws/ensure-session!)
  (let [G (atom nil)
        build-system! tl/build-system!
        r (with-redefs [tl/build-system! (fn [g thm forms]
                                           (reset! G g)
                                           (build-system! g thm forms))
                        tl/check-live! (stop-at tl/check-live!)]
            (rch/budgeted! config/*max-heartbeats* config/*timeout-ms* #(tl/spec-system! 'budget-left ps ts #{0} :eventually false false)))]
    (is (:budget? r))
    (is (some? @G))
    (is (not (declared? (str @G ".live"))) "the system was built, then the budget stopped its check")
    (is (not (declared? (str @G ".Theory"))))))

(deftest work-off-the-clock-is-not-charged
  (laws/ensure-session!)
  (let [install tl/install-library!
        r (with-redefs [tl/install-library! (fn [] (Thread/sleep 400) (install))]
            (rch/budgeted! config/*max-heartbeats* config/*timeout-ms* #(tl/spec-system! 'budget-off ps ts #{0} :leads-to false false)))]
    (is (some? (:value r)) (pr-str r))
    (is (>= (- (:ms r) (:charged-ms r)) 400) (pr-str (dissoc r :value)))
    (is (pos? (:heartbeats r)) (pr-str (dissoc r :value)))))
