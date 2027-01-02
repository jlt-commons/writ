(ns writ.lean.system-budget-test
  "A spec's system (writ.lean.reachable, .temporal, .action, .action-live) is built and
  kernel-checked under a heartbeat budget and a wall-clock safety stop, as one build
  (writ-c7d.70): past the budget it stops and commits none of its declarations. The work off
  the clock, the libraries every system shares, spends neither (writ-c7d.71, writ-49w)."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.kernel.budget :as kr]
            [writ.lean.action :as act]
            [writ.lean.action-live :as al]
            [writ.lean.clj-model.laws :as laws]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.reachable :as rch]
            [writ.lean.surface.ingest :as ingest]
            [writ.lean.temporal :as tl]
            [writ.spec.behaviour-induction :as induction]))

(use-fixtures :once core-support/isolated-session)

(def ^:private ps '[a b :done])
(def ^:private ts [{:from 'a :to 'b} {:from 'b :to 'a} {:from 'b :to :done}])
(def ^:private ps2 '[x y z :end])
(def ^:private ts2 [{:from 'x :to 'y} {:from 'y :to 'z} {:from 'z :to 'x} {:from 'z :to :end}])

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
  (let [install tl/install-library!
        build! #(tl/spec-system! 'budget-off ps ts #{0} :leads-to false false)
        plain (induction/system-check {} build!)
        r (with-redefs [tl/install-library! (fn [] (Thread/sleep 400) (install))]
            (induction/system-check {} build!))]
    (is (= :kernel-checked (:status r)) (pr-str r))
    (is (>= (- (:ms r) (:charged-ms r)) 400) (pr-str r))
    (is (pos? (:heartbeats r)) (pr-str r))
    (is (= (:heartbeats plain) (:heartbeats r)) (pr-str [plain r]))))

(defn- answers-retains?
  "Does the global *answers-in* cache hold any environment or declaration naming `thm`?"
  [thm]
  (let [n (name/from-string (str thm))]
    (some (fn [[e ^java.util.IdentityHashMap ok]]
            (or (some? (env/lookup e n))
                (some #(= (str thm) (name/->string (:name %))) (.keySet ok))))
          a/*answers-in*)))

(deftest a-composition's-heartbeats-are-history-independent
  ;; writ-49w (#272): each composition runs in a session of its own from base-env (as
  ;; check-laws does), so its heartbeats are identical across runs and independent of
  ;; earlier compositions, and none of its declarations or environments leaks into the
  ;; process's session, structure registries, or collect-axioms environment cache.
  (laws/ensure-session!)
  (let [before-env (a/env)
        before-ingest-structs @ingest/structure-registry
        before-core-structs @a/structure-registry
        before-answers (mapv first a/*answers-in*)
        base @@#'laws/base-env]
    (doseq [[label build-a build-b]
            [["reachable" #(rch/spec-system! 'iso-a ps ts)
              #(rch/spec-system! 'iso-b ps2 ts2)]
             ["temporal" #(tl/spec-system! 'iso-a ps ts #{0 2} :eventually false false)
              #(tl/spec-system! 'iso-b ps2 ts2 #{1 3} :leads-to true true)]
             ["action" #(act/spec-system! 'iso-a ps ts false)
              #(act/spec-system! 'iso-b ps2 ts2 true)]
             ["action-live" #(al/recurrent-system! 'iso-a ps ts #{0} false false)
              #(al/recurrent-system! 'iso-b ps2 ts2 #{1} true true)]]]
      (testing label
        ;; A-then-B vs B-then-A from independently initialized composition baselines
        (reset! @#'laws/composition-env nil)
        (let [a1 (induction/system-check {} build-a)
              b1 (induction/system-check {} build-b)
              _ (reset! @#'laws/composition-env nil)
              b2 (induction/system-check {} build-b)
              a2 (induction/system-check {} build-a)
              n (:heartbeats a1)]
          (is (every? #(= :kernel-checked (:status %)) [a1 b1 b2 a2]) (pr-str [a1 b1 b2 a2]))
          (is (pos? n))
          (is (pos? (:heartbeats b1)))
          (is (= (:heartbeats a1) (:heartbeats a2)) "A spends the same heartbeats first and after B")
          (is (= (:heartbeats b1) (:heartbeats b2)) "B spends the same heartbeats after A and first")
          (testing "structure registries are unchanged after successful builds"
            (is (identical? before-ingest-structs @ingest/structure-registry))
            (is (identical? before-core-structs @a/structure-registry)))
          (testing "a budget of exactly those checks it, one fewer stops with :budget"
            (let [exact (induction/system-check {:max-heartbeats n} build-a)
                  stopped (induction/system-check {:max-heartbeats (dec n)} build-a)]
              (is (= :kernel-checked (:status exact)))
              (is (= [:not-checked :budget] ((juxt :status :reason) stopped)))
              (is (identical? before-ingest-structs @ingest/structure-registry))
              (is (identical? before-core-structs @a/structure-registry))))
          (testing "nothing leaks into the process's session, base-env, or global *answers-in*"
            (doseq [thm (keep :theorem [a1 b1 b2 a2])]
              (is (not (declared? thm)))
              (is (not (answers-retains? thm))))
            (is (identical? before-env (a/env)))
            (is (identical? base @@#'laws/base-env))
            (let [after-answers (vec (map first a/*answers-in*))]
              (is (<= (count after-answers) (count before-answers)))
              (is (every? (fn [env] (some #(identical? env %) before-answers))
                          after-answers)))))))))
