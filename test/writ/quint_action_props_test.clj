(ns writ.quint-action-props-test
  "Action properties of quint's (Apache-2.0, Copyright 2022 Informal Systems), each with
  quint's verdict: testFixture/apalache/actionProperties.qnt, Hillel Wayne's examples,
  whose verdicts integration-tests/verification.md gives (TLC); ewd840.qnt's
  NeverChangeColor and AllNodesTerminateIfNoMessages*, the .qnt's comments; and
  BinSearch.qnt's Progress, as TLA+ states it.  Each is searched from quint's initial
  states; the ones writ proves, by induction or by the model check, are checked too."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec.liveness :as lv]
            [writ.trace :as trace]
            writ.spec-demo.action-append-only-log-spec
            writ.spec-demo.action-client-queue-impatient-spec
            writ.spec-demo.action-client-queue-spec
            writ.spec-demo.action-concurrent-adversary-spec
            writ.spec-demo.action-concurrent-transitions-spec
            writ.spec-demo.action-conditional-spec
            writ.spec-demo.action-conditional-transitions-spec
            writ.spec-demo.action-credits-spec
            writ.spec-demo.action-credits-unguarded-spec
            writ.spec-demo.action-intro-spec
            writ.spec-demo.action-lock-spec
            writ.spec-demo.action-lock-stealing-spec
            writ.spec-demo.action-non-null-spec
            writ.spec-demo.action-notes-spec
            writ.spec-demo.action-server-status-spec
            writ.spec-demo.action-sticky-flag-spec
            writ.spec-demo.action-transitions-spec
            writ.spec-demo.bin-search-spec
            writ.spec-demo.ewd840-action-spec))

(use-fixtures :once core-support/isolated-session)

(def ^:private action-properties
  "module (writ's spec), quint's init, then each property with quint's verdict."
  '{action-intro-spec [{:x 1} increasing :holds jumps-violated :violated next-holds :holds]
    action-conditional-spec [{:disabled false :x 0 :y 0} kill-switch-violated :violated lockstep :holds
                             machine-keeps-inv :holds world-keeps-inv-violated :violated]
    action-credits-unguarded-spec [{:owner {1 "a" 2 "b"}} change-prop-violated :violated]
    action-server-status-spec [{:status :offline} no-skip-boot :holds never-online-violated :violated]
    action-transitions-spec [{:state :a} valid-transitions :holds never-back-to-a-violated :violated]
    action-conditional-transitions-spec [{:state :a :x 0} ab-increments :holds only-ac-decrements :holds
                                         cb-increments-violated :violated]
    action-concurrent-transitions-spec [{:machines {:m1 :a :m2 :a :m3 :a}} machines-transitions :holds]
    action-concurrent-adversary-spec [{:machines {:m1 :a :m2 :a :m3 :a}} machines-transitions :violated]
    action-lock-spec [{:lock :none} lock-release :holds]
    action-lock-stealing-spec [{:lock :none} lock-release :violated]
    action-append-only-log-spec [{} append-only :holds log-frozen-violated :violated]
    action-sticky-flag-spec [{:n 0 :flag false} flag-sticks :holds never-set-violated :violated]
    action-non-null-spec [{:value :none} stays-non-null :holds frozen-once-set-violated :violated]
    action-client-queue-spec [{:curr "c1" :queue {"c1" 2 "c2" 2}} sticky-client :holds]
    action-client-queue-impatient-spec [{:curr "c1" :queue {"c1" 2 "c2" 2}} sticky-client :violated]
    action-notes-spec [{:x 0 :safe true} rare-world-resilient :holds rare-world-resilient-violated :violated
                     machine-infinitely-often :holds machine-infinitely-often-violated :violated]})

(deftest action-properties-qnt
  (doseq [[m [x & pvs]] action-properties
          [p want] (partition 2 pvs)
          :let [s (str "writ.spec-demo." m)]]
    (testing (str m " " p)
      (is (= want (:verdict (lv/search s (str p) x 20 {}))))
      (when (= :violated want)
        (is (= [] (trace/problems (lv/lasso-trace s (str p) x 20))))))))

(deftest credits-past-the-search's-bound
  ;; TLC explores the 1200-odd states of credits; a search of its own from the input stops
  ;; at max-states, 1000.  The spec asks for a model check, whose search sees every state,
  ;; so the temporal search from the input is that search's graph from it, complete: its
  ;; verdict holds, not bounded.  The model check's certificate is closed and each step
  ;; from it meets changeProp; the first step's law, over every input, is tested: it is
  ;; false over open records (writ-c7d.62).
  (let [s 'writ.spec-demo.action-credits-spec
        r (lv/search (str s) "change-prop" '{:owner {1 "a" 2 "b"}} 20 {})]
    (is (= :holds (:verdict r)))
    (is (= :model-check (:shared r)))
    (is (< lv/max-states (:states r)))
    (testing "without the model check's graph the search of its own is cut at max-states"
      (with-redefs [lv/shared-graph (constantly nil)]
        (is (= :bounded (:verdict (lv/search (str s) "change-prop" '{:owner {1 "a" 2 "b"}} 21 {}))))))
    (let [r (spec/check s {:seed 42 :adequacy false :cache false})
          p (first (:temporals r))
          search (first (filter #(= (:search p) (:law %)) (:laws r)))]
      (is (= :tested (:status search)))
      (is (= :tested (:verdict p)))
      (is (= :model-check (:route p)))
      (is (= ["the obligations are tested, not proved: action-props#model:temporal:change-prop:init:begin"] (:reasons p)))
      (is (every? #(contains? #{:proved :evaluated :tested} (:status %)) (:obligations p))))))

(def ^:private proved
  "The properties writ proves by induction over the transitions, its laws proved and the
  composition kernel-checked, with the routing (an environment-driven model)."
  '{action-intro-spec [increasing next-holds]
    action-conditional-spec [lockstep machine-keeps-inv]
    action-server-status-spec [no-skip-boot]
    action-transitions-spec [valid-transitions]
    action-conditional-transitions-spec [ab-increments only-ac-decrements]
    action-concurrent-transitions-spec [machines-transitions]
    action-lock-spec [lock-release]
    action-sticky-flag-spec [flag-sticks]
    action-non-null-spec [stays-non-null]
    action-client-queue-spec [sticky-client]
    action-append-only-log-spec [append-only]})

(deftest the-ones-writ-proves
  (doseq [[m ps] proved
          :let [r (spec/check (symbol (str "writ.spec-demo." m)) {:seed 42 :adequacy false :cache false})]
          p ps
          :let [t (first (filter #(= p (:property %)) (:temporals r)))]]
    (testing (str m " " p)
      (is (= :proved (:verdict t)) (:text t))
      (is (= :kernel-checked (get-in t [:kernel :status]))))))

(defn- tuples [vs k] (if (zero? k) [[]] (for [t (tuples vs (dec k)) v vs] (conj t v))))

(def ^:private ewd840-inputs
  (for [a (tuples [true false] 3) c (tuples [:white :black] 3) t [0 1 2]] {:active a :color c :tpos t}))

(deftest ewd840-steps
  (let [s "writ.spec-demo.ewd840-action-spec"
        v (fn [p x] (:verdict (lv/search s p x 20 {})))]
    (testing "NeverChangeColor: a non-property, broken by a probe that paints node 0 white"
      (is (some #(= :violated (v "never-change-color" %)) ewd840-inputs))
      (let [x {:active [false false false] :color [:black :white :white] :tpos 0}
            t (lv/lasso-trace s "never-change-color" x 20)]
        (is (= [] (trace/problems t)))
        (is (= [:black :white] (map #(get-in t [:meta :breaks % :color 0]) [:before :after])))))
    (testing "AllNodesTerminateIfNoMessages, and under System's fairness, does not hold"
      (doseq [p ["all-nodes-terminate-if-no-messages" "all-nodes-terminate-if-no-messages-fair-system"]]
        (is (some #(= :violated (v p %)) ewd840-inputs))))
    (testing "under step's fairness it holds from each of the 192 initial states"
      (is (= {:holds 192} (frequencies (map #(v "all-nodes-terminate-if-no-messages-fair-step" %) ewd840-inputs)))))))

(deftest bin-search-progress
  (let [s "writ.spec-demo.bin-search-spec"
        x {:low 0 :high 9 :terminated false :ret 0 :steps 0}]
    (is (= :holds (:verdict (lv/search s "progress" x 20 {}))))
    (is (= :violated (:verdict (lv/search s "low-rises-violated" x 20 {}))))))
