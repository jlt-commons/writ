(ns writ.lean.temporal-test
  "Quint's liveness rules in writ's Lean library (lean/Quint/Liveness.lean, Apache-2.0,
  Copyright 2022 Informal Systems), and a behaviour graph's fair system: its liveness
  theorem proved from a ranking's obligations, held to holds_temporal% exactly and to the
  standard axioms, as quint/lean/Tests/TemporalProofs.lean closes ewd840's liveness and
  quint refuses a proof that does not state the property or rests on sorry."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.laws :as laws]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.lean.reachable :as rch]
            [writ.lean.temporal :as tl]))

(use-fixtures :once core-support/isolated-session)

(def ^:private ps '[a b :done])
(def ^:private ts [{:from 'a :to 'b} {:from 'b :to 'a} {:from 'b :to :done}])

(defn- refusal [f]
  (try (f) nil (catch Exception e (:writ.lean.temporal/refused (ex-data e)))))

(deftest the-rules
  (laws/ensure-session!)
  (rch/install-library!)
  (is (= :installed (tl/install-library!)))
  (doseq [t ["Writ.Liveness.eventually_of_leads_to_not" "Writ.Liveness.leads_to_by_rank"
             "Writ.Liveness.wf1_inv" "Writ.Liveness.wf_of_sf" "Writ.Liveness.leads_to_mono"
             "Writ.Liveness.always_eventually_of_leads_to_true" "Writ.Liveness.rank_wf"
             "Writ.Liveness.always_inv" "Writ.Liveness.leads_to_mono_inv" "Writ.Liveness.rank_wf_inv"]]
    (testing t
      (is (some? (rch/statement t)))
      (is (every? tl/allowed-axioms (a/collect-axioms t))))))

(deftest a-graph's-liveness-from-its-ranking
  (laws/ensure-session!)
  (doseq [kind [:leads-to :eventually :infinitely-often]
          within? [false true]
          strong? [false true]]
    (testing [kind within? strong?]
      (let [r (tl/spec-system! 'toy ps ts #{0 2} kind within? strong?)]
        (is (= (str (:system r) ".live") (:theorem r)))
        (is (every? tl/allowed-axioms (:axioms r))))))
  (testing "with no fair transition the obligations say the rank's region is empty, and it still checks"
    (is (some? (:theorem (tl/spec-system! 'toy ps ts #{} :leads-to false false)))))
  (testing "another fairness is another system"
    (is (not= (:system (tl/spec-system! 'toy ps ts #{0} :leads-to false false))
              (:system (tl/spec-system! 'toy ps ts #{0 2} :leads-to false false))))))

(deftest a-theorem-of-anything-else-is-refused
  (laws/ensure-session!)
  (let [{G :system} (tl/spec-system! 'toy ps ts #{0 2} :eventually false false)]
    (testing "a weaker statement"
      (rch/eval-forms! [(list 'a/theorem (symbol (str G ".weak")) []
                              (list 'forall ['th :- (symbol (str G ".Theory"))] 'True)
                              '(intro th) '(exact True.intro))])
      (is (= :statement (refusal #(tl/check-live! G (str G ".weak") :eventually false)))))
    (testing "the weak theorem is not the strong one's, nor another kind's"
      (is (= :statement (refusal #(tl/check-live! G (str G ".live") :eventually true))))
      (is (= :statement (refusal #(tl/check-live! G (str G ".live") :leads-to false)))))
    (testing "a proof by sorry rests on sorryAx"
      (binding [*out* (java.io.StringWriter.) *err* (java.io.StringWriter.)]
        (rch/eval-forms! [(list 'a/theorem (symbol (str G ".cheat")) [] (tl/live-form G :eventually false) '(sorry))]))
      (is (= :axioms (refusal #(tl/check-live! G (str G ".cheat") :eventually false)))))
    (testing "no theorem"
      (is (= :missing (refusal #(tl/check-live! G (str G ".nothing") :eventually false)))))))

(deftest a-missing-obligation-leaves-it-unproved
  ;; without the enabledness obligations the fairness premise gives nothing: no theorem
  (laws/ensure-session!)
  (rch/install-library!)
  (tl/install-library!)
  (let [G (tl/system-name 'gap [ps ts])
        forms (tl/system-forms G ps ts #{0 2} :eventually false false)
        obs (remove #(= :enabled (first (first %))) (tl/obligation-forms G ps ts #{0 2} :eventually false))
        A (symbol (str G ".assumptions"))
        weaker (list 'a/defn A ['th :- (symbol (str G ".Theory"))] 'Prop
                     (reduce (fn [acc p] (list 'And p acc)) (second (last obs)) (reverse (map second (butlast obs)))))
        forms' (mapv #(if (= A (second %)) weaker %) forms)]
    (is (thrown? Exception (binding [*out* (java.io.StringWriter.)] (rch/eval-forms! forms'))))
    (is (nil? (rch/statement (str G ".live"))))))

;; strongFairness.qnt's kettle as a system: init, a wait step left by its own fairness, then
;; the kettle's turn-on, turn-off, sensor and stabilize
(def ^:private kps '[init kettle])
(def ^:private kts [{:from 'init :to 'kettle} {:from 'kettle :to 'kettle} {:from 'kettle :to 'kettle}
                    {:from 'kettle :to 'kettle} {:from 'kettle :to 'kettle}])

(deftest sf1-and-the-entry-rules
  (laws/ensure-session!)
  (rch/install-library!)
  (tl/install-library!)
  (doseq [t ["Writ.Liveness.sf1_inv" "Writ.Liveness.rank_sf_inv" "Writ.Liveness.rank_down"
             "Writ.Liveness.enabled_by_rank" "Writ.Liveness.wf_from" "Writ.Liveness.sf_from"
             "Writ.Liveness.always_from" "Writ.Liveness.entry_left" "Writ.Liveness.leads_to_of_suffixes"
             "Writ.Action.eventually_of_suffix" "Writ.Action.always_eventually_of_suffix"]]
    (testing t
      (is (some? (rch/statement t)))
      (is (every? tl/allowed-axioms (a/collect-axioms t))))))

(deftest a-graph's-liveness-by-sf1-and-past-its-entry
  (laws/ensure-session!)
  (doseq [kind [:leads-to :eventually :infinitely-often]
          within? [false true]
          [opts why] [[{:lead {:fair #{1 2 3 4}}} "SF1, the sensor strongly fair, a second rank by the step's weak fairness"]
                      [{:lead {:fair #{1 2 3 4} :strong? true}} "the lead action strongly fair"]
                      [{:entry #{'init} :fair0 #{0}} "past init, under WF of the action leaving it"]
                      [{:entry #{'init} :fair0 #{0} :strong0? true} "the entry action strongly fair"]
                      [{:entry #{'init} :fair0 #{0} :lead {:fair #{1 2 3 4}}} "both"]]
          :let [opts (if (= :leads-to kind) (dissoc opts :fair0 :strong0?) opts)
                strong? (some? (:lead opts))]]
    (testing [kind within? why]
      (let [r (tl/shape-system! 'kettle (assoc opts :ps kps :ts kts :fair #{3} :kind kind :within? within? :strong? strong?))]
        (is (= (str (:system r) ".live") (:theorem r)))
        (is (every? tl/allowed-axioms (:axioms r))))))
  (testing "SF1's statement is not WF1's: the lead's fairness is an assumption of its own"
    (let [{G :system} (tl/shape-system! 'kettle {:ps kps :ts kts :fair #{3} :kind :eventually :within? false :strong? true
                                                  :lead {:fair #{1 2 3 4}}})]
      (is (= :statement (refusal #(tl/check-live! G (str G ".live") :eventually true)))))))

(deftest a-missing-lead-obligation-leaves-it-unproved
  ;; without L3, the lead action enabled where the second rank is above 0, no theorem
  (laws/ensure-session!)
  (rch/install-library!)
  (tl/install-library!)
  (let [opts {:entry #{'init} :fair0 #{0} :lead {:fair #{1 2 3 4}}}
        G (tl/system-name 'gap-lead [kps kts])
        forms (tl/shape-forms (assoc opts :G G :ps kps :ts kts :fair #{3} :kind :eventually :within? false :strong? true))
        obs (remove #(= :lead-enabled (first (first %))) (tl/obligation-forms G kps kts #{3} :eventually false opts))
        A (symbol (str G ".assumptions"))
        weaker (list 'a/defn A ['th :- (symbol (str G ".Theory"))] 'Prop
                     (reduce (fn [acc p] (list 'And p acc)) (second (last obs)) (reverse (map second (butlast obs)))))
        forms' (mapv #(if (= A (second %)) weaker %) forms)]
    (is (thrown? Exception (binding [*out* (java.io.StringWriter.)] (rch/eval-forms! forms'))))
    (is (nil? (rch/statement (str G ".live"))))))
