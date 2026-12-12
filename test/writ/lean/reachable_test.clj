(ns writ.lean.reachable-test
  "Veil's reachable states and inductive invariants in writ's Lean library, and Quint's
  holds% of a behaviour graph's system: admitted by the kernel, proved from the graph's
  obligations, and a theorem held to holds% exactly, on the standard axioms only (as
  quint/testFixture/veil's semaphore proofs are: a weaker statement or a sorry is refused)."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.laws :as laws]
            [writ.lean.core-support :as core-support]
            [writ.lean.reachable :as rch]))

(use-fixtures :once core-support/isolated-session)

(def ^:private ps '[a b :done])
(def ^:private ts [{:from 'a :to 'b} {:from 'b :to 'a} {:from 'b :to :done}])

(defn- refusal [f]
  (try (f) nil (catch Exception e (:writ.lean.reachable/refused (ex-data e)))))

(deftest the-library
  (laws/ensure-session!)
  (is (= :installed (rch/install-library!)))
  (doseq [t ["Writ.RTS.reachable_assumptions" "Writ.RTS.invariant_of_inductive"
             "Writ.RTS.Invariant.mono" "Writ.RTS.not_invariant_of_reachable"]]
    (testing t
      (is (some? (rch/statement t)))
      (is (every? rch/allowed-axioms (writ.lean.core/collect-axioms t))))))

(deftest holds-of-a-graph
  (laws/ensure-session!)
  (let [r (rch/spec-system! 'toy ps ts)
        G (:system r)]
    (testing "holds% is proved from the obligations, one per transition, and the first state's"
      (is (= (str G ".holds") (:theorem r)))
      (is (every? rch/allowed-axioms (:axioms r))))
    (testing "Quint's reachable_induction is admitted for it"
      (is (some? (rch/statement (str G ".reachable_induction")))))
    (testing "another graph is another system"
      (is (not= G (:system (rch/spec-system! 'toy ps (pop ts))))))
    (testing "a theorem of anything but holds% I is refused, as a weaker one would pass"
      (rch/eval-forms! [(list 'a/theorem (symbol (str G ".weak")) []
                              (list 'forall ['th :- (symbol (str G ".Theory"))] 'True)
                              '(intro th) '(exact True.intro))])
      (is (= :statement (refusal #(rch/check-holds! G (str G ".weak"))))))
    (testing "a proof of holds% by sorry rests on sorryAx, and is refused"
      (binding [*out* (java.io.StringWriter.) *err* (java.io.StringWriter.)]
        (rch/eval-forms! [(list 'a/theorem (symbol (str G ".cheat")) [] (rch/holds-form G) '(sorry))]))
      (is (= :axioms (refusal #(rch/check-holds! G (str G ".cheat"))))))
    (testing "no theorem, refused"
      (is (= :missing (refusal #(rch/check-holds! G (str G ".nothing"))))))))

(deftest a-missing-obligation-leaves-it-unproved
  ;; Step with a transition the assumptions say nothing of: holds% does not follow
  (laws/ensure-session!)
  (rch/install-library!)
  (let [G (rch/system-name 'gap [ps ts])
        forms (rch/system-forms G ps ts)
        weaker (rch/system-forms G ps (pop ts))
        assumptions-of #(first (filter (fn [f] (= (symbol (str G ".assumptions")) (second f))) %))
        forms' (mapv #(if (= % (assumptions-of forms)) (assumptions-of weaker) %) forms)]
    (is (thrown? Exception (binding [*out* (java.io.StringWriter.)] (rch/eval-forms! forms'))))
    (is (nil? (rch/statement (str G ".holds"))))))
