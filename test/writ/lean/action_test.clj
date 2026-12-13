(ns writ.lean.action-test
  "□[A]_v in writ's Lean library (writ.lean.action): the rule, and a behaviour graph's
  action system, its theorem proved from one obligation per transition, held to its
  statement exactly and to the standard axioms; a missing obligation, or a theorem of
  something else, is refused."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.action :as act]
            [writ.lean.clj-model.laws :as laws]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.lean.reachable :as rch]))

(use-fixtures :once core-support/isolated-session)

(def ^:private ps '[a b :done])
(def ^:private ts [{:from 'a :to 'b} {:from 'b :to 'a} {:from 'b :to :done}])

(defn- refusal [f]
  (try (f) nil (catch Exception e (::act/refused (ex-data e)))))

(deftest the-rule
  (laws/ensure-session!)
  (rch/install-library!)
  (is (= :installed (act/install-library!)))
  (is (some? (rch/statement "Writ.Action.always_action_inv")))
  (is (every? act/allowed-axioms (a/collect-axioms "Writ.Action.always_action_inv"))))

(deftest a-graph's-action-property-from-its-obligations
  (laws/ensure-session!)
  (doseq [whole? [false true]]
    (testing (if whole? "the whole state as the view" "a view")
      (let [r (act/spec-system! 'toy ps ts whole?)]
        (is (= (str (:system r) ".always") (:theorem r)))
        (is (every? act/allowed-axioms (:axioms r))))))
  (testing "the obligations: a keep and an act per transition"
    (is (= [[:keep 0] [:keep 1] [:keep 2] [:act 0] [:act 1] [:act 2]]
           (map first (act/obligation-forms "G" ps ts))))))

(deftest a-theorem-of-anything-else-is-refused
  (laws/ensure-session!)
  (let [{G :system} (act/spec-system! 'toy ps ts false)]
    (testing "a weaker statement"
      (rch/eval-forms! [(list 'a/theorem (symbol (str G ".weak")) []
                              (list 'forall ['th :- (symbol (str G ".Theory"))] 'True)
                              '(intro th) '(exact True.intro))])
      (is (= :statement (refusal #(act/check-always! G ps (str G ".weak"))))))
    (testing "a proof by sorry rests on sorryAx"
      (binding [*out* (java.io.StringWriter.) *err* (java.io.StringWriter.)]
        (rch/eval-forms! [(list 'a/theorem (symbol (str G ".cheat")) [] (act/always-form G ps) '(sorry))]))
      (is (= :axioms (refusal #(act/check-always! G ps (str G ".cheat"))))))
    (testing "no theorem"
      (is (= :missing (refusal #(act/check-always! G ps (str G ".nothing"))))))))

(deftest a-missing-obligation-leaves-it-unproved
  ;; without the act obligation of the step from b to a, that step may break [A]_v: no theorem
  (laws/ensure-session!)
  (rch/install-library!)
  (act/install-library!)
  (let [G (act/system-name 'gap [ps ts])
        forms (act/system-forms G ps ts false)
        obs (remove #(= [:act 1] (first %)) (act/obligation-forms G ps ts))
        A (symbol (str G ".assumptions"))
        weaker (list 'a/defn A ['th :- (symbol (str G ".Theory"))] 'Prop
                     (reduce (fn [acc p] (list 'And p acc)) (second (last obs)) (reverse (map second (butlast obs)))))
        forms' (mapv #(if (= A (second %)) weaker %) forms)]
    (is (thrown? Exception (binding [*out* (java.io.StringWriter.)] (rch/eval-forms! forms'))))
    (is (nil? (rch/statement (str G ".always"))))))
