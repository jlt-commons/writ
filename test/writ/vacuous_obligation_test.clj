(ns writ.vacuous-obligation-test
  "A ranking's obligation whose hypothesis no input meets is proved, vacuously: the
  transition it follows cannot fire from the region, which is all the ranking needs. A
  spec's own law whose hypothesis no input meets is not: it would test nothing."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour-induction :as ind]
            writ.spec-demo.event-counter-held-rank-spec
            writ.spec-demo.ewd840-proof-spec
            writ.spec-demo.inv-sink-spec
            writ.spec-demo.inv-sink-broken-spec
            writ.spec-demo.vacuous-hypothesis-spec))

(defn- law [r nm] (first (filter #(= nm (str (:law %))) (:laws r))))

(deftest a-transition-the-region-never-takes-is-proved-vacuous
  ;; :finish fires once termination is detected, and the region is where it is not
  (let [r (spec/check 'writ.spec-demo.ewd840-proof-spec {:seed 42 :adequacy false :cache false})
        l (law r "ewd840#temporal:liveness:rank:system:finish")]
    (is (= :proved (:status l)) (str (select-keys l [:unproved :detail])))
    (is (not (:no-hypothesis l)))))

(deftest an-event-enabled-only-at-the-goal-is-proved-vacuous
  ;; writ-c7d.41: :hold is enabled only where the counter has reached 3
  (let [r (spec/check 'writ.spec-demo.event-counter-held-rank-spec {:seed 1 :adequacy false :cache false})
        p (first (:temporals r))
        hold (first (filter #(re-find #"rank:system:hold" (str (:law %))) (:obligations p)))]
    (is (some? hold) (str (mapv :law (:obligations p))))
    (is (= :proved (:status hold)))
    (is (not-any? #(= :failed (:status %)) (:obligations p)) (str (:obligations p)))
    (is (not= :unproved (:verdict p)) (:text p))))

(deftest a-law-whose-hypothesis-never-holds-is-not-proved
  (let [r (spec/check 'writ.spec-demo.vacuous-hypothesis-spec {:seed 42 :adequacy false :cache false})
        l (law r "low-and-high")]
    (is (not= :proved (:status l)))
    (is (:no-hypothesis l))
    (testing "the check says so"
      (is (not (:ok r))))))

(deftest an-induction-obligation-from-a-position-no-state-reaches-is-proved-vacuous
  ;; writ-c7d.37: the invariant says no state is at fix, so fix:back's hypothesis never holds
  (let [r (spec/check 'writ.spec-demo.inv-sink-spec {:seed 42 :adequacy false :cache false})
        l (law r "inv-sink#invariant:unfixed:fix:back")
        inv (first (:invariants r))]
    (is (:ok r) (:message r))
    (is (= :proved (:status l)) (str (select-keys l [:status :unproved :detail])))
    (is (not (:no-hypothesis l)))
    (is (= :proved (:verdict inv)) (:text inv)))
  (testing "unproved, an obligation no trial met the hypothesis of decides nothing"
    (let [r (spec/check 'writ.spec-demo.inv-sink-spec {:seed 42 :adequacy false :cache false})
          e (get @spec/registry 'writ.spec-demo.inv-sink-spec)
          rs (mapv #(cond-> % (= 'inv-sink#invariant:unfixed:fix:back (:law %))
                      (assoc :status :tested :held 0 :unreachable-path true))
                   (:laws r))
          s (first (:summaries (ind/results-with 'writ.spec-demo.inv-sink-spec e rs {})))]
      (is (= :unproved (:verdict s)))
      (is (some #(re-find #"no trial met its hypothesis" %) (:unstated s)) (pr-str (:unstated s)))))
  (testing "a transition into the position from the region still fails"
    (let [r (spec/check 'writ.spec-demo.inv-sink-broken-spec {:seed 42 :adequacy false :cache false})
          inv (first (:invariants r))]
      (is (false? (:ok r)))
      (is (= :failed (:status (law r "inv-sink#invariant:unfixed:tick:fix"))))
      (is (= :not-inductive (:verdict inv)) (:text inv)))))
