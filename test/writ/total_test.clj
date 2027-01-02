(ns writ.total-test
  "Totality: every signed fn returns, without throwing, on every input its
  ann admits, as proving a law in Lynx proves the code returns."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.prove :as prover]
            [writ.prove.check :as check]
            [writ.prove.scheme :as sc]
            [writ.prove.translate :as tr]
            [writ.spec :as spec]))

(defn- law-result [report nm]
  (first (filter #(= nm (:law %)) (:laws report))))

(def ^:private report
  (delay (spec/check 'writ.spec-demo.totality-spec {:seed 42 :adequacy false})))

(deftest a-law-proved-for-every-input-does-not-hide-a-throw
  (let [r @report]
    (testing "the law about the result is still proved: it is about inputs that return"
      (is (= :proved (:status (law-result r 'a-pair-has-at-most-two)))))
    (testing "but pair-at reads one past the end of a long vector, and its totality fails"
      (let [t (law-result r 'pair-at:total)]
        (is (= :failed (:status t)) (pr-str t))
        (is (< 64 (count (get-in t [:counterexample 'v]))) (pr-str (:counterexample t)))))
    (is (not (:ok r)))
    (is (str/includes? (:message r) "pair-at:total") (:message r))))

(deftest a-fn-no-law-mentions-is-still-run-for-throws
  (let [t (law-result @report 'ratio:total)]
    (is (= :failed (:status t)) (pr-str t))
    (is (= 0 (get-in t [:counterexample 'b])))))

(deftest a-guarded-fn-is-proved-total
  (is (= :proved (:status (law-result @report 'safe-pair-at:total)))))

(deftest a-recursive-fn-is-proved-total-by-induction
  (testing "the recursive call is taken at the fn's own totality, on a smaller Nat"
    (is (= :proved (:status (law-result @report 'sum-to:total))))))

(deftest totality-is-an-obligation
  (let [ids (set (map :id (spec/obligations 'writ.spec-demo.totality-spec)))]
    (is (contains? ids "total.pair-at"))
    (is (contains? ids "total.sum-to"))))

(deftest a-fn-a-law-says-throws-is-partial-by-design
  (let [r (spec/check 'writ.spec-demo.ref-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (nil? (law-result r 'at:total)))))

(deftest a-recursive-call-outside-the-fns-domain-is-not-taken-at-its-totality
  (let [t (law-result @report 'countdown:total)]
    (is (= :failed (:status t)) (pr-str t))
    (is (not (:prover-bug t)))))

(deftest a-call-of-a-fn-proved-total-is-taken-at-its-totality
  (is (= :proved (:status (law-result @report 'sum-pairs:total)))))

(deftest a-totality-law-adds-no-notes-about-its-own-clause
  (is (not (re-find #":total`: .* was never false" (:message @report))) (:message @report)))

(deftest the-prover-alone-does-not-take-a-call-past-its-requires-at-its-totality
  (testing "with no trials to find the throw, countdown is still not proved total"
    (let [r (spec/check 'writ.spec-demo.totality-spec {:seed 42 :adequacy false :trials 0 :cache false})
          t (law-result r 'countdown:total)]
      (is (not= :proved (:status t)) (pr-str t))
      (is (not (:prover-bug t))))))

(deftest a-proved-spec-asks-only-that-totality-is-tested
  (let [r (spec/check 'writ.spec-demo.total-walk-spec {:seed 42 :adequacy false})]
    (is (:ok r) (:message r))
    (is (= :tested (:status (law-result r 'total-of:total))))
    (is (= :proved (:status (law-result r 'twice:total))))))

(deftest a-total-spec-asks-that-totality-is-proved
  (let [r (spec/check 'writ.spec-demo.total-walk-spec {:seed 42 :adequacy false :require :total})]
    (is (not (:ok r)))
    (is (= :unproved (:status (law-result r 'total-of:total))))
    (is (= :proved (:status (law-result r 'twice:total))))
    (is (str/includes? (:message r) "of totality too") (:message r))
    (testing "its advice is one a spec can take: a totality law is no law of the spec's to relax"
      (is (not (str/includes? (:message r) "(law total-of:total {:require :tested")) (:message r))
      (is (str/includes? (:message r) "{:kernel true}") (:message r)))))

(deftest weakening-total-to-proved-is-a-weaker-spec
  (let [strong (spec/check 'writ.spec-demo.total-walk-spec {:seed 42 :adequacy false :require :total})
        weak (spec/check 'writ.spec-demo.total-walk-spec {:seed 42 :adequacy false})
        a (spec/attest (:writ.spec/record strong) (:writ.spec/record weak))]
    (is (some #(= {:law 'total-of:total :what :require-lowered} (select-keys % [:law :what]))
              (:weakened a))
        (pr-str a))))

(deftest a-fn-of-several-anns-is-total-on-the-inputs-one-of-them-admits
  (testing "award takes [Fresh Pos] or [Active Nat]: a fresh member and 0 fit neither"
    (let [r (spec/check 'writ.spec-demo.member-frame-spec {:seed 42 :adequacy false})
          t (law-result r 'award:total)]
      (is (not= :failed (:status t)) (pr-str (select-keys t [:status :counterexample :detail])))
      (is (= :proved (:status t))))))

(deftest forged-rewriting-trace-cannot-prove-totality
  (let [[defs own] (prover/definitions [['writ.spec-demo.totality
                                         '[(ns writ.spec-demo.totality)
                                           (defn ratio [a b] (quot a b))]]])
        opts {:defs defs :tenv {} :types '{a Nat b Nat} :total true}
        g (sc/goal (tr/context own) '[a b] '(or (writ.spec-demo.totality/ratio a b) true))]
    (testing "a forged rewriting trace is rejected for a :total obligation"
      (let [res (check/check-proof opts g {:by :cases :proofs [{:by :rewriting}]})]
        (is (not (:ok res)))
        (is (re-find #"totality" (str (:reason res))))))
    (testing "a forged induction trace is rejected for a :total obligation"
      (let [res (check/check-proof opts g {:by :induction :on 'a :ty 'Nat
                                           :cases [{:case "a = 0" :proof [{:by :rewriting}]}
                                                   {:case "a = a-p + 1" :proof [{:by :rewriting}]}]})]
        (is (not (:ok res)))
        (is (re-find #"totality" (str (:reason res))))))))
