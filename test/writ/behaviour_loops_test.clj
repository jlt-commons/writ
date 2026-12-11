(ns writ.behaviour-loops-test
  "The steps after a loop that changes what it passes round: composed
  from the loop's root, over any value of its type that meets its `at`,
  the loop's invariant, with laws that the loop keeps both."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]))

(defn- entry [spec-ns] (require spec-ns) (get @spec/registry spec-ns))

(defn- law-of [spec-ns nm]
  (first (filter #(= nm (:name %)) (bh/behaviour-laws spec-ns (entry spec-ns)))))

(defn- law [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(defn- held? [r nm] (contains? #{:proved :tested} (:status (law r nm))))

(defn- check [spec-ns] (spec/check spec-ns {:seed 42 :adequacy false}))

(defn- mentions? [form x] (boolean (some #(= x %) (tree-seq coll? seq form))))

(deftest the-first-step-is-the-root-of-its-loop
  (testing "every law of the graph composes, none walks"
    (is (not-any? :walked (bh/behaviour-laws 'writ.spec-demo.ticket-hunt-spec (entry 'writ.spec-demo.ticket-hunt-spec)))))
  (testing "what reaches reserve is any value of :in's type"
    (is (= '[reserve__in {:seat Int, :paid Int}]
           (second (:prop (law-of 'writ.spec-demo.ticket-hunt-spec 'ticket-hunt:issue))))))
  (let [r (check 'writ.spec-demo.ticket-hunt-spec)]
    (is (:ok r) (:message r))
    (testing "and the loop keeps that type"
      (is (held? r 'ticket-hunt:reserve#loop) (:message r)))))

(deftest an-at-on-the-root-is-the-loops-invariant
  (let [hyp '(<= 0 (:seat reserve__in))]
    (testing "the steps after the loop range over values that meet it"
      (is (mentions? (:prop (law-of 'writ.spec-demo.ticket-hunt-laws-spec 'ticket-hunt:pay:at)) hyp)))
    (testing "its law ranges over what arrives at the root: :in, and what comes round from a value that meets it"
      (let [p (:prop (law-of 'writ.spec-demo.ticket-hunt-laws-spec 'ticket-hunt:reserve:at))]
        (is (= '[in {:seat Nat, :paid Int} reserve__in {:seat Nat, :paid Int}] (second p)))
        (is (mentions? p hyp)))))
  (let [r (check 'writ.spec-demo.ticket-hunt-laws-spec)]
    (is (:ok r) (:message r))
    (doseq [l '[ticket-hunt:reserve:at ticket-hunt:reserve#loop ticket-hunt:pay:at ticket-hunt:issue:issued:ensures]]
      (is (held? r l) (str l "\n" (:message r))))))

(deftest an-invariant-the-loop-breaks-fails
  (let [r (check 'writ.spec-demo.ticket-hunt-slip-spec)]
    (is (not (:ok r)))
    (is (= :failed (:status (law r 'ticket-hunt:reserve:at))) (:message r))
    (is (str/includes? (:message r) "every value that reaches reserve must meet (not= 3 (:seat s))") (:message r))))

(deftest a-step-whose-inputs-keep-an-inferred-shape-is-the-root
  (testing "circle is no first step and has no ann, but what reaches it is {:n Int}, round the loop too"
    (let [l (law-of 'writ.spec-demo.spiral-spec 'spiral:circle)]
      (is (nil? (:walked l)))
      (is (= '[circle__in {:n Int}] (second (:prop l))))))
  (let [r (check 'writ.spec-demo.spiral-spec)]
    (is (:ok r) (:message r))
    (is (held? r 'spiral:circle#loop) (:message r))))

(deftest the-loop-laws-are-kernel-checked
  (let [r (spec/check 'writ.spec-demo.ticket-hunt-laws-spec {:seed 42 :adequacy false :kernel {:budget-ms 600000}})]
    (doseq [nm '[ticket-hunt:reserve ticket-hunt:reserve#loop ticket-hunt:reserve:at ticket-hunt:pay ticket-hunt:pay:at
                 ticket-hunt:issue ticket-hunt:issue:issued:ensures]
            :let [l (law r nm)]]
      (is (= :kernel-checked (get-in l [:kernel :status])) (str nm " " (get-in l [:kernel :detail]))))))

(deftest the-plan-shows-the-root
  (let [p (spec/plan 'writ.spec-demo.ticket-hunt-laws-spec)]
    (is (str/includes? p "laws over any {:seat Nat, :paid Int} that meets its `at`, what reaches it from :in and round its loop") p)
    (is (re-find #"ticket-hunt:reserve#loop +what comes round its loop to it is of its type again" p) p)
    (is (str/includes? p "composed from what reaches reserve, the root of its loop (1 path)") p)
    (is (str/includes? p "reserve -> reserve, which changes what it passes on; at `reserve`, its root") p)))
