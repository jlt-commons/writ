(ns writ.lean.clj-model-rules-test
  "writ's rewrite rules as kernel theorems about the Clojure model (writ.lean.clj-model.rules,
  writ-x9d.6): each rule writ applies is proved by the kernel, or applied only as a tested
  rule and named by every proof that rests on it; a false rule is refused by the kernel and
  never applied."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.lean.clj-model.rule-proofs :as rp]
            [writ.lean.clj-model.rules :as kr]
            [writ.prove.rewrite.rules :as rules]))

(def ^:private by-name (into {} (map (juxt first identity) rules/pattern-rules)))

(deftest writ-rules-are-kernel-theorems
  (let [verdicts (rules/kernel-check!)
        proved (set (keep (fn [[n v]] (when (= :proved (:status v)) n)) verdicts))
        expected (set (keep (fn [[n :as r]] (when-not (or (map? (kr/statements r)) (rp/unproved n)) n))
                            rules/pattern-rules))]
    (testing "every modelled rule the scripts are known to prove, the kernel proves"
      (is (= expected proved)
          (pr-str {:not-proved (sort (remove proved expected))
                   :newly-proved (sort (remove expected proved))})))
    (testing "the rest are unmodelled or unproved, never refused: a writ rule the kernel refuses is a bug"
      (doseq [[n v] verdicts :when (not (proved n))]
        (is (contains? #{:unmodelled :unproved} (:status v)) (pr-str [n v]))))
    (testing "a rule the model cannot state says why"
      (is (= :unmodelled (:status (verdicts 'apply-sum-nil))))
      (is (= :unmodelled (:status (verdicts 'sequential-fn)))))))

(def ^:private false-rules
  "Wrong rules shaped as writ's (rest-nil, count-empty, first-empty, not-sq): (rest nil) is (),
  not nil; an empty seq counts 0; first of one is nil; a seq is truthy. Each with a term its
  left side matches."
  '[[[rest-nil-wrong [:call rest [:nil]] [:nil]] [:call rest [:nil]]]
    [[count-empty-wrong [:call count [:sq [:enil]]] [:lit 1]] [:call count [:sq [:enil]]]]
    [[first-empty-wrong [:call first [:sq [:enil]]] [:lit 0]] [:call first [:sq [:enil] :vector]]]
    [[not-sq-wrong [:call not [:sq ?E]] [:lit true]] [:call not [:sq [:econs [:lit 1] [:enil]]]]]])

(deftest a-false-rule-is-refused-and-never-applied
  (doseq [[[n :as r] t] false-rules]
    (testing (str n)
      (is (= :refused (:status (kr/check-rule! r))))
      (is (= :refuted (:status (rules/rule-status r))))
      ;; its left side matches the term, and writ does not rewrite by it
      (is (some? (rules/match-rule r t)))
      (is (nil? (rules/apply-patterns [r] t))))))

(deftest the-true-rule-of-the-same-shape-is-proved-and-applied
  (let [r (by-name 'rest-nil)]
    (is (= :proved (:status (kr/check-rule! r))))
    (is (= :proved (:status (rules/rule-status r))))
    (is (= [:sq [:enil]] (rules/apply-patterns [r] [:call 'rest [:nil]])))))

(deftest a-tested-rule-is-applied-and-named
  (let [r (by-name 'apply-sum-nil)
        used (atom #{})]
    (is (= :tested (:status (rules/rule-status r))))
    (is (= [:lit 0] (binding [rules/*used* used]
                      (rules/apply-patterns [r] [:call 'apply [:cfn '+] [:nil]]))))
    (is (= #{'apply-sum-nil} @used))))

(deftest a-rule-is-tested-until-the-kernel-has-checked-it
  ;; a copy of rest-nil no session has checked: sampled, applied and named; once the kernel
  ;; proves it, applied and not named
  (let [r (assoc (by-name 'rest-nil) 0 'rest-nil-unchecked)
        t [:call 'rest [:nil]]
        used (atom #{})]
    (is (nil? (kr/verdict r)))
    (is (= :tested (:status (rules/rule-status r))))
    (is (= [:sq [:enil]] (binding [rules/*used* used] (rules/apply-patterns [r] t))))
    (is (= #{'rest-nil-unchecked} @used))
    (is (= :proved (:status (first (vals (rules/kernel-check! [r]))))))
    (reset! used #{})
    (is (= [:sq [:enil]] (binding [rules/*used* used] (rules/apply-patterns [r] t))))
    (is (= #{} @used))))
