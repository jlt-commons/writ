(ns writ.lean.clj-model-lemmas-test
  "A proof namespace's lemmas, once kernel-checked, cited by the laws checked after them
  (writ.lean.clj-model.lemmas, writ-x9d.4); a lemma that is false, failed or was only tested
  is never cited."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec-demo.kernel-lemmas]
            [writ.spec-demo.kernel-lemmas-proof]
            [writ.spec-demo.kernel-lemmas-spec]))

(use-fixtures :once core-support/isolated-session)

(def ^:private K 'writ.spec-demo.kernel-lemmas)
(def ^:private G 'writ.spec-demo.kernel-lemmas/grade)

(def ^:private opts
  "A budget the laws over three and four grades run out of when they split grade's branches
  themselves (about 320k heartbeats over three, past 10M over four), and fit when they cite
  that a grade is 0 to 7."
  {:max-heartbeats 200000 ::kl/anns {G {:params '[Int] :ret 'Int}}})

(defn- in-range [hi] {:law 'grade-in-range :lemma true :status :proved
                      :prop (list 'forall '[x Int] (list '<= 0 (list G 'x) hi))})

(defn- sum-law
  "A law (or lemma) that n grades sum to at most 7n."
  [nm vs & [lemma?]]
  (cond-> {:law nm :status :proved
           :prop (list 'forall (vec (mapcat (fn [v] [v 'Int]) vs))
                       (list '<= (cons '+ (map #(list G %) vs)) (* 7 (count vs))))}
    lemma? (assoc :lemma true)))

(defn- verdicts [{:keys [results]}]
  (into {} (map (fn [r] [(:law r) (get-in r [:kernel :status])])) results))

(defn- reason [{:keys [results]} law]
  (some #(when (= law (:law %)) (get-in % [:kernel :reason])) results))

(deftest a-law-checks-only-with-the-lemma
  (let [three (sum-law 'three '[x y z])]
    (testing "without the lemma the law splits every grade's branches and runs out of budget"
      (let [r (kl/check-laws K [three] {} opts)]
        (is (= :budget (reason r 'three)))))
    (testing "with it the law is kernel-checked, and the lemma has its own :kernel entry"
      (let [r (kl/check-laws K [(in-range 7) three] {} opts)]
        (is (= {'grade-in-range :kernel-checked 'three :kernel-checked} (verdicts r)))
        (testing "a lemma counts toward no law"
          (is (= 1 (:laws (kl/coverage (:results r)))))
          (is (= '[three] (mapv :law (get-in r [:evidence :laws])))))
        (testing "the export carries the lemma and the lift it cites, and writ.bundle.kernel
                  admits them on Init and holds the law's theorem to its statement"
          (is (= {:ok true :kernel-checked '[three]}
                 ((requiring-resolve 'writ.bundle.kernel/verify) (:evidence r) '#{three}))))))))

(deftest a-false-failed-or-unproved-lemma-is-never-cited
  (let [three (sum-law 'three '[x y z])]
    (testing "a false lemma is refused by the kernel, and the law is not checked"
      (let [r (kl/check-laws K [(in-range 6) three] {} opts)]
        (is (= :not-checked (get (verdicts r) 'grade-in-range)))
        (is (= :budget (reason r 'three)))))
    (testing "a lemma writ refuted is not attempted, true or not"
      (let [r (kl/check-laws K [(assoc (in-range 7) :status :failed) three] {} opts)]
        (is (= :not-attempted (reason r 'grade-in-range)))
        (is (= :budget (reason r 'three)))))
    (testing "a lemma writ only tested is not attempted under :attempt :proved"
      (let [r (kl/check-laws K [(assoc (in-range 7) :status :tested) three] {} (assoc opts :attempt :proved))]
        (is (= :not-proved (reason r 'grade-in-range)))
        (is (= :budget (reason r 'three)))))))

(deftest lemmas-cite-each-other-in-any-order
  ;; three-sum needs grade-in-range within the budget; four cites grade-in-range
  (let [three (sum-law 'three-sum '[x y z] true)
        four (sum-law 'four '[x y z w])
        want {'grade-in-range :kernel-checked 'three-sum :kernel-checked 'four :kernel-checked}]
    (is (= want (verdicts (kl/check-laws K [(in-range 7) three four] {} opts))))
    (testing "a lemma stated before the one it needs is tried again once that one is admitted"
      (is (= want (verdicts (kl/check-laws K [three (in-range 7) four] {} opts)))))
    (testing "a lemma is never cited by itself"
      (is (= :budget (reason (kl/check-laws K [three four] {} opts) 'three-sum))))))

(deftest a-specs-lemma-is-cited-by-its-laws
  ;; the signatures come from the spec's anns, the lemma from its proof namespace
  (let [r (spec/check 'writ.spec-demo.kernel-lemmas-spec
                      {:seed 42 :adequacy false :cache false :kernel {:max-heartbeats 200000}})
        law (first (filter #(= 'three-grades (:law %)) (:laws r)))]
    (is (= :kernel-checked (get-in law [:kernel :status])) (pr-str (:kernel law)))
    (is (= :kernel-checked (get-in (first (:lemmas r)) [:kernel :status])))
    (is (= 1 (get-in r [:kernel :laws])) "the lemma counts toward no law")))
