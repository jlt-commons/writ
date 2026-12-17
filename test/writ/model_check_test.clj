(ns writ.model-check-test
  "`model-check`: a behaviour spec's invariants checked in every state its runs reach, a
  violation as a replayed trace, a full search certified by the reachable set."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.model-check :as mc]
            [writ.spec.model-search :as ms]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-induction :as ind]
            [writ.spec-demo.two-phase-bug-mc-spec]
            [writ.spec-demo.counter-mc-spec]
            [writ.spec-demo.counter-mc-bounded-spec]
            [writ.spec-demo.quint-lock-mc-spec]))

(defn- check [spec-ns & [opts]] (spec/check spec-ns (merge {:seed 1 :adequacy false} opts)))

(defn- inv [r] (first (:invariants r)))

(deftest a-reachable-violation-is-a-replayed-trace
  (let [r (check 'writ.spec-demo.two-phase-bug-mc-spec)
        {:keys [verdict trace]} (inv r)]
    (is (= :violated verdict))
    (is (not (:ok r)))
    (testing "a shortest run: a commit and an abort, as Veil's two_phase_commit_bug.out"
      ;; which of the two comes first is the search's order of moves (the `on` declares
      ;; :abort before :commit); it was the hash order of the states' keys, which put the
      ;; commit first as Veil's run has it
      (let [[ready & moves] (keep :outcome (:states trace))]
        (is (= :ready ready))
        (is (= #{:commit :abort} (set moves)))
        (is (= 2 (count moves))))
      (is (true? (get-in trace [:meta :replayed]))))
    (is (= :found (get-in r [:model-check :termination :kind])))))

(deftest a-state-constraint-leaves-it-inconclusive
  (let [r (check 'writ.spec-demo.counter-mc-spec)]
    (is (= :inconclusive (:verdict (inv r))))
    (is (= :state-constraint (:bound (inv r))))
    (is (= 6 (get-in r [:model-check :states])))
    (is (:ok r))))

(deftest the-reachable-set-is-a-certificate-the-kernel-checks
  (let [r (check 'writ.spec-demo.counter-mc-bounded-spec {:kernel {:budget-ms 120000}})
        s (inv r)]
    (is (:ok r))
    (testing "every law of the certificate decided by evaluation, and checked by the kernel"
      (is (every? #(contains? #{:proved :evaluated} (:status %)) (:laws s)))
      (is (every? #(= :kernel-checked (:kernel %)) (:laws s))))
    (testing "the events drive it and its init step's law is kernel-checked: proved, of its model
              (writ-c7d.27)"
      (is (= :proved (:verdict s)))
      (is (re-find #"environment-driven system" (:text s))))
    (is (= :kernel-checked (get-in s [:kernel :status])))
    (testing "a law decided on particular values is not called tested"
      (is (not (re-find #"only tested them \([^)]*\): [^\n]*#model" (:message r)))))))

(deftest a-constant-init-step-is-proved-without-the-kernel
  ;; init returns [:ready 0]: the prover reads the literal as a vector (writ-c7d.40)
  (let [r (check 'writ.spec-demo.counter-mc-bounded-spec {:cache false})
        s (inv r)]
    (is (= :proved (:status (first (filter #(= 'counter-mc:init (:law %)) (:laws r))))))
    (is (= :proved (:verdict s)) (:text s))
    (is (empty? (:capped s)))))

;; the certificate of the bounded counter with R in blocks of `chunk` states
(defn- counter-certificate [chunk]
  (let [sn 'writ.spec-demo.counter-mc-bounded-spec
        e (:e (ms/machine sn))
        e (update e :behaviour-model-checks (fn [cs] (conj (vec (butlast cs)) (assoc (last cs) :chunk chunk))))
        g (mc/search sn e)]
    (mc/certificate (assoc (bh/law-ctx e) :spec-ns sn) (first (ind/invariants e)) g)))

(deftest every-law-reads-one-shared-r-and-covers-its-block
  (let [c (counter-certificate 2)
        {:keys [nb laws]} (first (filter :nb (:transitions c)))
        refs (fn [law] (set (re-seq #"writ\.spec\.model-states\.r/r\d+" (pr-str (:prop law)))))]
    (testing "R in blocks: a law per block, each stating R's count of blocks"
      (is (< 1 nb))
      (is (= (range nb) (map :block laws)))
      (is (every? #(re-find (re-pattern (str "\\(clojure.core/= " nb " \\(clojure.core/count ")) (pr-str (:prop %))) laws)))
    (testing "the laws name one var for R"
      (is (= 1 (count (into #{} (mapcat refs) laws)))))
    (is (empty? (mc/coverage-problems c)))
    (testing "a block left without its law, or with two, is a coverage problem"
      (let [drop1 (update-in c [:transitions] (fn [ts] (mapv #(if (:nb %) (update % :laws (comp vec rest)) %) ts)))
            twice (update-in c [:transitions] (fn [ts] (mapv #(if (:nb %) (update % :laws (fn [ls] (conj ls (first ls)))) %) ts)))]
        (is (seq (mc/coverage-problems drop1)))
        (is (seq (mc/coverage-problems twice)))))))

(deftest a-certificate-that-is-not-closed-fails
  (let [g (mc/search 'writ.spec-demo.counter-mc-bounded-spec
                     (:e (ms/machine 'writ.spec-demo.counter-mc-bounded-spec)))
        ;; R without the state 2: the step from 1 leaves it
        cut (update g :states (fn [ss] (vec (remove #(and (= 'system (:step %)) (= 2 (:value %))) ss))))]
    (with-redefs [mc/search (fn [_ _] cut)]
      (let [r (check 'writ.spec-demo.counter-mc-bounded-spec)]
        (is (= :unproved (:verdict (inv r))))
        (is (re-find #"not closed" (:why (inv r))))
        (is (not (:ok r)))))))

(deftest a-certificate-law-that-throws-is-undecided-not-open
  (let [g (mc/search 'writ.spec-demo.counter-mc-bounded-spec
                     (:e (ms/machine 'writ.spec-demo.counter-mc-bounded-spec)))
        ;; a state the guards cannot compare: the law throws on it
        odd (update g :states conj {:id (count (:states g)) :step 'system :value "a" :vars nil :depth 1})]
    (with-redefs [mc/search (fn [_ _] odd)]
      (let [{:keys [verdict why]} (inv (check 'writ.spec-demo.counter-mc-bounded-spec))]
        (is (= :unproved verdict))
        (is (re-find #"is not decided: it throws" why))
        (is (not (re-find #"not closed" why)))))))

(deftest the-form-checks-its-options
  (is (thrown-with-msg? Exception #"unknown options"
                        (eval '(writ.spec/model-check {:depth 3}))))
  (is (thrown-with-msg? Exception #":max-steps as a positive integer"
                        (eval '(writ.spec/model-check {:max-steps 0}))))
  (is (thrown-with-msg? Exception #":constraint"
                        (eval '(writ.spec/model-check {:constraint 3})))))

(deftest an-invariant-that-is-not-inductive-holds-of-the-reachable-set
  (let [r (check 'writ.spec-demo.quint-lock-mc-spec)
        s (inv r)]
    (is (:ok r))
    (is (= 28 (get-in r [:model-check :states])))
    (testing "R is closed, but only the runs from :inputs were searched"
      (is (= :tested (:verdict s)))
      (is (some #(re-find #"started from the :inputs given" %) (:capped s))))
    (testing "the first state's membership is one-sided by design, and not reported"
      (is (not (re-find #"model:mutex:init`: " (:message r)))))))

(deftest a-check-keeps-no-search-once-it-returns
  ;; a bench checks hundreds of specs in one process: a graph kept per spec adds up
  (let [held #(count @@#'mc/searched)
        before (held)]
    (check 'writ.spec-demo.counter-mc-spec)
    (is (= before (held)))))
