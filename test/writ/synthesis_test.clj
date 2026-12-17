(ns writ.synthesis-test
  "Synthesis (writ.spec.synthesis): a strengthening for an invariant that is not inductive,
  searched for as Veil's #updr does (writ.spec.updr), and a rank for a temporal property
  that has none (writ.spec.rank-search), each then proved by the check's own laws.  Quint's
  semaphore_updr.out and token_updr.out come back with Veil's outcomes."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour-induction :as ind]
            [writ.spec.updr :as updr]
            [writ.spec-demo.semaphore-mutex-inv-spec]
            [writ.spec-demo.semaphore-inv-spec]
            [writ.spec-demo.semaphore-updr-inv-spec]
            [writ.spec-demo.quint-token-env-spec]
            [writ.spec-demo.quint-lock-env-mutex-spec]))

(defn- check [s & [opts]] (spec/check s (merge {:seed 42 :adequacy false} opts)))

(defn- summary [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(defn- strengthen [s nm]
  (let [e (get @spec/registry s)]
    (updr/strengthen s e (first (filter #(= nm (:name %)) (ind/invariants e))))))

(deftest semaphore-updr
  ;; semaphore_updr.out: Inductive invariant found ... ∀ (x0 : str), ¬ critical x0 ∨ ¬ free
  (testing "the search finds one clause: no process in while the lock is free"
    (let [r (strengthen 'writ.spec-demo.semaphore-mutex-inv-spec 'mutex)]
      (is (= '[{:at system :clause (every? (fn [x0] (not (:free s))) (:critical s))}] (:found r)))
      (is (= '{system (fn [s] (every? (fn [x0] (not (:free s))) (:critical s)))} (:by r)))))
  (testing "the check proves mutex with it, the kernel checking each obligation and holds%"
    (let [r (check 'writ.spec-demo.semaphore-mutex-inv-spec {:synthesize true :kernel true})
          s (summary r 'mutex)]
      (is (:ok r) (:message r))
      (is (= :proved (:verdict s)))
      (is (= :kernel-checked (get-in s [:kernel :status])))
      (is (every? #(= :kernel-checked (:kernel %)) (:obligations s)))
      (is (:by (:synthesized s)))
      (is (re-find #"paste it as :by" (:text s)))))
  (testing "pasted as :by, it proves mutex without the search"
    (let [r (check 'writ.spec-demo.semaphore-updr-inv-spec)]
      (is (:ok r) (:message r))
      (is (= :proved (:verdict (summary r 'mutex))))))
  (testing "without :synthesize, mutex alone is still not inductive"
    (is (= :not-inductive (:verdict (summary (check 'writ.spec-demo.semaphore-mutex-inv-spec) 'mutex))))))

(deftest token-updr
  ;; token_updr.out: No universal inductive invariant ... structure 1: str = Fin 2, holders (0) (1);
  ;; structure 2: str = Fin 1, holders ∅
  (let [r (strengthen 'writ.spec-demo.quint-token-env-spec 'never-stopped)
        [s0 s1 s2 s3] (:none r)]
    (testing "no universal strengthening: an abstract counterexample of four structures"
      (is (= 4 (count (:none r))))
      (is (= 'start (:at s0)) "the first in an initial state")
      (testing "Veil's two: two nodes holding the token, then one node not holding it"
        (is (= 'system (:at s1)))
        (is (= 2 (count (:elements s1))))
        (is (= #{'(contains? (:holders v) x0) '(contains? (:holders v) x1)}
               (set (filter #(= 'contains? (first %)) (:literals s1)))))
        (is (= 1 (count (:elements s2))))
        (is (some #{'(not (contains? (:holders v) x0))} (:literals s2))))
      (testing "the last breaks it"
        (is (some #{'(:stopped v)} (:literals s3))))))
  (testing "the check reports it, and the verdict stays not inductive"
    (let [s (summary (check 'writ.spec-demo.quint-token-env-spec {:synthesize true}) 'never-stopped)]
      (is (= :not-inductive (:verdict s)))
      (is (seq (:none (:synthesized s))))
      (is (re-find #"no universal strengthening" (:text s))))))

(deftest what-the-search-needs
  (testing "an invariant already inductive needs no clause"
    (let [r (strengthen 'writ.spec-demo.semaphore-inv-spec 'mutex)]
      (is (= [] (:found r)))))
  (testing "vars of no finite type: refused, with the reason"
    (let [r (strengthen 'writ.spec-demo.quint-lock-env-mutex-spec 'mutex)]
      (is (re-find #"finite" (:refused r))))))

(deftest by-maps
  (testing "a :by map names a step of the graph"
    (is (thrown? Exception
                 (binding [*ns* *ns*]
                   (eval '(do (ns writ.synthesis-test.bad-by-spec
                                (:require [writ.spec :refer [spec graph invariant ann]]))
                              (spec writ.spec-demo.semaphore {:in {} :out {}})
                              (graph init {:ready system} system {:enter system})
                              (invariant x (fn [s] true) :by [{}]))))))
    (let [e (assoc (get @spec/registry 'writ.spec-demo.semaphore-updr-inv-spec)
                   :behaviour-invariants [{:name 'x :preds {:all '(fn [s] true)} :by ['{nowhere (fn [s] true)}]}])]
      (is (some #(re-find #"nowhere" %) (ind/errors e))))))
