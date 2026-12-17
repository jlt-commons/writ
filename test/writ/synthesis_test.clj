(ns writ.synthesis-test
  "Synthesis (writ.spec.synthesis): a strengthening for an invariant that is not inductive,
  searched for as Veil's #updr does (writ.spec.updr), and a rank for a temporal property
  that has none (writ.spec.rank-search), each then proved by the check's own laws.  Quint's
  semaphore_updr.out and token_updr.out come back with Veil's outcomes."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour-induction :as ind]
            [writ.spec.liveness :as lv]
            [writ.spec.rank-search :as rs]
            [writ.spec.updr :as updr]
            [writ.spec-demo.semaphore-mutex-inv-spec]
            [writ.spec-demo.semaphore-inv-spec]
            [writ.spec-demo.semaphore-updr-inv-spec]
            [writ.spec-demo.quint-token-env-spec]
            [writ.spec-demo.quint-lock-env-mutex-spec]
            [writ.spec-demo.quint-counter-spec]
            [writ.spec-demo.quint-strong-fairness-spec]
            [writ.spec-demo.quint-counter-found-spec]
            [writ.spec-demo.event-counter-found-spec]
            [writ.spec-demo.event-tally-found-spec]
            [writ.spec-demo.quint-leads-found-spec]))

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

;; --- ranks ---------------------------------------------------------------------------------------

(defn- temporal [r nm] (first (filter #(= nm (:property %)) (:temporals r))))

(defn- find-rank [s nm]
  (let [e (get @spec/registry s)] (rs/find-rank s e (lv/property e nm))))

(deftest found-ranks
  (testing "counter.qnt: quint's own rank, 6 at init then 5 - n, fitted to the distance to five"
    (is (= '{init (fn [_] 6) step (fn [s] (- 5 (:n s)))}
           (:rank (find-rank 'writ.spec-demo.quint-counter-found-spec 'reaches-five)))))
  (testing "a value that is the number itself, and a var"
    (is (= '{start (fn [_] 4) system (fn [s] (- 3 s))}
           (:rank (find-rank 'writ.spec-demo.event-counter-found-spec 'reaches-three))))
    (is (= '{start (fn [_] 4) system (fn [_ v] (- 3 (:tally v)))}
           (:rank (find-rank 'writ.spec-demo.event-tally-found-spec 'reaches-three)))))
  (testing "leads-to within a region"
    (is (= '{init (fn [_] 3) tick (fn [s] (- 2 (:n s)))}
           (:rank (find-rank 'writ.spec-demo.quint-leads-found-spec 'zero-leads-to-two)))))
  (testing "several fairness and no :via: each tried, the one that lowers it named"
    (let [s 'writ.spec-demo.quint-counter-found-spec
          e (get @spec/registry s)
          r (rs/find-rank s e (dissoc (lv/property e 'reaches-five) :via))]
      (is (= '(or init step) (:via r)))
      (is (= '{init (fn [_] 6) step (fn [s] (- 5 (:n s)))} (:rank r)))))
  (testing "step's fairness, not enabled at init: the rank runs past init, which init's fairness leaves"
    (is (= '{:rank {init (fn [_] 0) step (fn [s] (- 5 (:n s)))} :via step}
           (select-keys (find-rank 'writ.spec-demo.quint-counter-spec 'reaches-five-unranked) [:rank :via]))))
  (testing "strongFairness.qnt: the sensor's strong fairness, rank 0, and a lead rank by step's weak fairness (SF1)"
    (is (= '{:rank {init (fn [_] 0) kettle (fn [_] 0)} :via :sensor
             :enable-rank {init (fn [_] 0) kettle (fn [s] (get (quote {:cooling 2, :heating 0, :room-temperature 1}) (:kettle s) 0))}
             :enable-via (or :turn-on :turn-off :sensor :stabilize)}
           (dissoc (find-rank 'writ.spec-demo.quint-strong-fairness-spec 'eventually-hundred-degrees) :states))))
  (testing "weak fairness alone, turn-off may win every time: no rank, with the reason"
    (is (re-find #"no fair step moves" (:none (find-rank 'writ.spec-demo.quint-strong-fairness-spec 'eventually-hundred-degrees-weak-only))))))

(deftest found-ranks-proved
  (doseq [[s nm] '[[writ.spec-demo.quint-counter-found-spec reaches-five]
                   [writ.spec-demo.quint-strong-fairness-spec eventually-hundred-degrees]
                   [writ.spec-demo.event-counter-found-spec reaches-three]
                   [writ.spec-demo.event-tally-found-spec reaches-three]
                   [writ.spec-demo.quint-leads-found-spec zero-leads-to-two]]]
    (testing (str s ": unranked, only tested")
      (is (= :tested (:verdict (temporal (check s) nm)))))
    (testing (str s ": the rank found, proved and the composition kernel-checked")
      (let [t (temporal (check s {:synthesize true :kernel true}) nm)]
        (is (= :proved (:verdict t)) (:text t))
        (is (= :kernel-checked (get-in t [:kernel :status])))
        (is (:rank (:synthesized t)))
        (is (re-find #"paste it as :rank" (:text t)))))))
