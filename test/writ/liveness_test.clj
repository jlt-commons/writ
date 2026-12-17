(ns writ.liveness-test
  "A behaviour spec's temporal properties under its fairness: the search's fair lassos and
  the ranking proofs, ported from quint's fixtures (Apache-2.0, Copyright 2022 Informal
  Systems) with quint's verdicts: testFixture/veil/kettle.qnt and kettle_lasso.out,
  fairness.qnt and fairness_proofs.lean, apalache/tlcLeadsTo.qnt, veil/counter.qnt, and
  examples/language-features/strongFairness.qnt."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec.liveness :as lv]
            [writ.spec.liveness-forms :as forms]
            [writ.spec.liveness-rank :as rank]
            [writ.trace :as trace]
            writ.spec-demo.quint-counter-spec
            writ.spec-demo.quint-fairness-proofs-spec
            writ.spec-demo.quint-fairness-spec
            writ.spec-demo.quint-kettle-spec
            writ.spec-demo.quint-leads-rank-spec
            writ.spec-demo.quint-leads-spec
            writ.spec-demo.quint-strong-fairness-spec
            writ.spec-demo.quint-weak-fairness-spec
            writ.spec-demo.rank-carrier-spec
            writ.spec-demo.rank-region-spec
            writ.spec-demo.split-tally-live-spec
            writ.spec-demo.split-tally-rank-spec
            writ.spec-demo.crossing-live-spec
            writ.spec-demo.crossing-rank-spec
            writ.spec-demo.pair-bump-rank-spec
            writ.spec-demo.crossing-tally-rank-spec
            writ.spec-demo.pair-ack-mc-spec))

(use-fixtures :once core-support/isolated-session)

(defn- check [s & [opts]] (spec/check s (merge {:seed 42 :adequacy false :cache false} opts)))

(defn- verdict [s nm] (:verdict (lv/search (str s) (str nm) {} 20 {})))

(defn- temporal [r nm] (first (filter #(= nm (:property %)) (:temporals r))))

(deftest kettle's-lasso
  ;; kettle_lasso.out: [0] room, [1] heating, [2] cooling, loop at 2 (cooling stutters);
  ;; writ's states are the steps and the outcomes between them, init among them
  (let [t (lv/lasso-trace "writ.spec-demo.quint-kettle-spec" "hot" {} 20)
        ks (map #(get-in % [:value :kettle]) (:states t))]
    (is (= [nil :room-temperature :room-temperature :heating :heating :cooling :cooling] ks))
    (is (= 6 (:loop t)))
    (is (= :cooling (get-in (:states t) [(:loop t) :value :kettle])))
    (is (= {:source :search :kind :lasso :reachable true :property 'hot :fair [[:weak 'init]]}
           (select-keys (:meta t) [:source :kind :reachable :property :fair])))
    (is (= [] (trace/problems t))))
  (testing "a check fails with the lasso as the law's run"
    (let [r (check 'writ.spec-demo.quint-kettle-spec)
          l (first (filter #(= 'quint-kettle#temporal:hot (:law %)) (:laws r)))]
      (is (false? (:ok r)))
      (is (= :failed (:status l)))
      (is (= 6 (:loop (:run l))))
      (is (= :violated (:verdict (temporal r 'hot)))))))

(deftest tlc-leads-to
  ;; tlcLeadsTo.qnt and its lasso, [0, 1] looping at 1 with no fairness
  (is (= :holds (verdict 'writ.spec-demo.quint-leads-spec 'zero-leads-to-two)))
  (is (= :holds (verdict 'writ.spec-demo.quint-leads-spec 'always-eventually-zero)))
  (is (= :violated (verdict 'writ.spec-demo.quint-leads-spec 'zero-leads-to-five)))
  (let [r (lv/search "writ.spec-demo.quint-leads-spec" "zero-leads-to-two-no-fairness" {} 20 {})]
    (is (= :violated (:verdict r)))
    (is (= [{:n 0} {:n 1}] (keep #(when (= :step (:kind %)) (when (= 'tick (:step %)) (:v %))) (:positions r))))
    (is (= {:n 1} (:v (nth (:positions r) (:loop r)))))))

(deftest fairness-qnt
  (is (= :holds (verdict 'writ.spec-demo.quint-fairness-spec 'step-fair-done)))
  (testing "a noop changes nothing, so its fairness forces nothing"
    (is (= :violated (verdict 'writ.spec-demo.quint-fairness-spec 'noop-fair-done))))
  (is (= :holds (verdict 'writ.spec-demo.quint-fairness-spec 'enabled-until-done))))

(deftest strong-fairness
  (is (= :holds (verdict 'writ.spec-demo.quint-strong-fairness-spec 'eventually-hundred-degrees)))
  (testing "the sensor is enabled infinitely often, never continuously: weak fairness misses it"
    (is (= :violated (verdict 'writ.spec-demo.quint-strong-fairness-spec 'eventually-hundred-degrees-weak-only)))
    (is (= :violated (verdict 'writ.spec-demo.quint-strong-fairness-spec 'eventually-hundred-degrees-weak-sensor)))))

(deftest strong-fairness-proved-by-sf1
  ;; strongFairness.qnt's eventuallyHundredDegrees, which quint's tools only search: SF1
  ;; (Lentil's sf1), the sensor's strong fairness and a second rank by step's weak fairness
  ;; that brings the kettle back to heating, past init by its own fairness
  (let [r (check 'writ.spec-demo.quint-strong-fairness-spec)
        t (temporal r 'eventually-hundred-degrees-ranked)
        laws (set (map #(last (str/split (str (:law %)) #":" 3)) (:obligations t)))]
    (is (= :proved (:verdict t)) (:text t))
    (is (= :kernel-checked (get-in t [:kernel :status])))
    (is (= ["Classical.choice" "Quot.sound" "propext"] (get-in t [:kernel :axioms])))
    (is (every? #(= :proved (:status %)) (:obligations t)))
    (testing "the lead rank's obligations, and init's left by the entry fairness"
      (is (every? #(some (fn [l] (str/starts-with? l %)) laws)
                  ["lead-step:" "lead-fair:" "lead-enabled:kettle" "entry-enabled:init" "fair:kettle:sensor"]))
      (is (not-any? #(re-find #"^(rank|fair|enabled):init" %) laws)))
    (testing "with the sensor only weakly fair SF1 does not apply, and the lasso breaks it"
      (let [w (temporal r 'eventually-hundred-degrees-weak-sensor-ranked)]
        (is (= :violated (:verdict w)))
        (is (some #(re-find #"SF1's, for a strongly fair :via" %) (:reasons w)))))))

(deftest a-weak-fairness-rank-goes-by-wf1
  ;; no :enable-rank, no entry step left unenabled: rank_wf_inv as before, no SF1 or entry
  (let [s 'writ.spec-demo.quint-fairness-proofs-spec
        e (get @spec/registry s)
        ctx (assoc ((requiring-resolve 'writ.spec.behaviour/law-ctx) e) :spec-ns s)
        pl (rank/plan ctx (lv/property e "step-fair-done"))]
    (is (= {} (:opts pl)))
    (is (not-any? #(re-find #"lead-|entry" (str (:name %))) (:laws pl)))))

(deftest fairness-proofs
  ;; fairness_proofs.lean proves stepFairDone; quint refuses a proof of noopFairDone
  (let [r (check 'writ.spec-demo.quint-fairness-proofs-spec)
        done (temporal r 'step-fair-done)
        noop (temporal r 'noop-fair-done)]
    (is (= :proved (:verdict done)))
    (is (= :kernel-checked (get-in done [:kernel :status])))
    (is (= ["Classical.choice" "Quot.sound" "propext"] (get-in done [:kernel :axioms])))
    (is (every? #(= :proved (:status %)) (:obligations done)))
    (is (= :violated (:verdict noop)))
    (is (= :failed (:status (first (filter #(str/ends-with? (str (:law %)) "enabled:sys") (:obligations noop))))))))

(deftest an-event's-fairness
  ;; weakFairness.qnt, finish's weak fairness on its event
  (let [r (check 'writ.spec-demo.quint-weak-fairness-spec)]
    (is (= [[:weak '[sys :finish]]] (:fairness (temporal r 'eventually-done))))
    (is (= :proved (:verdict (temporal r 'eventually-done))))
    (is (= :tested (:verdict (temporal r 'not-done-leads-to-done))))))

(deftest a-ranking-proves-leads-to
  (let [s 'writ.spec-demo.quint-leads-rank-spec
        r (check s)
        p (temporal r 'zero-leads-to-two)
        e (get @spec/registry s)]
    (is (= :proved (:verdict p)))
    (is (re-find #"kernel-checked" (:text p)))
    (testing "an obligation only tested: tested, not proved"
      (let [rs (mapv #(cond-> % (str/ends-with? (str (:law %)) "fair:tick:next") (assoc :status :tested)) (:laws r))
            p (temporal {:temporals (rank/results-with s e rs)} 'zero-leads-to-two)]
        (is (= :tested (:verdict p)))
        (is (re-find #"tested, not proved" (str/join (:reasons p))))))
    (testing "an obligation failed: not proved"
      (let [rs (mapv #(cond-> % (str/ends-with? (str (:law %)) "enabled:tick") (assoc :status :failed)) (:laws r))]
        (is (not= :proved (:verdict (temporal {:temporals (rank/results-with s e rs)} 'zero-leads-to-two))))))
    (testing "an obligation missing: not proved"
      (let [rs (remove #(str/ends-with? (str (:law %)) "rank:init:ready") (:laws r))]
        (is (not= :proved (:verdict (temporal {:temporals (rank/results-with s e rs)} 'zero-leads-to-two))))))))

(deftest an-unbounded-counter
  ;; counter.qnt grows without bound: the search stops at max-states and finds no lasso
  ;; there (tested within the bound); a ranking proves it
  (let [r (spec/check 'writ.spec-demo.quint-counter-spec {:seed 42 :adequacy false :cache false :more-trials false})]
    (is (:ok r))
    (is (= :bounded (verdict 'writ.spec-demo.quint-counter-spec 'reaches-five-unranked)))
    (is (= :tested (:verdict (temporal r 'reaches-five-unranked))))
    (is (= :proved (:verdict (temporal r 'reaches-five))))))

(deftest what-a-ranking-cannot-state
  (let [e (dissoc (get @spec/registry 'writ.spec-demo.quint-leads-spec) :behaviour-fair)
        ctx (assoc ((requiring-resolve 'writ.spec.behaviour/law-ctx) e) :spec-ns 'writ.spec-demo.quint-leads-spec)
        p (assoc (lv/property e "zero-leads-to-two-no-fairness") :rank '(fn [s] 0))]
    (testing "no fairness: no rank proves it"
      (is (re-find #"assumes no fairness" (str/join (:unstated (rank/plan ctx p))))))
    (testing "several fairness and no :via"
      (is (re-find #"name the one" (str/join (:unstated (rank/plan ctx (assoc p :fair [{:kind :weak :action {:step 'tick} :form 'tick} {:kind :weak :action {:step 'init} :form 'init}])))))))))

(deftest the-forms
  (is (= :leads-to (get-in (forms/parse-temporal 'p '(leads-to (fn [s] true) (fn [s] false)) []) [:formula :kind])))
  (is (= :infinitely-often (get-in (forms/parse-temporal 'p '(always (eventually (fn [s] true))) []) [:formula :kind])))
  (doseq [[why f opts] [["a rank on always" '(always (fn [s] true)) {:rank '(fn [s] 0)}]
                        ["an unknown option" '(eventually (fn [s] true)) {:ranking 1}]
                        ["an unknown fairness" '(eventually (fn [s] true)) {:fair [[:fair 'a]]}]
                        ["a step's outcome as a formula" '(eventually :tick/next) {}]
                        [":enable-via with no :enable-rank" '(eventually (fn [s] true)) {:enable-via :tick}]
                        [":enable-rank on a property about steps" '(infinitely-often (must-change ok?)) {:enable-rank '(fn [s] 0)}]]]
    (testing why
      (is (thrown? Exception (forms/parse-temporal 'p f (into [] cat opts))))))
  (testing "SF1's second rank and its action"
    (is (= {:enable-rank '(fn [s] 1) :enable-via {:event :tick}}
           (select-keys (forms/parse-temporal 'p '(eventually (fn [s] true)) [:rank '(fn [s] 0) :enable-rank '(fn [s] 1) :enable-via :tick])
                        [:enable-rank :enable-via]))))
  (testing "within with no rank: the region of a rank a check with :synthesize finds"
    (is (:within (forms/parse-temporal 'p '(eventually (fn [s] true)) [:within '(fn [s] true)]))))
  (testing "a property naming what the spec lacks"
    (let [e (get @spec/registry 'writ.spec-demo.quint-leads-spec)
          bad (update e :behaviour-temporals conj (forms/parse-temporal 'q '(eventually (fn [s] true)) [:fair [[:weak 'nope]]]))]
      (is (some #(re-find #"nope" %) (lv/errors bad))))))

(deftest the-state-graph-past-its-bound
  ;; the graph is writ.spec.state-search's: past max-states it is :open, the states it
  ;; reached and did not explore with no :succ and out of :order
  (let [g (lv/state-graph 'writ.spec-demo.quint-counter-spec {:n 0} 20 {})
        explored (set (:order g))]
    (is (re-find #"more than 1000 states" (:open g)))
    (is (= explored (set (keys (:succ g)))))
    (is (= (count explored) (count (:order g))))
    (is (some #(not (explored (:to %))) (mapcat val (:succ g))))
    (is (= (:init g) (first (:order g))))))

(deftest a-rank-asks-that-each-step-keeps-the-type
  ;; regression: the obligations range over a position's type, so a step that leaves it
  ;; reached values no obligation spoke of, and a false property was proved
  (let [r (check 'writ.spec-demo.rank-carrier-spec)
        p (temporal r 'eventually-done)]
    (is (not= :proved (:verdict p)))
    (is (= :failed (:status (first (filter #(str/ends-with? (str (:law %)) "keep:sys:finish") (:obligations p))))))
    (is (some #(re-find #"keep:sys:finish fails" %) (:reasons p)))))

(deftest an-invariant-as-the-rank's-region
  ;; writ-c7d.23: 5 - n is a natural number only where the invariant bounded holds
  (let [s 'writ.spec-demo.rank-region-spec
        r (spec/check s {:seed 42 :adequacy false :cache false :more-trials false})
        p (temporal r 'reaches-five)]
    (is (= :proved (:verdict (first (:invariants r)))))
    (is (= :proved (:verdict p)))
    (is (= :kernel-checked (get-in p [:kernel :status])))
    (testing "the same rank with no region fails past 5"
      (is (not= :proved (:verdict (temporal r 'reaches-five-unbounded)))))
    (testing "a region whose invariant is only tested proves nothing"
      (let [e (get @spec/registry s)
            ps (rank/results-with s e (:laws r) [{:invariant 'bounded :verdict :tested}])
            p (temporal {:temporals ps} 'reaches-five)]
        (is (= :tested (:verdict p)))
        (is (some #(re-find #"region's invariant `bounded` is tested" %) (:reasons p)))))
    (testing "an :invariant that names no invariant is an error"
      (let [e (get @spec/registry s)
            bad (update e :behaviour-temporals conj (forms/parse-temporal 'q '(eventually (fn [s] true)) [:rank '(fn [s] 0) :invariant 'nope]))]
        (is (some #(re-find #"names `nope`" %) (lv/errors bad)))))))

;; --- forks, joins and nested specs (writ-c7d.24) ---------------------------------------------

(deftest a-fork's-behaviours-interleave-its-branches
  (let [search #(lv/search "writ.spec-demo.split-tally-live-spec" %1 %2 20 {})]
    (testing "with every step fair each interleaving reaches :done"
      (doseq [n [0 1 2 3]] (is (= :holds (:verdict (search "finishes" {:n n}))))))
    (testing "a branch's step left unfair: a behaviour stops inside the fork"
      (let [r (search "stalls" {:n 1})]
        (is (= :violated (:verdict r)))
        (is (= 'less (:step (peek (filterv #(= :step (:kind %)) (:positions r))))))))
    (testing "a move inside a fork is the branch's that moved: count-up's fairness is its own"
      (let [g (lv/state-graph "writ.spec-demo.split-tally-live-spec" {:n 1} 20 {})
            labels (set (for [[_ ms] (:succ g), m ms] (:label m)))]
        (is (contains? labels [:step 'count-up]))
        (is (not (contains? labels [:step 'less&count-up])))))))

(deftest a-nested-spec-moves-as-its-interface-allows
  (is (= :holds (verdict 'writ.spec-demo.crossing-live-spec 'settles)))
  (let [g (lv/state-graph "writ.spec-demo.crossing-live-spec" {:n 2} 20 {})]
    (testing "both lanes green allows are states at go, whatever the light's code gives"
      (is (= #{{:lane 1} {:lane 2}} (set (for [[s v] (:order g) :when (= 'go s)] v)))))))

(deftest a-rank-over-a-fork's-interleavings
  (let [r (check 'writ.spec-demo.split-tally-rank-spec)
        t (temporal r 'finishes)]
    (is (= :proved (:verdict t)) (:text t))
    (testing "a law per branch move from each position where both branches are"
      (is (some #(re-find #"fair:prep:ok_even-down\+count-up_0\.count-up:ok" (str (:law %))) (:obligations t))))))

(deftest a-rank-with-a-nested-spec-as-a-transition
  (let [r (check 'writ.spec-demo.crossing-rank-spec)]
    (is (= :proved (:verdict (temporal r 'goes-across))) (:text (temporal r 'goes-across)))
    (testing "the light cannot be the fair action: its runs are not said to end"
      (let [t (temporal r 'through-the-light)]
        (is (not= :proved (:verdict t)))
        (is (re-find #"whose runs its interface does not say end" (:text t)))))))

(deftest a-rank-over-a-fork-whose-branches-share-a-var
  ;; writ-c7d.83: the branches' steps set and read the vars as they run, each order a path
  (let [r (check 'writ.spec-demo.pair-bump-rank-spec {:kernel {}})
        t (temporal r 'finishes)]
    (is (= :proved (:verdict t)) (:text t))
    (is (= :kernel-checked (get-in t [:kernel :status])) (:text t))
    (testing "its region's invariant is the model checker's, over the same interleavings"
      (is (= :proved (:verdict (first (:invariants r))))))))

(deftest a-rank-through-a-nested-spec-in-a-spec-with-vars
  ;; writ-c7d.12: the light's code touches none of the crossing's vars, so its transition
  ;; keeps them
  (let [t (temporal (check 'writ.spec-demo.crossing-tally-rank-spec {:kernel {}}) 'goes-across)]
    (is (= :proved (:verdict t)) (:text t))))

(deftest a-rank-over-an-event-at-a-branch's-step
  ;; writ-c7d.83: the event is a transition of its branch from each position of the fork;
  ;; the steps after it are sampled, so the rank is tested only
  (let [t (temporal (check 'writ.spec-demo.pair-ack-mc-spec) 'finishes)]
    (is (= :tested (:verdict t)) (:text t))
    (is (some #(re-find #"waiting\+compute_\d\.waiting:ack" (str (:law %))) (:obligations t)))
    (is (some #(re-find #"routing law pair-ack:acked is tested" %) (:reasons t)) (:text t))))
