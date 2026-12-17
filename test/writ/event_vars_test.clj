(ns writ.event-vars-test
  "Events over a behaviour spec's vars (writ-c7d.16): an `on`'s guard reads the vars, its
  effect updates them, and the state search, the induction and the kernel certificate keep
  them.  Quint's lock (quint/testFixture/veil/lock.qnt) driven by its environment comes
  back with Quint's verdicts: `safe` inductive, `mutex` alone not, at enter."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.env-run :as env-run]
            [writ.spec.vars :as vars]
            [writ.spec-demo.quint-lock-env :as l]
            [writ.spec-demo.quint-lock-env-spec]
            [writ.spec-demo.quint-lock-env-mutex-spec]
            [writ.spec.model-search :as ms]
            [writ.spec-demo.quint-semaphore-env :as s]
            [writ.spec-demo.quint-semaphore-env-mc-spec]))

(defn- check [s & [opts]] (spec/check s (merge {:seed 1 :adequacy false} opts)))

(defn- by-law [r] (into {} (map (juxt :law identity) (:laws r))))

(defn- summary [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(def ^:private idle {:a {:at :idle :visits 0} :b {:at :idle :visits 0} :c {:at :idle :visits 0}})

(deftest an-event-reads-and-updates-the-vars
  (let [e (get @spec/registry 'writ.spec-demo.quint-lock-env-spec)
        gs (env-run/groups 'writ.spec-demo.quint-lock-env-spec e 'system)
        refs (vars/refs-of e)
        vs {:stage (assoc-in idle [:a :at] :waiting) :lock :free :entries 0}
        evs (env-run/enabled gs nil refs vs)]
    (testing "each guard reads the vars it is given: a may enter, b and c only request"
      (is (= #{[:request :b] [:request :c] [:enter :a]}
             (set (map (juxt :event (comp :p :with)) evs)))))
    (testing "each effect starts from them, and comes with the vars it leaves"
      (let [enter (first (filter #(= :enter (:event %)) evs))]
        (is (= [:held :a] (get-in enter [:vars :lock])))
        (is (= 1 (get-in enter [:vars :entries])))
        (is (every? #(= 0 (get-in % [:vars :entries])) (remove #(= :enter (:event %)) evs)))))
    (testing "the program's vars are as they were"
      (is (= idle @l/stage))
      (is (= :free @l/lock)))))

(deftest the-search-keeps-the-vars
  ;; before, a spec with vars and events searched no states and fell back to sampled runs
  (testing "the deadlock search: the vars as the source gives them, each event's effect kept"
    (let [r (vars/with-vars* [[#'s/critical #{}] [#'s/free true]]
              #(brun/env-search 'writ.spec-demo.quint-semaphore-env-mc-spec nil 20 nil {}))]
      (is (= :holds (:verdict r)))
      (is (= 5 (:states r)))))
  (testing "a wait step none of whose guards holds, in the vars, is a deadlock"
    (let [r (vars/with-vars* [[#'s/critical #{}] [#'s/free false]]
              #(brun/env-search 'writ.spec-demo.quint-semaphore-env-mc-spec nil 20 nil {}))]
      (is (= :violated (:verdict r)))
      (is (= 'system (:deadlock r)))
      (is (= false (get (peek (:positions r)) 'free)))))
  (testing "the model checker's graph: semaphore.qnt's five states, the vars in each"
    (let [g (ms/explore 'writ.spec-demo.quint-semaphore-env-mc-spec {})]
      (is (= {:kind :explored-all-reachable-states} (:termination g)))
      (is (= #{{:critical #{} :free true} {:critical #{:a} :free false}
               {:critical #{:b} :free false} {:critical #{:c} :free false}}
             (set (map :vars (:states g)))))
      (testing "a run's positions carry the vars, past the first one too"
        (let [i (first (keep #(when (= #{:b} (get-in % [:vars :critical])) (:id %)) (:states g)))
              ps ((:path g) i)]
          (is (= #{:b} (get (peek ps) 'critical)))
          (is (false? (get (peek ps) 'free))))))))

(deftest quint-lock-safe-is-inductive
  (let [r (check 'writ.spec-demo.quint-lock-env-spec)
        s (summary r 'safe)]
    (is (:ok r) (:message r))
    (is (= :tested (:verdict s)))
    (is (empty? (:unstated s)))
    (is (= :tested (:status (get (by-law r) 'quint-lock-env#invariant:safe:system:enter))))))

(deftest quint-lock-safe-is-kernel-checked
  ;; the events' obligations over the vars, each parameter value tried from the state the
  ;; transition starts in, kernel-checked (about 90 s)
  (let [r (check 'writ.spec-demo.quint-lock-env-spec {:kernel {:budget-ms 120000}})
        s (summary r 'safe)
        laws (by-law r)]
    (doseq [ev ["request" "enter" "leave"]]
      (is (= :kernel-checked (get-in laws [(symbol (str "quint-lock-env#invariant:safe:system:" ev)) :kernel :status])) ev))
    (is (= :proved (:verdict s)) (pr-str (:kernel s)))))

(deftest quint-lock-mutex-is-not-inductive
  (let [r (check 'writ.spec-demo.quint-lock-env-mutex-spec)
        failing (set (for [x (:laws r) :when (= :failed (:status x))] (str (:law x))))
        cti (:cti (get (by-law r) 'quint-lock-env#invariant:mutex:system:enter))
        [pre ev post] (:states cti)]
    (is (= :not-inductive (:verdict (summary r 'mutex))))
    (is (= #{"quint-lock-env#invariant:mutex:system:enter"} failing))
    (testing "the CTI: one process critical, another waiting, the lock free; it enters"
      (is (= :free (get pre 'lock)))
      (is (some #(= :critical (:at %)) (vals (get pre 'stage))))
      (is (= :enter (:outcome ev)))
      (is (= 2 (count (filter #(= :critical (:at %)) (vals (get post 'stage)))))))))

(deftest quint-semaphore-mutex-is-model-checked
  ;; semaphore.qnt's mutex is not inductive; the five reachable states are a certificate
  (let [r (check 'writ.spec-demo.quint-semaphore-env-mc-spec {:kernel {:budget-ms 120000}})
        mc (summary r 'mutex)]
    (is (:ok r) (:message r))
    (is (= 5 (:states mc)))
    (is (= :proved (:verdict mc)))
    (is (= :kernel-checked (get-in mc [:kernel :status])))))
