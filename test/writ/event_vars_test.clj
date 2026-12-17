(ns writ.event-vars-test
  "Events over a behaviour spec's vars (writ-c7d.16): an `on`'s guard reads the vars, its
  effect updates them, and the state search, the induction and the kernel certificate keep
  them.  Quint's lock (quint/testFixture/veil/lock.qnt) driven by its environment comes
  back with Quint's verdicts: `safe` inductive, `mutex` alone not, at enter; its semaphore
  (semaphore.qnt) is model checked.  Liveness over the vars (writ-c7d.24): the search's
  fair lassos carry them, and a rank over them is kernel-checked."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec.liveness :as lv]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.env-run :as env-run]
            [writ.spec.vars :as vars]
            [writ.spec-demo.quint-lock-env :as l]
            [writ.spec-demo.quint-lock-env-spec]
            [writ.spec-demo.quint-lock-env-mutex-spec]
            [writ.spec.model-search :as ms]
            [writ.spec-demo.quint-semaphore-env :as s]
            [writ.spec-demo.quint-semaphore-env-mc-spec]
            [writ.spec-demo.quint-semaphore-env-live-spec]
            [writ.spec-demo.quint-semaphore-env-action-spec]
            [writ.spec-demo.event-tally :as t]
            [writ.spec-demo.event-tally-rank-spec]))

(use-fixtures :once core-support/isolated-session)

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

(deftest sampled-runs-start-from-the-same-vars
  ;; each run sampled from one input starts with the vars as the walk found them, not as
  ;; the run before it left them (a runs law over an invariant at the first step failed so)
  (vars/with-vars* [[#'t/tally 0]]
    (fn []
      (let [m (brun/machine-of 'writ.spec-demo.event-tally-rank-spec
                               (get @spec/registry 'writ.spec-demo.event-tally-rank-spec) #{})
            ws (brun/walks m {} 6)]
        (is (< 1 (count ws)))
        (is (every? #(= {:kind :outcome :step 'start :outcome :ready :v :on} (second (:trace %))) ws))
        (is (every? #(= ['system :step] [(:step (nth (:trace %) 2)) (:outcome (nth (:trace %) 3))]) ws))))))

(deftest liveness-over-the-vars
  (testing "a property of the vars, (fn [s v] ..): no fair lasso under weak leave"
    (is (= :holds (:verdict (lv/search "writ.spec-demo.quint-semaphore-env-live-spec" "released" {} 20 {})))))
  (testing "with no fairness, the lasso stutters with a process in, the vars on its states"
    (let [tr (lv/lasso-trace "writ.spec-demo.quint-semaphore-env-live-spec" "released-unfair" {} 20)
          st (nth (:states tr) (:loop tr))]
      (is (= '[critical free] (:vars tr)))
      (is (= 1 (count (get st 'critical))))
      (is (false? (get st 'free)))))
  (testing "a predicate of the vars in a spec without them is refused"
    (is (some #(re-find #"reads the vars" %)
              (lv/errors {:behaviour-graph '[[s {:a s}]]
                          :behaviour-temporals [{:name 'p :form '(eventually (fn [_ v] (:x v)))
                                                 :formula {:kind :eventually :q {:pred '(fn [_ v] (:x v))}}}]})))))

(deftest a-rank-over-the-vars-is-kernel-checked
  ;; the event counter's rank with the count in a var: each obligation sets the vars, runs
  ;; the event and reads them after; the composition, its state the position, the value
  ;; and the vars, kernel-checked
  (let [r (check 'writ.spec-demo.event-tally-rank-spec {:kernel {:budget-ms 120000}})
        p (first (filter #(= 'reaches-three (:property %)) (:temporals r)))]
    (is (:ok r) (:message r))
    (is (= :proved (:verdict (summary r 'bounded))))
    (is (every? #(= :kernel-checked (:kernel %)) (:obligations p)) (pr-str (:obligations p)))
    (is (= :proved (:verdict p)) (pr-str (:reasons p)))
    (is (= :kernel-checked (get-in p [:kernel :status])))))

(deftest an-action-property-over-event-vars
  ;; [][#critical' <= #critical + 1]_critical: proved by induction, each value of the
  ;; event's parameter run from the law's vars (set inside the per-value body)
  (let [r (check 'writ.spec-demo.quint-semaphore-env-action-spec {:kernel {:budget-ms 120000}})
        t (fn [nm] (first (filter #(= nm (:property %)) (:temporals r))))
        law (fn [nm] (first (filter #(= nm (:law %)) (:laws r))))
        enter (law 'quint-semaphore-env#temporal:one-at-a-time:act:system:enter)]
    (is (= :proved (:verdict (t 'one-at-a-time))))
    (is (= :kernel-checked (get-in (t 'one-at-a-time) [:kernel :status])))
    (is (= :kernel-checked (get-in enter [:kernel :status])))
    (is (= :violated (:verdict (t 'never-leaves-violated))))
    (is (some #(re-find #"act:system:leave" %) (:reasons (t 'never-leaves-violated))))))
