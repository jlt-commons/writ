(ns writ.action-props-test
  "Action properties, [][A]_v (writ.spec.action): the form, what a step meets, the
  search's counterexample (the run to the step that breaks it), the premise ◇□[A]_v of a
  liveness property, the proof by induction over the transitions and by the model
  check's certificate, each :proved only when every law, the routing and the kernel's
  check of the composition are."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.walk :as walk]
            [writ.lean.clj-model.laws :as laws]
            [writ.lean.core-support :as core-support]
            [writ.lean.state :as state]
            [writ.spec :as spec]
            [writ.spec.action :as action]
            [writ.spec.action-model :as am]
            [writ.spec.action-proof :as ap]
            [writ.spec.lasso :as ls]
            [writ.spec.liveness :as lv]
            [writ.spec.liveness-forms :as forms]
            [writ.spec.liveness-rank :as rank]
            [writ.trace :as trace]
            writ.spec-demo.action-conditional-transitions-spec
            writ.spec-demo.action-intro-spec
            writ.spec-demo.action-notes-spec
            writ.spec-demo.bin-search-spec
            writ.spec-demo.crossing-tally-action-spec
            writ.spec-demo.pair-bump-action-spec
            writ.spec-demo.pair-bump-action-mc-spec
            writ.spec-demo.quint-kettle-spec))

(use-fixtures :once core-support/isolated-session)

(defn- check
  ([s] (check s {}))
  ([s opts] (spec/check s (merge {:seed 42 :adequacy false :cache false} opts))))

(defn- temporal [r nm] (first (filter #(= nm (:property %)) (:temporals r))))

(def ^:private intro "writ.spec-demo.action-intro-spec")

(deftest the-forms
  (is (= {:kind :always-action :act '(fn [s t] true) :keep [:x]}
         (:formula (forms/parse-temporal 'p '(always-action (fn [s t] true) :keep [:x]) []))))
  (is (= {:kind :always-action :act 'ok?} (:formula (forms/parse-temporal 'p '(always-action ok?) []))))
  (is (= '(fn [s] (:x s)) (get-in (forms/parse-temporal 'p '(always-action ok? :keep (fn [s] (:x s))) []) [:formula :keep])))
  (is (= :action-eventually
         (get-in (forms/parse-temporal 'p '(=> (eventually (always-action ok?)) (eventually (fn [s] true))) []) [:formula :kind])))
  (doseq [c '[(infinitely-often (fn [s] true)) (always (eventually (fn [s] true)))]]
    (is (= :action-infinitely-often
           (get-in (forms/parse-temporal 'p (list '=> '(eventually (always-action ok?)) c) []) [:formula :kind]))))
  (testing "an :invariant region, as a ranking's, is taken"
    (is (= '[i] (:invariants (forms/parse-temporal 'p '(always-action ok?) [:invariant 'i])))))
  (doseq [[why f opts] [["an action of one state" '(always-action (fn [s] true)) []]
                        ["an action of three" '(always-action (fn [s t u] true)) []]
                        ["a view of no keys" '(always-action ok? :keep []) []]
                        ["a view of three" '(always-action ok? :keep (fn [s t u] s)) []]
                        ["an unknown option" '(always-action ok? :view [:x]) []]
                        ["nested where writ reads none" '(always (always-action ok?)) []]
                        ["a premise with no conclusion it reads" '(=> (eventually (always-action ok?)) (always (fn [s] true))) []]
                        ["a rank" '(always-action ok?) [:rank '(fn [s] 0)]]]]
    (testing why
      (is (thrown? Exception (forms/parse-temporal 'p f opts))))))

(deftest what-a-step-meets
  (let [ok (fn [f] (action/step-ok-fn f #(eval %)))
        gt (ok {:act '(fn [s t] (> (:x t) (:x s))) :keep [:x]})]
    (is (gt '[a {:x 1}] '[a {:x 2}]))
    (is (not (gt '[a {:x 2}] '[a {:x 1}])))
    (testing "a step that keeps the view is a stutter, whatever A says"
      (is (gt '[a {:x 1 :y 1}] '[b {:x 1 :y 2}])))
    (testing "A throwing is a step that breaks it, but for a stutter"
      (let [boom (ok {:act '(fn [s t] (throw (ex-info "no" {}))) :keep [:x]})]
        (is (not (boom '[a {:x 1}] '[a {:x 2}])))
        (is (boom '[a {:x 1}] '[a {:x 1 :y 3}]))))
    (testing "a view as a fn of the value"
      (let [f (ok {:act '(fn [s t] false) :keep '(fn [s] (mod (:x s) 2))})]
        (is (f '[a {:x 1}] '[a {:x 3}]))
        (is (not (f '[a {:x 1}] '[a {:x 2}])))))
    (testing "with no view, a stutter leaves the position and the value as they were"
      (let [f (ok {:act '(fn [s t] false)})]
        (is (f '[a {:x 1}] '[a {:x 1}]))
        (is (not (f '[a {:x 1}] '[b {:x 1}])))))
    (testing "an outcome in :out is read by the value it ended with"
      (is (gt '[a {:x 1}] [::lv/end :done {:x 2}])))
    (testing "a view that holds a NaN as it was is a stutter: the view is the same (writ-c7d.120)"
      (let [never (ok {:act '(fn [s t] false) :keep [:x]})
            whole (ok {:act '(fn [s t] false)})]
        (is (never ['a {:x ##NaN}] ['a {:x ##NaN :y 1}]))
        (is (whole ['a {:x 1 :z ##NaN}] ['a {:x 1 :z ##NaN}]))
        (is (not (whole ['a {:x 1 :z ##NaN}] ['a {:x 1 :z 1.0}])))))))

(deftest a-stutter-is-stated-with-same
  ;; writ-c7d.120: the view kept is compared with writ.spec/same, a NaN the same as itself
  (is (= '(writ.spec/same in x) (ap/same-form nil 'a 'a 'x)))
  (is (= '(writ.spec/same (get in :x) (get x :x)) (ap/same-form [:x] 'a 'b 'x))))

(deftest the-search-finds-the-step
  (is (= :holds (:verdict (lv/search intro "increasing" {:x 1} 20 {}))))
  (let [r (lv/search intro "jumps-violated" {:x 1} 20 {})
        t (lv/lasso-trace intro "jumps-violated" {:x 1} 20)]
    (is (= :violated (:verdict r)))
    (is (= '[[system {:x 1}] [system {:x 2}]] (:step r)))
    (testing "the trace: the run to the step, its two states at the end"
      (is (= [] (trace/problems t)))
      (is (= {:source :search :kind :run :property 'jumps-violated :breaks {:before {:x 1} :after {:x 2}}}
             (select-keys (:meta t) [:source :kind :property :breaks])))
      (is (nil? (:loop t)))
      (is (= [{:x 1} {:x 1} {:x 2}] (map :value (filter #(= :step (:kind %)) (:states t)))))))
  (testing "a view of the whole state: :begin moves to another position, no stutter"
    (let [e (get @spec/registry 'writ.spec-demo.action-intro-spec)
          g (lv/state-graph intro {:x 1} 20 {})
          p (forms/parse-temporal 'q '(always-action (fn [s t] (not= s t))) [])
          r (lv/violation intro g p [])]
      (is (= :violated (:verdict r)))
      (is (= '[[init {:x 1}] [system {:x 1}]] (:step r)))
      (is (= :holds (:verdict (lv/violation intro g (forms/parse-temporal 'q '(always-action (fn [s t] (not= s t)) :keep [:x]) []) (lv/fairness e p))))))))

(deftest a-premise-of-every-step-from-some-point
  (let [s "writ.spec-demo.action-notes-spec"]
    (testing "under Machine's fairness the behaviour leaves the unsafe stutter"
      (is (= :holds (:verdict (lv/search s "rare-world-resilient" {:x 0 :safe true} 20 {})))))
    (testing "without it, World once and then a stutter, unsafe"
      (let [t (lv/lasso-trace s "rare-world-resilient-violated" {:x 0 :safe true} 20)]
        (is (= [] (trace/problems t)))
        (is (= :lasso (get-in t [:meta :kind])))
        (is (every? #(false? (get-in % [:value :safe])) (drop (:loop t) (:states t)))))))
  (testing "fairness is enabled by any step, taken only by one the loop may take"
    (let [g {:init :a :order [:a :b] :start-ps []
             :succ {:a [{:to :b :label [:step 'go] :ps []}] :b []}}
          g' (action/restrict g (fn [_ _] false))]
      (is (= [] (get-in g' [:succ :a])))
      (is (ls/enabled? g' {:step 'go} :a))
      (is (nil? (ls/fair-part g' [{:kind :weak :action {:step 'go}}] [:a]))))))

(deftest the-composition's-check-has-the-kernel-budget
  ;; writ-c7d.70: the system's build and check run under the :kernel options' budget, and one
  ;; past it is not checked, its reason :budget as a law's
  (let [s 'writ.spec-demo.action-intro-spec
        r (check s)
        e (get @spec/registry s)
        ;; the check built the system, and building it again is no work: start past and
        ;; stopped from the session's base, without it
        _ (reset! state/lean-env @@#'laws/base-env)
        past (temporal {:temporals (rank/results-with s e (:laws r) nil {:kernel {:max-heartbeats 0}})} 'increasing)
        _ (reset! state/lean-env @@#'laws/base-env)
        stopped (temporal {:temporals (rank/results-with s e (:laws r) nil {:kernel {:timeout-ms 0}})} 'increasing)
        within (temporal {:temporals (rank/results-with s e (:laws r) nil {:kernel {}})} 'increasing)]
    (is (= :kernel-checked (get-in within [:kernel :status])) (pr-str (:kernel within)))
    (is (<= (get-in within [:kernel :charged-ms]) (get-in within [:kernel :ms])))
    (is (= [:not-checked :budget] [(get-in past [:kernel :status]) (get-in past [:kernel :reason])]))
    (is (not= :proved (:verdict past)))
    (is (re-find #"out of heartbeats" (:text past)) (:text past))
    (testing "the wall-clock safety stop is told apart from the budget"
      (is (= [:not-checked :timeout] [(get-in stopped [:kernel :status]) (get-in stopped [:kernel :reason])]))
      (is (re-find #"time limit" (:text stopped)) (:text stopped)))))

(deftest proved-by-induction
  (let [r (check 'writ.spec-demo.action-intro-spec)
        p (temporal r 'increasing)
        e (get @spec/registry 'writ.spec-demo.action-intro-spec)]
    (is (= :proved (:verdict p)) (str (:reasons p)))
    (is (= :induction (:route p)))
    (is (= 6 (count (:obligations p))))
    (is (= :kernel-checked (get-in p [:kernel :status])))
    (is (re-find #"composition kernel-checked" (:text p)))
    (is (= :violated (:verdict (temporal r 'jumps-violated))))
    (testing "an obligation only tested: tested, not proved"
      (let [rs (mapv #(cond-> % (str/ends-with? (str (:law %)) "increasing:act:system:step") (assoc :status :tested)) (:laws r))
            p (temporal {:temporals (rank/results-with 'writ.spec-demo.action-intro-spec e rs)} 'increasing)]
        (is (= :tested (:verdict p)))
        (is (some #(re-find #"tested, not proved" %) (:reasons p)))))
    (testing "an obligation failed: not proved"
      (let [rs (mapv #(cond-> % (str/ends-with? (str (:law %)) "increasing:keep:system:step") (assoc :status :failed :counterexample '{in {:x 1}})) (:laws r))]
        (is (= :tested (:verdict (temporal {:temporals (rank/results-with 'writ.spec-demo.action-intro-spec e rs)} 'increasing))))))
    (testing "an obligation missing: not proved"
      (let [rs (remove #(str/ends-with? (str (:law %)) "increasing:act:init:begin") (:laws r))
            p (temporal {:temporals (rank/results-with 'writ.spec-demo.action-intro-spec e rs)} 'increasing)]
        (is (not= :proved (:verdict p)))
        (is (some #(re-find #"did not run" %) (:reasons p)))))))

(deftest a-search-law-that-threw-is-no-violation
  ;; regression: a temporal property whose search law failed by throwing (a type writ
  ;; cannot generate values of) was reported broken by a fair lasso it never found
  (let [r (check 'writ.spec-demo.quint-kettle-spec)
        e (get @spec/registry 'writ.spec-demo.quint-kettle-spec)
        threw (mapv #(cond-> % (= 'quint-kettle#temporal:hot (:law %))
                       (assoc :status :failed :counterexample {} :error "Writ: cannot generate values of type `#{}`"))
                    (:laws r))]
    (is (= :violated (:verdict (temporal r 'hot))))
    (is (not= :violated (:verdict (temporal {:temporals (rank/results-with 'writ.spec-demo.quint-kettle-spec e threw)} 'hot)))))
  (let [r (check 'writ.spec-demo.action-intro-spec)
        e (get @spec/registry 'writ.spec-demo.action-intro-spec)
        threw (mapv #(cond-> % (= 'action-props#temporal:jumps-violated (:law %))
                       (assoc :status :failed :counterexample {} :error "boom"))
                    (:laws r))]
    (is (not= :violated (:verdict (temporal {:temporals (rank/results-with 'writ.spec-demo.action-intro-spec e threw)} 'jumps-violated))))))

(deftest an-invariant-as-the-region
  (let [s 'writ.spec-demo.action-conditional-transitions-spec
        r (check s)
        p (temporal r 'ab-increments)
        e (get @spec/registry s)]
    (testing "regression: an invariant over an event with no code is proved, its law a fact of the spec"
      (is (= :proved (:verdict (first (:invariants r)))) (:text (first (:invariants r)))))
    (is (= :proved (:verdict p)) (str (:reasons p)))
    (testing "a region whose invariant is only tested proves nothing"
      (let [p (temporal {:temporals (rank/results-with s e (:laws r) [{:invariant 'not-positive-at-a-or-c :verdict :tested}])} 'ab-increments)]
        (is (= :tested (:verdict p)))
        (is (some #(re-find #"region's invariant `not-positive-at-a-or-c` is tested" %) (:reasons p)))))
    (testing "without the region a state no run reaches breaks the induction"
      (let [e' (update e :behaviour-temporals (fn [ps] (mapv #(cond-> % (= 'ab-increments (:name %)) (dissoc :invariants)) ps)))
            ctx (assoc ((requiring-resolve 'writ.spec.behaviour/law-ctx) e') :spec-ns s)
            pl ((requiring-resolve 'writ.spec.action-proof/plan) ctx (lv/property e' "ab-increments"))
            act (first (filter #(str/ends-with? (str (:name %)) "act:system:step") (:laws pl)))
            clj-of (fn [body] (walk/postwalk #(if (and (seq? %) (= '=> (first %))) (list 'or (list 'not (second %)) (nth % 2)) %) body))
            f (binding [*ns* (the-ns s)] (eval (list 'fn ['in] (clj-of (nth (:prop act) 2)))))]
        (is (not (f {:state :a :x 3})))))))

(deftest proved-by-the-model-check's-certificate
  (let [s 'writ.spec-demo.bin-search-spec
        r (check s {:kernel true})
        p (temporal r 'progress)
        bad (temporal r 'low-rises-violated)]
    (is (= :proved (:verdict p)) (str (:reasons p)))
    (is (= :model-check (:route p)))
    (is (every? #(str/includes? (str (:law %)) "#model:temporal:progress:") (:obligations p)))
    (is (= :kernel-checked (get-in p [:kernel :status])))
    (testing "the certificate is the kernel's, not the composition alone (writ-c7d.158: quot is modelled)"
      (is (some? (get-in p [:kernel :certificate])))
      (is (nil? (get-in p [:kernel :certificate-not-checked]))))
    (testing "a step of the reachable set that breaks it, as a run replayed"
      (is (= :violated (:verdict bad)))
      (is (= [] (trace/problems (:trace bad))))
      (let [{:keys [before after]} (get-in bad [:trace :meta :breaks])]
        (is (not (:terminated after)))
        (is (<= (:low after) (:low before)))))
    ;; the prover reads a record type as open: an input with a key it does not name,
    ;; {:low 0 ... :x 1}, is one the search never drew, so that law is not its to prove
    (testing "without the kernel the first step's law is tested: tested, not proved"
      (is (= :tested (:verdict (temporal (check s) 'progress)))))
    (testing "a search a bound cut proves nothing"
      (let [e (update (get @spec/registry s) :behaviour-model-checks (fn [ms] [(assoc (last ms) :max-states 3)]))
            ctx (assoc ((requiring-resolve 'writ.spec.behaviour/law-ctx) e) :spec-ns s)]
        (is (= [] (am/spec-laws ctx e)))))))

;; --- steps at once and nested specs (writ-c7d.83) ------------------------------------------

(deftest proved-over-a-fork's-interleavings
  ;; each branch's step from each position of the fork, the branch that moved last read
  (let [r (check 'writ.spec-demo.pair-bump-action-spec {:kernel {}})]
    (testing "[][total' >= total]_total: every interleaving of the branches' bumps"
      (let [t (temporal r 'total-rises)]
        (is (= :proved (:verdict t)) (:text t))
        (is (= :kernel-checked (get-in t [:kernel :status])) (:text t))
        (is (some #(re-find #"bump\+twice" (str (:law %))) (:obligations t)))))
    (testing "[][total' = total]_total: a branch's bump breaks it"
      (is (= :violated (:verdict (temporal r 'total-frozen-violated)))))))

(deftest proved-through-a-nested-spec
  ;; the light's code touches none of the crossing's vars: its transition goes to every
  ;; value its interface gives, the vars kept
  (let [t (temporal (check 'writ.spec-demo.crossing-tally-action-spec {:kernel {}}) 'tally-rises)]
    (is (= :proved (:verdict t)) (:text t))
    (is (= :kernel-checked (get-in t [:kernel :status])) (:text t))))

(deftest proved-by-the-certificate-over-a-fork's-interleavings
  ;; R at each position where both branches are, each branch's step from it meeting [A]_v
  (let [r (check 'writ.spec-demo.pair-bump-action-mc-spec {:kernel {}})]
    (doseq [nm '[total-rises one-or-double]
            :let [t (temporal r nm)]]
      (testing (str nm)
        (is (= :proved (:verdict t)) (:text t))
        (is (= :model-check (:route t)))
        (is (= :kernel-checked (get-in t [:kernel :status])) (:text t))
        (is (some #(re-find #"bump\+twice" (str (:law %))) (:obligations t)))))
    (testing "the double from 2 adds two"
      (is (= :violated (:verdict (temporal r 'one-at-a-time-violated)))))
    (is (= :violated (:verdict (temporal r 'total-frozen-violated))))))
