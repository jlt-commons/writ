(ns writ.behaviour-step-laws-test
  "A behaviour spec's step laws: `ensures`, a relation between a step's
  input and its result; `when`, a guard an edge may be taken only under;
  `changes`, the keys of its input a step may change; and `at`, what
  holds of every value that reaches a step.  Each is an ordinary law over
  the inputs that reach the step."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]))

(def ^:private n (atom 0))

(def ^:private signup-forms
  '[(spec writ.spec-demo.signup
      {:in  {:request {:user-id Int, :token String}}
       :out {:done Any, :error Any}})
    (graph
      parse-request    {:ok validate-session, :bad :error}
      validate-session {:authorized fetch-profile, :unauthorized :error}
      fetch-profile    {:found :done, :not-found :error})])

(defn- load-spec
  "A fresh spec namespace holding forms; its name."
  [& forms]
  (let [nm (symbol (str "writ.behaviour-step-laws-test.s" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'outcomes ~'ensures ~'when ~'changes ~'at]]))
                 ~@forms)))
    nm))

(defn- signup [& forms] (apply load-spec (concat signup-forms forms)))

(defn- load-error [& forms]
  (try (apply load-spec forms) nil (catch Throwable e (ex-message e))))

(defn- static-error [spec-ns]
  (let [r (spec/check spec-ns {:seed 42 :adequacy false :prove false :trials 5})]
    (when-not (:ok (:static r)) (:error (:static r)))))

(defn- law [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(defn- check [spec-ns] (spec/check spec-ns {:seed 42 :adequacy false}))

(defn- held? [r nm] (contains? #{:proved :tested :evaluated} (:status (law r nm))))

;; --- the forms ----------------------------------------------------------------------

(deftest the-forms-are-checked-as-they-load
  (is (re-find #"`ensures fetch-profile` takes a relation of the step's input and result, \(fn \[s s'\] test\)"
               (str (load-error '(ensures fetch-profile (fn [s] (map? s)))))))
  (is (re-find #"`ensures fetch-profile` takes a relation .* or a map of outcomes to them"
               (str (load-error '(ensures fetch-profile {:found 3})))))
  (is (re-find #"`when validate-session` takes a map of outcomes to guards"
               (str (apply load-error (conj signup-forms '(when validate-session (fn [s] true)))))))
  (is (re-find #"`changes fetch-profile` takes the keys the step may change"
               (str (load-error '(changes fetch-profile :profile)))))
  (is (re-find #"`at fetch-profile` takes a predicate of the value entering the step, \(fn \[s\] test\)"
               (str (apply load-error (conj signup-forms '(at fetch-profile (fn [s s' v] true)))))))
  ;; (fn [s v] ..) is of the input and the spec's vars, which a spec without `vars` has none of
  (is (re-find #"`at fetch-profile` takes \(fn \[s v\] ...\), the vars as well, but the spec declares no `vars`"
               (str (static-error (signup '(at fetch-profile (fn [s s'] true))))))))

(deftest when-is-still-clojure-when-elsewhere
  (let [s (load-spec '(def a (when true 1))
                     '(def b (let [x 1] (when x {:a (fn [r] r)})))
                     '(defn c [r] (when r {:found (fn [s] s)})))]
    (is (= 1 @(ns-resolve s 'a)))
    (is (map? @(ns-resolve s 'b)))
    (is (nil? (@(ns-resolve s 'c) nil)))
    (is (empty? (:behaviour-step-laws (get @spec/registry s))))))

(deftest an-invariant-of-the-first-step-is-said-in-in
  (is (re-find #"`at parse-request`: `parse-request` is the first step, and what reaches it is the spec's input"
               (str (static-error (signup '(at parse-request (fn [s] (map? s)))))))))

(deftest a-step-law-names-a-step-and-its-outcomes
  (is (re-find #"`ensures nope`: the graph has no step `nope`"
               (str (static-error (signup '(ensures nope (fn [s s'] true)))))))
  (is (re-find #"`when validate-session` gives :ok, which is not an outcome of the step in the graph"
               (str (static-error (signup '(when validate-session {:ok (fn [s] true)}))))))
  (is (re-find #"`changes fetch-profile` is given twice"
               (str (static-error (signup '(changes fetch-profile [:profile])
                                          '(changes fetch-profile {:found [:profile]}))))))
  (is (re-find #"`at nope`: the graph has no step `nope`"
               (str (static-error (signup '(at nope (fn [s] true))))))))

;; --- the laws -------------------------------------------------------------------------

(deftest the-signup-spec-holds
  (let [r (check 'writ.spec-demo.signup-spec)]
    (is (:ok r) (:message r))
    (doseq [nm '[signup:fetch-profile:found:ensures signup:validate-session:authorized:when
                 signup:fetch-profile:found:changes signup:fetch-profile:at]]
      (is (held? r nm) (str nm "\n" (:message r))))
    (testing "the laws are obligations"
      (is (every? (set (map :law (spec/obligations 'writ.spec-demo.signup-spec)))
                  '[signup:fetch-profile:found:ensures signup:validate-session:authorized:when
                    signup:fetch-profile:found:changes signup:fetch-profile:at])))
    (testing "they range over what reaches the step, composed from :in"
      (let [laws (bh/behaviour-laws 'writ.spec-demo.signup-spec (get @spec/registry 'writ.spec-demo.signup-spec))
            at (first (filter #(= 'signup:fetch-profile:at (:name %)) laws))]
        (is (= '[in {:request {:user-id Int, :token String}}] (second (:prop at))))
        (is (nil? (:walked at)))))))

(deftest a-step-law-may-hold-for-every-outcome
  (let [r (check 'writ.spec-demo.signup-every-spec)]
    (is (:ok r) (:message r))
    (doseq [nm '[signup:validate-session:ensures signup:validate-session:changes
                 signup:validate-session:at signup:fetch-profile:at]]
      (is (held? r nm) (str nm "\n" (:message r))))
    (testing "every step but the first, whose input is :in"
      (is (nil? (law r 'signup:parse-request:at))))))

(deftest each-law-catches-its-slip
  (testing "a step that breaks its ensures"
    (let [r (check 'writ.spec-demo.signup-slip-ensures-spec)
          l (law r 'signup-slip:fetch-profile:found:ensures)]
      (is (not (:ok r)))
      (is (= :failed (:status l)) (:message r))
      (is (str/includes? (:message r) "every input that reaches fetch-profile and gives :found must meet its ensures, (= (:user-id s) (-> s' :profile :id))")
          (:message r))))
  (testing "a route taken against its guard"
    (let [r (check 'writ.spec-demo.signup-slip-when-spec)]
      (is (= :failed (:status (law r 'signup-slip:validate-session:authorized:when))) (:message r))
      (is (str/includes? (:message r) "validate-session may give :authorized only when (seq (:token s)) holds") (:message r))))
  (testing "a step that changes a key outside its frame, which its code shows"
    (is (re-find #"`changes fetch-profile` lets it change only :profile when it gives :found, but its code changes :token"
                 (str (static-error 'writ.spec-demo.signup-slip-changes-spec)))))
  (testing "a step that changes a key outside its frame, which only the law sees"
    (let [r (check 'writ.spec-demo.signup-blend-spec)]
      (is (= :failed (:status (law r 'signup-blend:fetch-profile:found:changes))) (:message r))
      (is (str/includes? (:message r) "when it gives :found, fetch-profile may change only :profile of the map it is given, and must pass on everything else as it was")
          (:message r))))
  (testing "a broken invariant"
    (let [r (check 'writ.spec-demo.signup-slip-at-spec)]
      (is (= :failed (:status (law r 'signup-slip:fetch-profile:at))) (:message r))
      (is (str/includes? (:message r) "every value that reaches fetch-profile must meet (not (neg? (:user-id s)))")
          (:message r)))))

;; --- steps the composed inputs do not reach -------------------------------------------

(deftest nested-specs-and-the-steps-after-them
  (let [r (check 'writ.spec-demo.enrol-laws-spec)]
    (is (:ok r) (:message r))
    (testing "an ensures on a nested spec, which its interface promises"
      (is (held? r 'enrol:writ.spec-demo.onboarding:done:ensures) (:message r)))
    (testing "a step behind a nested spec ranges over its interface, refined by the ensures it promises"
      (let [l (first (filter #(= 'enrol:seat:seated:ensures (:name %))
                             (bh/behaviour-laws 'writ.spec-demo.enrol-laws-spec
                                                (get @spec/registry 'writ.spec-demo.enrol-laws-spec))))]
        (is (nil? (:walked l)))
        (is (= '#{writ.spec-demo.onboarding} (:relies l)))
        (is (= '[onboarding__done__in {:request {:user-id Int, :token String}}
                 onboarding__done {:profile {:email String, :name String}}]
               (second (:prop l))))
        (is (not (some #{'writ.spec-demo.onboarding/fetch-profile 'fetch-profile} (tree-seq coll? seq (:prop l))))
            "never the nested spec's code"))
      (is (held? r 'enrol:seat:at) (:message r))
      (is (held? r 'enrol:seat:seated:ensures) (:message r))))
  (let [r (check 'writ.spec-demo.enrol-slip-spec)]
    (testing "an ensures the nested spec's interface does not promise"
      (is (= :failed (:status (law r 'enrol:writ.spec-demo.onboarding:error:ensures))) (:message r))
      (is (str/includes? (:message r) "but its :out interface does not promise it") (:message r)))
    (testing "an invariant that does not hold of every value the interface allows"
      (is (= :failed (:status (law r 'enrol:seat:at))) (:message r))))
  (let [r (check 'writ.spec-demo.front-desk-spec)]
    (is (:ok r) (:message r))
    (testing "what enters a nested spec, over what reaches it"
      (is (held? r 'front-desk:writ.spec-demo.onboarding:at) (:message r)))
    (testing "an ensures of every outcome, one law per outcome of its interface"
      (is (held? r 'front-desk:writ.spec-demo.onboarding:done:ensures) (:message r))
      (is (held? r 'front-desk:writ.spec-demo.onboarding:error:ensures) (:message r))))
  (testing "a guard or a frame on a nested spec is refused: give it in its own spec"
    (is (re-find #"`when writ.spec-demo.onboarding`: `writ.spec-demo.onboarding` is a spec"
                 (str (static-error (load-spec '(spec writ.spec-demo.enrol
                                                  {:in {:request {:user-id Int, :token String}} :out {:enrolled Any :refused Any}})
                                               '(graph writ.spec-demo.onboarding {:done seat, :error :refused}
                                                       seat {:seated :enrolled, :full :refused})
                                               '(when writ.spec-demo.onboarding {:done (fn [s] true)}))))))))

(deftest steps-that-call-each-other-are-checked-by-their-code-paths
  (let [r (check 'writ.spec-demo.ticket-chain-laws-spec)]
    (is (:ok r) (:message r))
    (is (held? r 'ticket-chain:pay:paid:when) (:message r))
    (is (held? r 'ticket-chain:reserve:held:ensures) (:message r)))
  (let [r (check 'writ.spec-demo.ticket-chain-slip-spec)]
    (is (= :failed (:status (law r 'ticket-chain:pay:paid:when))) (:message r))))

(deftest a-driver-and-predicate-outcomes
  (let [r (check 'writ.spec-demo.ticket-desk-laws-spec)]
    (is (:ok r) (:message r))
    (is (held? r 'ticket-desk:pay:paid:ensures) (:message r))
    (is (held? r 'ticket-desk:pay:short:when) (:message r))))

(deftest each-clause-of-a-guard-rules-something-out
  (testing "a guard whose clauses each fail on their own, over what reaches the step"
    (let [r (check 'writ.spec-demo.signup-clauses-spec)]
      (is (:ok r) (:message r))
      (doseq [l '[signup:fetch-profile:found:when.1 signup:fetch-profile:found:when.2]]
        (is (= :witnessed (:status (law r l))) (str l (:message r))))
      (is (str/includes? (spec/plan 'writ.spec-demo.signup-clauses-spec)
                         "signup:fetch-profile:found:when.1  clause 1 of its guard for :found fails on its own for some input\n"))))
  (testing "a clause the others and the graph already give"
    (let [r (check 'writ.spec-demo.signup-clauses-redundant-spec)]
      (is (not (:ok r)))
      (is (= :failed (:status (law r 'signup:fetch-profile:found:when.1))) (:message r))
      (is (= :witnessed (:status (law r 'signup:fetch-profile:found:when.2))) (:message r))
      (is (str/includes? (:message r) "clause (seq (:token s)) of the guard of fetch-profile for :found never fails on its own")
          (:message r))))
  (testing "a guard of one clause has no clause laws"
    (is (not-any? #(str/includes? (str (:name %)) ":when.")
                  (bh/step-law-items (get @spec/registry (signup '(when fetch-profile {:found (fn [s] (pos? (:user-id s)))})))
                                     'signup 'fetch-profile)))))
