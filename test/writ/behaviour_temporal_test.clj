(ns writ.behaviour-temporal-test
  "Temporal patterns over the runs of a behaviour graph: the monitor
  (writ.spec.temporal), what the graph alone decides, and the laws made
  for what the values decide."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.temporal :as t]
            [writ.trace :as trace]))

;; --- the monitor -------------------------------------------------------------------

(def ^:private onboarding
  '{parse-request    {:ok validate-session, :bad :error}
    validate-session {:authorized fetch-profile, :unauthorized :error}
    fetch-profile    {:found :done, :not-found :error}})

(defn- run
  "The positions of a run: [step outcome ...] then the end."
  [& xs]
  (let [[hops end] [(partition 2 (butlast xs)) (last xs)]]
    (concat (mapcat (fn [[s o]] [{:kind :step :step s :v nil} {:kind :outcome :step s :outcome o :v nil}]) hops)
            [{:kind :end :out end :v nil}])))

(defn- verdict [form & xs]
  (t/run-verdict (t/parse form) (apply run xs) (fn [_ _] true) true))

(deftest patterns-on-finished-runs
  (let [ok ['parse-request :ok 'validate-session :authorized 'fetch-profile :found :done]
        unauth ['parse-request :ok 'validate-session :unauthorized :error]]
    (is (= :holds (apply verdict '(never :error) ok)))
    (is (= :violated (apply verdict '(never :error) unauth)))
    (is (= :holds (apply verdict '(once fetch-profile) ok)))
    (is (= :violated (apply verdict '(once fetch-profile) unauth)))
    (is (= :holds (apply verdict '(before validate-session fetch-profile) ok)))
    (is (= :holds (apply verdict '(after :validate-session/authorized :done) ok)))
    (is (= :violated (apply verdict '(after validate-session :done) unauth)))
    (is (= :holds (apply verdict '(always (or parse-request validate-session fetch-profile)) ok)))
    (is (= :violated (apply verdict '(always (or parse-request validate-session)) ok)))
    (testing "scopes"
      (is (= :holds (apply verdict '(never :error (after :fetch-profile/found)) ok)))
      (is (= :holds (apply verdict '(never fetch-profile (before validate-session)) ok)))
      (is (= :violated (apply verdict '(never validate-session (before fetch-profile)) ok)))
      (is (= :holds (apply verdict '(never validate-session (before fetch-profile)) unauth)))
      (is (= :violated (apply verdict '(once fetch-profile (between parse-request validate-session)) ['parse-request :ok 'fetch-profile :x 'validate-session :done 'parse-request :ok 'validate-session :done :done])))
      (is (= :holds (apply verdict '(once fetch-profile (between parse-request :done)) ['parse-request :ok :error])))
      (is (= :violated (apply verdict '(once fetch-profile (after parse-request :until :done)) ['parse-request :ok :error]))))
    (testing "(never a b) is b never after a"
      (is (= :violated (verdict '(never validate-session :error) 'parse-request :ok 'validate-session :unauthorized :error)))
      (is (= :holds (verdict '(never validate-session :error) 'parse-request :bad :error))))))

(deftest a-cut-off-run-is-decided-only-when-every-continuation-agrees
  (let [p (t/parse '(never :error))
        cut (butlast (run 'parse-request :ok 'validate-session :authorized :done))]
    (is (= :inconclusive (t/run-verdict p cut (fn [_ _] true) false))))
  (let [p (t/parse '(once validate-session))
        cut (butlast (run 'parse-request :ok 'validate-session :authorized :done))]
    (is (= :holds (t/run-verdict p cut (fn [_ _] true) false))))
  (let [p (t/parse '(before validate-session fetch-profile))
        cut (butlast (run 'parse-request :ok 'fetch-profile :found :done))]
    (is (= :violated (t/run-verdict p cut (fn [_ _] true) false)))))

(deftest predicates-on-the-values-flowing
  (let [p (t/parse '(never (fetch-profile (fn [s] (neg? (:user-id s))))))
        ps [{:kind :step :step 'fetch-profile :v {:user-id -1}}]]
    (is (= :violated (t/run-verdict p ps (fn [f v] ((eval f) v)) true)))
    (is (= :holds (t/run-verdict p (assoc-in ps [0 :v :user-id] 3) (fn [f v] ((eval f) v)) true)))))

(deftest the-forms-are-checked
  (is (thrown-with-msg? Exception #"takes a and b, events"
                        (t/parse '(before a))))
  (is (thrown-with-msg? Exception #"is not a scope"
                        (t/parse '(never a (between b)))))
  (is (thrown-with-msg? Exception #"is not an event"
                        (t/parse '(never 3))))
  (is (= ["pattern `g#never`, (never nope): the graph has no step `nope`"]
         (t/errors (t/parse '(never nope)) "g#never" onboarding #{:done :error})))
  (is (= ["pattern `g#once`, (once :fetch-profile/lost): `fetch-profile` has no outcome :lost in the graph"]
         (t/errors (t/parse '(once :fetch-profile/lost)) "g#once" onboarding #{:done :error}))))

;; --- over the graph -------------------------------------------------------------------

(defn- analyze [form] (t/analyze (t/parse form) onboarding 'parse-request (constantly true)))

(deftest the-graph-decides-what-it-can
  (is (= {:verdict :holds} (analyze '(before validate-session fetch-profile))))
  (is (= {:verdict :holds} (analyze '(never :error (after :fetch-profile/found)))))
  (is (= {:verdict :holds} (analyze '(leads-to parse-request (or :done :error)))))
  (is (= {:verdict :holds} (analyze '(never :error :done))))
  (testing "broken whatever the values: every way to the edge breaks it"
    (let [a (analyze '(never :error (after :validate-session/authorized)))]
      (is (= {:verdict :broken :run "parse-request :ok -> validate-session :authorized -> fetch-profile :not-found -> :error"}
             (dissoc a :trace)))
      (testing "the run is a trace too, with no values"
        (is (= [] (trace/problems (:trace a))))
        (is (= :path (get-in a [:trace :meta :kind])))
        (is (= (:run a) (trace/show (:trace a))))))
    (is (= {:verdict :broken :run "parse-request :bad -> :error"}
           (dissoc (analyze '(once fetch-profile)) :trace))))
  (testing "left to the values: a law"
    (is (= {:verdict :law :steps '#{validate-session} :start false}
           (analyze '(never (fetch-profile (fn [s] (neg? (:user-id s))))))))))

(deftest leads-to-waits-on-loops
  (let [g '{a {:again a, :on b} b {:ok :done}}]
    (is (= {:verdict :holds} (t/analyze (t/parse '(after a :done)) g 'a (constantly true))))
    (is (= :law (:verdict (t/analyze (t/parse '(leads-to a :done)) g 'a (constantly true)))))
    (is (= '[a a] (:loop (t/analyze (t/parse '(leads-to a :done)) g 'a (constantly true)))))
    (testing "the run that waits forever is a lasso"
      (let [l (:lasso (t/analyze (t/parse '(leads-to a :done)) g 'a (constantly true)))]
        (is (= [] (trace/problems l)))
        (is (= :lasso (get-in l [:meta :kind])))
        (is (= 0 (:loop l)))
        (is (= "then forever: a :again" (trace/show l)))))))

;; --- in a spec --------------------------------------------------------------------------

(defn- check [spec-ns]
  (require spec-ns)
  (spec/check spec-ns {:seed 42 :adequacy false}))

(defn- law [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(deftest what-the-graph-keeps-is-no-law-and-the-rest-are-composed
  (let [r (check 'writ.spec-demo.signup-runs-spec)]
    (is (:ok r))
    (testing "kept by the graph: a note, no law"
      (doseq [nm ["signup#before.1" "signup#never.1" "signup#leads-to.1"]]
        (is (nil? (law r (symbol nm))))
        (is (some #(str/starts-with? % (str "pattern `" nm "`")) (:behaviour-notes r)))))
    (testing "decided by the values: laws composed from :in, which writ proves"
      (doseq [nm '[signup#never.2 signup#once signup#before.2 signup#after signup#leads-to.2]]
        (is (= :proved (:status (law r nm))) (str nm)))
      (is (contains? #{:proved :tested} (:status (law r 'signup#always)))))))

(deftest a-law-the-values-break-fails-with-its-run
  (let [r (check 'writ.spec-demo.signup-runs-slip-spec)
        runs {'signup#never #"^parse-request :ok -> validate-session :authorized -> fetch-profile :"
              'signup#always #"^parse-request :ok -> "
              'signup#once #"^parse-request :ok -> validate-session :authorized -> fetch-profile :found -> :done$"
              'signup#before #"-> fetch-profile :"
              'signup#after #"^parse-request :ok -> validate-session :unauthorized -> :error$"
              'signup#leads-to #"-> fetch-profile :not-found -> :error$"}]
    (is (not (:ok r)))
    (doseq [[nm re] runs]
      (testing (str nm)
        (is (= :failed (:status (law r nm))))
        (is (re-find re (trace/show (:run (law r nm)))))
        (is (= [] (trace/problems (:run (law r nm)))))
        (is (= nm (get-in (law r nm) [:run :meta :law])))))
    (is (re-find #"law `signup#once` fails for\n  in = .*\n  every run must meet \(once .*\n  the run: parse-request :ok"
                 (:message r)))))

(deftest a-pattern-the-graph-breaks-is-a-static-error
  (require 'writ.spec-demo.signup-runs-broken-spec)
  (let [r (spec/check 'writ.spec-demo.signup-runs-broken-spec {:seed 42 :adequacy false})
        err (:error (:static r))]
    (is (not (:ok r)))
    (is (str/includes? err (str "pattern `signup#never`, (never :error (after :validate-session/authorized)), is broken "
                                "by the graph whatever the values: parse-request :ok -> validate-session :authorized "
                                "-> fetch-profile :not-found -> :error")))
    (is (str/includes? err "pattern `signup#once`, (once fetch-profile), is broken by the graph whatever the values: parse-request :bad -> :error"))))

(deftest a-loop-makes-a-walked-law-and-a-cut-off-run-is-inconclusive
  (let [r (check 'writ.spec-demo.descent-spec)]
    (is (:ok r))
    (is (= :tested (:status (law r 'descent#leads-to))))
    (is (= :tested (:status (law r 'descent#never))))
    (is (some #(str/includes? % "leads-to may wait forever round a loop, launch :ok -> then forever: circle :again, so its law walks runs") (:behaviour-notes r))))
  (let [r (check 'writ.spec-demo.spiral-runs-spec)]
    (is (= :inconclusive (:status (law r 'spiral#leads-to))))
    (is (re-find #"took 50 steps without reaching an outcome in :out" (:why (law r 'spiral#leads-to))))
    (testing "a cut-off run that has already broken the pattern breaks it"
      (is (= :failed (:status (law r 'spiral#never))))
      (is (re-find #"^launch :ok -> circle :again \(\d+ times\) -> circle \.\.\. \(cut off at 50 steps\)$"
                   (trace/show (:run (law r 'spiral#never))))))))

(deftest a-pattern-belongs-in-a-behaviour-spec
  (is (re-find #"in a spec without :in or :out, a pattern is \(never a b\) or \(before a b\)"
               (try (eval '(do (ns writ.behaviour-temporal-test.plain (:require [writ.spec :refer [spec never]]))
                               (spec writ.spec-demo.signup {:test false})
                               (never :error)))
                    nil
                    (catch Throwable e (ex-message e)))))
  (in-ns 'writ.behaviour-temporal-test))

(deftest patterns-are-obligations
  (let [os (spec/obligations 'writ.spec-demo.signup-runs-spec)]
    (is (some #(= "behaviour.signup.pattern.once" (:id %)) os))
    (is (some #(= "behaviour.signup.pattern.before.1" (:id %)) os))))

(deftest the-plan-shows-each-pattern-and-how-it-is-checked
  (let [txt (spec/plan 'writ.spec-demo.signup-runs-spec)]
    (is (str/includes? txt "\n  patterns\n    signup#before.1    (before validate-session fetch-profile)\n      holds over the graph"))
    (is (str/includes? txt "    signup#after       (after (fetch-profile (fn [s] (= 1 (:user-id s)))) :done)\n      a law over the runs, composed from :in, so it may be proved")))
  (require 'writ.spec-demo.descent-spec)
  (is (str/includes? (spec/plan 'writ.spec-demo.descent-spec)
                     "a law that walks runs from :in, as a run may break it at `circle`, and a loop leads to it, circle -> circle, so it is only tested"))
  (is (str/includes? (spec/plan 'writ.spec-demo.signup-runs-broken-spec)
                     "    signup#once   (once fetch-profile)\n      broken by the graph, whatever the values: parse-request :bad -> :error")))

(deftest composed-pattern-laws-are-kernel-checked
  (testing "one law of each pattern, composed from :in, through a value predicate and a scope"
    (let [r (spec/check 'writ.spec-demo.signup-runs-spec {:seed 42 :adequacy false :kernel {:budget-ms 600000}})]
      (doseq [nm '[signup#never.2 signup#always signup#once signup#before.2 signup#after signup#leads-to.2]]
        (is (= :kernel-checked (get-in (law r nm) [:kernel :status]))
            (str nm " " (get-in (law r nm) [:kernel :detail]))))))
  (testing "a walked law calls writ's walker, which the kernel route does not model"
    (let [r (spec/check 'writ.spec-demo.descent-spec {:seed 42 :adequacy false :kernel {:budget-ms 600000}})]
      (is (= :unsupported-form (get-in (law r 'descent#leads-to) [:kernel :reason]))))))

(deftest a-conjunction-in-a-predicate-is-tested-as-written
  ;; the kernel route answers a seq inside and/or by its truthiness (translate/truthy-form),
  ;; so the law keeps the predicate whole; composed-pattern-laws-are-kernel-checked proves it
  (require 'writ.spec-demo.signup-runs-spec)
  (let [e (get @spec/registry 'writ.spec-demo.signup-runs-spec)
        prop (:prop (first (filter #(= 'signup#once (:name %)) (bh/behaviour-laws nil e))))]
    (is (some? prop))
    (is (some #(and (seq? %) (= 'if (first %)) (seq? (second %)) (= 'and (first (second %)))
                    (some (fn [x] (and (seq? x) (= 'seq (first x)) (seq? (second x)) (= :token (first (second x)))
                                       (str/starts-with? (str (second (second x))) "in__")))
                          (second %)))
              (tree-seq coll? seq prop)))))

(deftest a-nested-spec-is-one-step-with-its-out-outcomes
  (let [r (check 'writ.spec-demo.enrol-runs-spec)]
    (is (:ok r) (:message r))
    (is (some #(str/starts-with? % "pattern `enrol#before`, (before :writ.spec-demo.onboarding/done seat), holds over the graph")
              (:behaviour-notes r)))
    (is (= :tested (:status (law r 'enrol#never))))
    (is (= :tested (:status (law r 'enrol#after))))
    (is (some #(str/includes? % "a nested spec leads to it, so its law walks runs from :in") (:behaviour-notes r)))))

(deftest where-the-steps-call-each-other-only-the-graph-decides
  (let [r (check 'writ.spec-demo.ticket-chain-runs-spec)]
    (is (:ok r))
    (is (nil? (law r 'ticket-chain#never)))
    (is (some #(= % (str "pattern `ticket-chain#never`, (never (pay (fn [s] (neg? (:paid s))))), is not checked: "
                         "the steps call each other, so a run is not a walk of the graph"))
              (:behaviour-notes r)))))

(deftest outcome-predicates-and-a-driver
  (let [r (check 'writ.spec-demo.ticket-desk-runs-spec)]
    (is (:ok r) (:message r))
    (doseq [nm '[ticket-desk#after ticket-desk#never ticket-desk#once]]
      (is (= :proved (:status (law r nm))) (str nm)))))
