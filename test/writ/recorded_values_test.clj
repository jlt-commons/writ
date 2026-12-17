(ns writ.recorded-values-test
  "Recorded runs of a behaviour graph held to the step laws: the values
  a run kept at each step meet the step's `ensures`, `when`, `changes`
  and `at`, and its outcome is the one its `outcomes` predicates read.
  A value the run digested or dropped leaves its laws unchecked."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk]
            [writ.run :as run]
            [writ.spec :as spec]
            [writ.spec.recorded :as recorded]
            [writ.spec.surface :refer [registry]]
            [writ.spec-demo.front-desk-spec]
            [writ.spec-demo.signin-spec]
            [writ.spec-demo.signup]
            [writ.spec-demo.signup-spec]
            [writ.spec-demo.signup-recorded-spec]
            [writ.spec-demo.ticket-graph]
            [writ.spec-demo.ticket-graph-spec]))

(def ^:private n (atom 0))

(defn- load-spec
  "A fresh target namespace holding target-forms and a spec of it
  holding spec-forms, whose header names the target `T`; the spec's
  name."
  [target-forms & spec-forms]
  (let [i (swap! n inc)
        t (symbol (str "writ.recorded-values-test.t" i))
        nm (symbol (str "writ.recorded-values-test.t" i "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~t) ~@target-forms))
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'outcomes ~'ensures ~'at ~'changes]]))
                 ~@(clojure.walk/postwalk-replace {'T t} spec-forms))))
    nm))

(def held
  "A gate a race's slow step waits at until the run is over; the wait gives up rather than hang."
  (atom nil))

(defn wait-held [] (deref @held 30000 nil))

(defn- target-of [spec-ns] (:target (get @registry spec-ns)))

(defn- checked
  "check-runs of spec-ns on runs."
  [spec-ns runs]
  (recorded/check-runs (assoc (get @registry spec-ns) :writ.spec/ns spec-ns) runs))

(defn- has? [msgs s] (some #(str/includes? % s) msgs))

(def ^:private signup 'writ.spec-demo.signup-spec)

(defn- signup-run
  "A recorded run of signup through validate-session and fetch-profile,
  fetch-profile given session and passing on found."
  [session found]
  {:run 'writ.spec-demo.signup :in {:request {:user-id 1 :token "t"}}
   :trace [{:step 'parse-request :v {:request {:user-id 1 :token "t"}}}
           {:step 'parse-request :outcome :ok :v session}
           {:step 'validate-session :v session}
           {:step 'validate-session :outcome :authorized :v session}
           {:step 'fetch-profile :v session}
           {:step 'fetch-profile :outcome :found :v found}
           {:out :done :v found}]})

(deftest a-run-of-writ-run-meets-its-step-laws
  (let [[r] (checked signup [(run/trace-of (run/run 'writ.spec-demo.signup nil {:request {:user-id 1 :token "t"}}))])]
    (is (= :ok (:status r)) (:errors r))
    (is (empty? (:unchecked r)) (:unchecked r))))

(deftest recorded-values-are-held-to-each-step-law
  (let [s {:user-id 1 :token "t"}]
    (testing "ensures"
      (let [[r] (checked signup [(signup-run s (assoc s :profile {:id 2}))])]
        (is (= :failed (:status r)))
        (is (has? (:errors r) "breaks `signup:fetch-profile:found:ensures`") (:errors r))
        (is (has? (:errors r) "at position 6") (:errors r))
        (is (has? (:errors r) "given {:user-id 1, :token \"t\"}") (:errors r))
        (is (has? (:errors r) "{:id 2}") (:errors r))
        (is (has? (:errors r) "recorded run of writ.spec-demo.signup from") (:errors r))))
    (testing "changes"
      (let [[r] (checked signup [(signup-run s {:user-id 1 :profile {:id 1}})])]
        (is (has? (:errors r) "breaks `signup:fetch-profile:found:changes`") (:errors r))))
    (testing "when"
      (let [s' {:user-id 1 :token ""}
            [r] (checked signup [(signup-run s' (assoc s' :profile {:id 1}))])]
        (is (has? (:errors r) "breaks `signup:validate-session:authorized:when`") (:errors r))
        (is (not (has? (:errors r) "fetch-profile:found:ensures")) (:errors r))))
    (testing "at"
      (let [s' {:user-id -3 :token "t"}
            [r] (checked signup [(signup-run s' (assoc s' :profile {:id -3}))])]
        (is (has? (:errors r) "breaks `signup:fetch-profile:at`") (:errors r))
        (is (has? (:errors r) "at position 5") (:errors r))))
    (testing "a law on another outcome does not apply"
      (let [s {:user-id 3 :token "t"}
            [r] (checked signup [{:trace [{:step 'parse-request :v {:request {:user-id 3 :token "t"}}}
                                          {:step 'parse-request :outcome :ok :v s}
                                          {:step 'validate-session :v s}
                                          {:step 'validate-session :outcome :authorized :v s}
                                          {:step 'fetch-profile :v s}
                                          {:step 'fetch-profile :outcome :not-found :v {:error :not-found}}
                                          {:out :error :v {:error :not-found}}]}])]
        (is (= :ok (:status r)) (:errors r))))))

(deftest a-law-that-throws-on-a-recorded-value-breaks
  (let [[r] (checked signup [(signup-run "not a map" "nor this")])]
    (is (= :failed (:status r)))
    (is (has? (:errors r) "breaks `signup:fetch-profile:found:changes`") (:errors r))
    (is (has? (:errors r) "threw") (:errors r))))

(deftest an-outcome-is-the-one-its-predicates-read
  (let [trace (fn [v] {:trace [{:step 'find-account :v {:user-id 1 :pin 1}}
                               {:step 'find-account :outcome :found :v v}]})
        [ok bad] (checked 'writ.spec-demo.signin-spec [(trace {:account {:name "Ada"} :pin 1}) (trace {:error :nope})])]
    (is (not (has? (:errors ok) "find-account`")) (:errors ok))
    (is (= :failed (:status bad)))
    (is (has? (:errors bad) "breaks `signin:find-account`") (:errors bad))
    (is (has? (:errors bad) "[:unknown]") (:errors bad))))

(deftest values-a-run-does-not-keep-leave-their-laws-unchecked
  (testing "a digest"
    (let [t (run/trace-of (run/run 'writ.spec-demo.signup nil {:request {:user-id 1 :token "t"}} {:digest hash}))
          [r] (checked signup [t])]
      (is (= :ok (:status r)) (:errors r))
      (is (has? (:unchecked r) "`signup:fetch-profile:found:ensures` is not checked") (:unchecked r))
      (is (has? (:unchecked r) "digest") (:unchecked r))))
  (testing ":digest :none"
    (let [t (run/trace-of (run/run 'writ.spec-demo.signup nil {:request {:user-id 1 :token "t"}} {:digest :none}))
          [r] (checked signup [t])]
      (is (= :ok (:status r)) (:errors r))
      (is (has? (:unchecked r) "`signup:fetch-profile:at` is not checked") (:unchecked r))))
  (testing "a hand-written run with no values"
    (let [[r] (checked signup [{:trace '[{:step parse-request} {:step parse-request :outcome :ok}
                                         {:step validate-session} {:step validate-session :outcome :unauthorized}
                                         {:out :error}]}])]
      (is (= :ok (:status r)) (:errors r))
      (is (not (has? (:unchecked r) "fetch-profile")) "no law of fetch-profile applies")
      (is (has? (:unchecked r) "the replay of `validate-session` is not checked") (:unchecked r))))
  (testing "a value kept on one side only"
    (let [[r] (checked signup [(update (signup-run {:user-id 1 :token "t"} nil) :trace
                                       (fn [ps] (mapv #(if (= :found (:outcome %)) (dissoc % :v) %) ps)))])]
      (is (has? (:unchecked r) "`signup:fetch-profile:found:ensures` is not checked") (:unchecked r))
      (is (not (has? (:unchecked r) "fetch-profile:at")) "at needs only the input"))))

(deftest a-digested-run-decides-no-pattern-its-values-decide
  (let [t (run/trace-of (run/run 'writ.spec-demo.ticket-graph nil {:seat 5 :paid 60} {:digest hash}))
        [r] (checked 'writ.spec-demo.ticket-graph-spec [t])]
    (is (not= :ok (:status r)) "a pattern on digested values is not decided by them")
    (is (has? (:errors r) "inconclusive for `ticket-graph#never`") (:errors r))))

(deftest nested-runs-are-held-to-their-own-step-laws
  (testing "the outer spec's laws on a nested step"
    (let [t (run/trace-of (run/run 'writ.spec-demo.front-desk nil {:request {:user-id 1 :token "t"}}))
          [r] (checked 'writ.spec-demo.front-desk-spec [t])]
      (is (= :ok (:status r)) (:errors r)))
    (let [s (load-spec '[(defn screen [x] [:ok x])]
                       '(spec T {:in {:request Any} :out {:in Any :out Any}})
                       '(graph screen {:ok writ.spec-demo.signup}
                               writ.spec-demo.signup {:done :in, :error :out})
                       '(at writ.spec-demo.signup (fn [s] (pos? (-> s :request :user-id)))))
          inner (fn [sess found] (assoc (signup-run sess found) :run 'writ.spec-demo.signup))
          in {:request {:user-id 1 :token "t"}}
          run-of (fn [x nested]
                   {:trace [{:step 'screen :v x} {:step 'screen :outcome :ok :v x}
                            {:step 'writ.spec-demo.signup :v x}
                            {:step 'writ.spec-demo.signup :outcome :done :v (:v (last (:trace nested)))
                             :nested nested}
                            {:out :in :v (:v (last (:trace nested)))}]})
          sess {:user-id 1 :token "t"}
          ada {:id 1 :email "ada@example.com" :name "Ada"}
          [ok bad-at bad-inner] (checked s [(run-of in (inner sess (assoc sess :profile ada)))
                                            (run-of {:request {:user-id -1}} (inner sess (assoc sess :profile ada)))
                                            (run-of in (inner sess (assoc sess :profile {:id 9})))])]
      (is (= :ok (:status ok)) (:errors ok))
      (is (has? (:errors bad-at) (str "breaks `" (last (str/split (name (target-of s)) #"\.")) ":writ.spec-demo.signup:at`")) (:errors bad-at))
      (is (has? (:errors bad-inner) "in its run of writ.spec-demo.signup") (:errors bad-inner))
      (is (has? (:errors bad-inner) "breaks `signup:fetch-profile:found:ensures`") (:errors bad-inner)))))

(deftest branches-are-held-to-their-step-laws
  (let [s (load-spec '[(defn start [x] [:ok x])
                       (defn a [x] [:ok (inc x)])
                       (defn b [x] [:ok (dec x)])
                       (defn done [v] [:ok v])]
                     '(spec T {:in {:x Int} :out {:fin Any}})
                     '(graph start {:ok (all a b)} (join a b) {:ok done} done {:ok :fin})
                     '(ensures a (fn [s s'] (= s' (inc s))))
                     '(ensures b (fn [s s'] (= s' (dec s)))))
        good (run/trace-of (run/run (target-of s) nil 1))
        bad {:trace '[{:step start :v 1} {:step start :outcome :ok :v 1}
                      {:par [[{:step a :v 1} {:step a :outcome :ok :v 2}]
                             [{:step b :v 1} {:step b :outcome :ok :v 7}]]}
                      {:step a&b :outcome :ok :v [2 7]}
                      {:step done :v [2 7]} {:step done :outcome :ok :v [2 7]} {:out :fin :v [2 7]}]}
        [g r] (checked s [good bad])]
    (is (= :ok (:status g)) (:errors g))
    (is (= :failed (:status r)))
    (is (has? (:errors r) ":b:ensures`") (:errors r))
    (is (has? (:errors r) "branch 2") (:errors r))
    (is (not (has? (:errors r) ":a:ensures`")) (:errors r)))
  (testing "the step that wins a race is checked on the value it was given"
    ;; slow waits at a gate until the run is over, so fast wins however the threads are scheduled
    (let [s (load-spec '[(defn start [x] [:ok x])
                         (defn slow [x] (writ.recorded-values-test/wait-held) [:ok x])
                         (defn fast [x] [:ok (* 2 x)])]
                       '(spec T {:in {:x Int} :out {:fin Any}})
                       '(graph start {:ok (any slow fast)} slow {:ok :fin} fast {:ok :fin})
                       '(ensures fast (fn [s s'] (= s' (* 2 s)))))
          _ (reset! held (promise))
          good (run/trace-of (try (run/run (target-of s) nil 3) (finally (deliver @held true))))
          bad {:trace '[{:step start :v 3} {:step start :outcome :ok :v 3}
                        {:par [[{:step slow :v 3}] [{:step fast :v 3}]]}
                        {:step fast :outcome :ok :v 5} {:out :fin :v 5}]}
          [g r] (checked s [good bad])]
      (is (= :ok (:status g)) (:errors g))
      (is (has? (:errors r) ":fast:ensures`") (:errors r))
      (is (has? (:errors r) "given 3") (:errors r)))))

(deftest the-check-fails-on-a-recorded-value-that-breaks-a-law
  (let [r (spec/check 'writ.spec-demo.signup-recorded-spec {:seed 42})]
    (is (not (:ok r)))
    (is (= [:failed :ok] (mapv :status (:recorded r))))
    (is (str/includes? (:message r) "recorded run of writ.spec-demo.signup from 1: `signup:fetch-profile:found:ensures` is not checked at position 6: the run keeps its values digested (:digest)") (:message r))
    (is (str/includes? (:message r) "breaks `signup:fetch-profile:found:ensures`") (:message r))
    (is (not (str/includes? (:message r) "breaks `signup:fetch-profile:found:changes`")) (:message r))))
