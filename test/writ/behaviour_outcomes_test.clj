(ns writ.behaviour-outcomes-test
  "A behaviour spec's outcomes: read from the code's tagged returns,
  given by predicates for code that returns plain values, or named by
  states; and the walk through the graph, cut off at :depth."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.returns :as returns]))

(def ^:private n (atom 0))

(defn- load-spec
  "A fresh spec namespace holding forms; its name."
  [& forms]
  (let [nm (symbol (str "writ.behaviour-outcomes-test.s" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'ann ~'outcomes ~'refine]]))
                 ~@forms)))
    nm))

(defn- load-error
  "The message loading forms fails with, or nil."
  [& forms]
  (try (apply load-spec forms) nil (catch Throwable e (ex-message e))))

(defn- static-error
  "What the static check of the spec forms make says, or nil."
  [& forms]
  (let [r (spec/check (apply load-spec forms) {:seed 42 :adequacy false :prove false})]
    (when-not (:ok (:static r)) (:error (:static r)))))

(defn- law [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(defn- laws-of [r prefix]
  (set (keep #(when (str/starts-with? (str (:law %)) prefix) (:law %)) (:laws r))))

;; --- reading outcomes from the code ---------------------------------------------

(deftest outcomes-are-read-from-the-return-paths
  (testing "each branch's tagged vector"
    (let [r (returns/step-returns 'writ.spec-demo.onboarding 'validate-session)]
      (is (= #{:authorized :unauthorized} (set (keep :tag r))))
      (is (not-any? :open r))))
  (testing "through a helper of the target, with the path that gets there"
    (let [r (returns/step-returns 'writ.spec-demo.checkin 'find-booking)
          wait (first (filter #(= :waitlist (:tag %)) r))]
      (is (= #{:missing :suite :room :waitlist} (set (keep :tag r))))
      (is (= '[:waitlist guest] (:form wait)))
      (is (= 'room-for (:in wait)))
      (is (= '[(not (nil? guest)) (not (:vip guest)) (not (pos? (:nights guest)))] (:when wait)))))
  (testing "a tag that is looked up is not read: the path is open"
    (let [r (returns/step-returns 'writ.spec-demo.relay 'classify)]
      (is (empty? (keep :tag r)))
      (is (re-find #"the tag is computed" (:open (first r))))))
  (testing "a thrown path returns nothing"
    (is (= [:found] (keep :tag (returns/returns-of
                                 '(fn [x] (if (pos? x) [:found x] (throw (ex-info "no" {}))))))))))

(deftest an-outcome-the-graph-lacks-is-a-static-error
  (let [r (spec/check 'writ.spec-demo.checkin-spec {:seed 42})
        err (:error (:static r))]
    (is (not (:ok r)))
    (is (str/includes? err "step `find-booking` can return :waitlist, which has no edge")
        err)
    (is (str/includes? err "[:waitlist guest] in `room-for`, when (not (nil? guest)) and (not (:vip guest)) and (not (pos? (:nights guest)))")
        err)))

(deftest an-edge-no-path-produces-is-a-static-error
  (is (re-find #"step `validate-session` maps :expired, but no return path of its code gives it"
               (static-error '(spec writ.spec-demo.onboarding
                                {:in {:request {:user-id Int, :token String}} :out {:done Any :error Any}})
                             '(graph parse-request    {:ok validate-session, :bad :error}
                                     validate-session {:authorized fetch-profile, :unauthorized :error,
                                                       :expired :error}
                                     fetch-profile    {:found :done, :not-found :error})))))

(deftest a-step-that-tags-nothing-needs-outcomes
  (is (re-find #"step `find-account` returns no tagged value.*tag its returns, \[:found value\], or give its outcomes, \(outcomes find-account \{:found pred, ...\}\)"
               (static-error '(spec writ.spec-demo.signin
                                {:in {:user-id Int, :pin Int} :out {:signed-in Any :refused Any}})
                             '(graph find-account {:found check-pin, :unknown :refused}
                                     check-pin    {:ok :signed-in, :bad-pin :refused})))))

(deftest a-computed-tag-falls-back-to-the-laws
  (let [r (spec/check 'writ.spec-demo.relay-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= :witnessed (:status (law r 'relay:classify:urgent))) (:message r))
    (is (str/includes? (:message r) "step `classify`: its outcomes are not read from its code")
        (:message r))
    (is (str/includes? (:message r) "relay:classify and its edges' laws test them") (:message r))))

;; --- outcome predicates ------------------------------------------------------------

(deftest outcomes-route-plain-returns
  (let [r (spec/check 'writ.spec-demo.signin-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= '#{signin:find-account signin:find-account#cases
              signin:find-account:found signin:find-account:unknown
              signin:check-pin signin:check-pin#cases signin:check-pin:ok signin:check-pin:bad-pin
              signin:find-account:unknown:out signin:check-pin:ok:out signin:check-pin:bad-pin:out}
           (laws-of r "signin:")))
    (testing "check-pin's inputs are find-account's :found results: it is reached and gives each outcome"
      (is (= :witnessed (:status (law r 'signin:check-pin:ok))) (:message r))
      (is (= :witnessed (:status (law r 'signin:check-pin:bad-pin))) (:message r)))))

(deftest outcome-predicates-are-exhaustive-and-exclusive
  (testing "two predicates that both hold"
    (let [r (spec/check 'writ.spec-demo.signin-overlap-spec {:seed 42 :adequacy false})]
      (is (not (:ok r)))
      (is (= :failed (:status (law r 'signin:find-account#cases))) (:message r))
      (is (str/includes? (:message r) "the predicates of :found and :unknown both hold of a result of find-account")
          (:message r))))
  (testing "no predicate holds"
    (let [r (spec/check 'writ.spec-demo.signin-gap-spec {:seed 42 :adequacy false})]
      (is (not (:ok r)))
      (is (= :failed (:status (law r 'signin:find-account))) (:message r))
      (is (= :failed (:status (law r 'signin:find-account:unknown))) (:message r)))))

(deftest outcomes-are-checked-against-the-graph
  (let [header '(spec writ.spec-demo.signin
                  {:in {:user-id Int, :pin Int} :out {:signed-in Any :refused Any}})
        g '(graph find-account {:found check-pin, :unknown :refused}
                  check-pin    {:ok :signed-in, :bad-pin :refused})]
    (testing "the form"
      (is (re-find #"`outcomes find-account` takes a map of outcome keywords to predicates"
                   (load-error header g '(outcomes find-account [:found])))))
    (testing "a step the graph has"
      (is (re-find #"`outcomes nope`: the graph has no step `nope`"
                   (static-error header g '(outcomes nope {:found map?})))))
    (testing "exactly its edges' outcomes"
      (let [err (static-error header g '(outcomes find-account {:found map?, :gone map?})
                              '(outcomes check-pin {:ok map?, :bad-pin map?}))]
        (is (re-find #"`outcomes find-account` gives :gone, which is not an outcome of the step in the graph" err))
        (is (re-find #"`outcomes find-account` leaves out :unknown" err))))))

;; --- states as outcomes ----------------------------------------------------------

(deftest a-state-is-an-outcome
  (let [r (spec/check 'writ.spec-demo.invoice-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= '#{invoice:settle invoice:settle#cases invoice:settle:Paid invoice:settle:Due
              invoice:receipt invoice:receipt:sent invoice:remind invoice:remind:sent
              invoice:receipt:sent:out invoice:remind:sent:out}
           (laws-of r "invoice:")))
    (is (= :witnessed (:status (law r 'invoice:remind:sent))) (:message r)))
  (testing "a state the spec does not have"
    (is (re-find #"step `settle` names outcome `Gone`, which is no refinement or data constructor of the spec"
                 (static-error '(spec writ.spec-demo.invoice {:in {:amount Nat, :paid Nat} :out {:closed Any}})
                               '(graph settle {Gone receipt} receipt {:sent :closed}))))))

;; --- the walk's length ------------------------------------------------------------

(deftest a-walk-stops-at-its-depth
  (let [m {:entry 'a :steps {'a {:edges {:again 'a} :run (fn [x] [:again x])}}}
        w (brun/walk m 0 7)]
    (is (= 7 (count (:visits w))))
    (is (nil? (:end w)))
    (is (= 'a (:cut-off w)))))

(deftest a-run-cut-off-is-inconclusive
  (testing "an odd count circles for ever: the law is not passed"
    (let [r (spec/check 'writ.spec-demo.drift-spec {:seed 42 :adequacy false})
          l (law r 'drift:circle)]
      (is (not (:ok r)))
      (is (= :inconclusive (:status l)) (:message r))
      (is (re-find #"took 50 steps without reaching an outcome in :out, at step `circle` \(raise :depth or check for a loop\)"
                   (:why l)))
      (is (str/includes? (:message r) "law `drift:circle` is inconclusive") (:message r))
      (is (= :witnessed (:status (law r 'drift:circle:landed))) (:message r))))
  (testing "the check's :depth wins over the spec's"
    (let [r (spec/check 'writ.spec-demo.drift-spec {:seed 42 :adequacy false :depth 20})]
      (is (re-find #"took 20 steps" (:why (law r 'drift:circle)))))))

(deftest depth-is-checked
  (is (re-find #":depth is the most steps a run of the graph takes, a positive integer"
               (load-error '(spec writ.spec-demo.orbit {:in {:n Int} :out {:down Any} :depth 0})))))
