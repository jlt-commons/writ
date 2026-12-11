(ns writ.behaviour-plan-test
  "`plan` and `mermaid` for a behaviour spec: the graph, how each step's
  outcomes are read, the routing, the loops and the laws each step gets."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]))

(defn- squeeze
  "Text with the runs of spaces that align its columns made one."
  [s]
  (str/replace s #"(\S) {2,}" "$1 "))

(defn- has [text & lines]
  (doseq [l lines]
    (is (str/includes? (squeeze text) (squeeze l)) (str "missing: " (pr-str l) "\nin:\n" text))))

(defn- lacks [text & lines]
  (doseq [l lines]
    (is (not (str/includes? text l)) (str "unexpected: " (pr-str l) "\nin:\n" text))))

(deftest the-plan-shows-the-interface-and-the-steps
  (let [p (spec/plan 'writ.spec-demo.onboarding-spec)]
    (has p
         "behaviour graph `onboarding`"
         "\n  in: {:request {:user-id Int, :token String}}"
         "\n    :done   {:profile {:email String, :name String}}"
         "\n    :error  {:error Keyword}"
         "\n    parse-request  fn `parse-request`, the first step"
         "\n      :ok -> validate-session"
         "\n      :bad -> :error"
         "\n      outcomes: the tags its code returns, :bad and :ok"
         "\n      laws over :in, composed, so they may be proved"
         "\n        onboarding:parse-request  every result is in one of its outcomes, :bad or :ok"
         "\n        onboarding:parse-request:ok  some input gives :ok"
         "\n      laws over what parse-request passes on, composed from :in (1 path), so they may be proved"
         "\n      laws over what validate-session passes on, composed from :in (1 path)"
         "\n  routing: nowhere; the code does not route the graph (a caller does), so there is nothing to check"
         "\n  loops: none")
    (testing "plan runs no law"
      (lacks p ":proved" ":tested" "failed"))))

(deftest the-plan-shows-a-nested-spec
  (let [p (spec/plan 'writ.spec-demo.enrol-spec)]
    (has p
         "\n    writ.spec-demo.onboarding  the spec writ.spec-demo.onboarding-spec, by its interface, the first step"
         "\n      outcomes: its spec's :out, :done and :error"
         "\n    seat  fn `seat`"
         "\n      its interface, :in and :out, is checked by writ.spec-demo.onboarding-spec, and what this spec says of what it hands on rests on that check: it holds only as that check does"
         "\n        enrol:writ.spec-demo.onboarding:error:out  on :error, what it passes on has the shape :out gives :refused, (Or {:reason Keyword} {:error Keyword}), against its interface alone"
         "\n      laws over what writ.spec-demo.onboarding passes on, composed from the interface of writ.spec-demo.onboarding, not its code (1 path), so they may be proved"
         "\n        enrol:seat:full  some input gives :full"
         "\n        enrol:seat:seated:out  on :seated, what it passes on has the shape :out gives :enrolled, {:email String}")))

(deftest the-plan-shows-a-driver
  (let [p (spec/plan 'writ.spec-demo.ticket-desk-spec)]
    (has p
         "\n  routing: the driver `sell`, named by :entry; every edge is a route it takes, and it takes no other"
         "\n    left to laws, where its tests do not decide an outcome: ticket-desk:pay#route.1, ticket-desk:pay#route.2"
         "\n      outcomes: `outcomes` predicates, :paid (contains? r :receipt) and :short (contains? r :owed)"
         "\n        ticket-desk:pay#cases  no two of its predicates hold of one result"
         "\n        ticket-desk:pay#route.1  where `sell` sends pay's result to :refused, it is not in :paid, over `sell`'s input")))

(deftest the-plan-shows-a-path-it-cannot-check-in-the-sources-names
  (let [p (spec/plan 'writ.spec-demo.ticket-peek-spec)]
    (has p
         "\n    a path whose route writ cannot check, its tests of pay's result mention more than it: [:refused (pay held)], when (= o :held)"
         "where [o held] is (reserve order)")
    (lacks p "p__" "hash-map")))

(deftest the-plan-shows-steps-that-call-each-other
  (let [p (spec/plan 'writ.spec-demo.ticket-chain-spec)]
    (has p
         "\n  routing: the steps call each other: pay calls issue, reserve calls pay; every edge is a route they take, and they take no other"
         "\n      outcomes: the tags its code returns, :taken and :held by its call of `pay`"
         "\n        ticket-chain:reserve  every run from it ends in one of the outcomes it leads to, :issued, :short or :taken")))

(deftest the-plan-shows-a-loop-and-how-it-stops
  (let [p (spec/plan 'writ.spec-demo.ticket-state-spec)]
    (has p
         "\n  routing: the driver `run`, found by its name; every edge is a route it takes, and it takes no other"
         "\n  loops"
         "\n    `run` loops over its states, which bound it: no path through it comes back to a state, so it stops"))
  (testing "a graph loop that changes its value composes the steps after it from its root"
    (has (spec/plan 'writ.spec-demo.ticket-spin-spec)
         "\n    reserve -> reserve, which changes what it passes on; at `reserve`, its root, what comes round is any value of its type, so the steps after it compose from there, and reserve#loop shows the loop keeps that"
         "\n    `run` loops: its loop comes back to a state it was in"
         "; check passes it only if it descends or has a :decreases measure"))
  (testing "one whose values writ cannot read walks the steps after it"
    (has (spec/plan 'writ.spec-demo.drift-spec)
         "\n    circle -> circle, which changes what it passes on, and no step on it has a type to range over"))
  (testing "a graph loop that passes its input on composes"
    (has (spec/plan 'writ.spec-demo.orbit-spec)
         "which passes on its input unchanged (the #same laws), so the steps on it compose over the paths that do not go round it"
         "#same  what takes :again is passed on unchanged")))

(deftest the-plan-shows-outcome-predicates-and-types
  (has (spec/plan 'writ.spec-demo.signin-spec)
       "\n      outcomes: `outcomes` predicates, :found (contains? r :account) and :unknown (contains? r :error)")
  (has (spec/plan 'writ.spec-demo.invoice-spec)
       "\n      outcomes: types, Paid, a {:status Keyword, :amount Nat} where (= :paid (:status i)) and Due, a {:status Keyword, :amount Nat, :owed Nat} where (= :due (:status i))"
       "\n      Paid -> receipt"))

(deftest the-plan-shows-step-laws
  (has (spec/plan 'writ.spec-demo.signup-spec)
       "\n        signup:fetch-profile:found:ensures  on :found, ensures (= (:user-id s) (-> s' :profile :id))"
       "\n        signup:validate-session:authorized:when  gives :authorized only when (seq (:token s))"
       "\n        signup:fetch-profile:found:changes  on :found, changes only :profile"
       "\n        signup:fetch-profile:at  at it, (not (neg? (:user-id s)))"))

(deftest the-plan-shows-a-nested-specs-laws
  (has (spec/plan 'writ.spec-demo.front-desk-spec)
       "\n        front-desk:writ.spec-demo.onboarding:done:ensures  on :done, ensures (map? s'), against its interface alone"
       "\n        front-desk:writ.spec-demo.onboarding:at  at it, (pos? (-> s :request :user-id))")
  (has (spec/plan 'writ.spec-demo.onboarding-ann-spec)
       "\n      laws over its ann's type, {:user-id Int, :token String}, so they may be proved"))

(deftest the-plan-reads-the-spec-before-the-code
  (let [p (spec/plan 'writ.spec-demo.ticket-blank-spec)]
    (has p "`writ.spec-demo.ticket-blank` has no code yet"
         "\n      :held -> pay"
         "\n  routing: read once there is code")))

(deftest the-plan-shows-static-errors-without-throwing
  (has (spec/plan 'writ.spec-demo.onboarding-stray-spec)
       "\n  static errors\n    "))

(deftest mermaid-draws-a-behaviour-graph
  (let [m (spec/mermaid 'writ.spec-demo.onboarding-spec)]
    (has m
         "stateDiagram-v2"
         "\n  [*] --> parse_request"
         "\n  parse_request --> validate_session : ok"
         "\n  parse_request --> out_error : bad"
         "\n  out_done --> [*]")
    (is (= m (spec/mermaid 'writ.spec-demo.onboarding-spec {:graph 'onboarding}))))
  (testing "a nested spec is a composite state holding its graph"
    (has (spec/mermaid 'writ.spec-demo.enrol-spec)
         "\n  state \"writ.spec-demo.onboarding\" as writ_spec_demo_onboarding {"
         "\n    [*] --> writ_spec_demo_onboarding__parse_request"
         "\n    writ_spec_demo_onboarding__fetch_profile --> writ_spec_demo_onboarding__out_done : found"
         "\n  writ_spec_demo_onboarding --> seat : done"
         "\n  seat --> out_refused : full")))
