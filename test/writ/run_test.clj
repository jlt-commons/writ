(ns writ.run-test
  "writ.run, the executor that follows a behaviour spec's graph, and the
  runs it records, which a spec's `recorded` holds to the graph and its
  temporal patterns."
  (:require [clojure.edn :as edn]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk]
            [writ.run :as run]
            [writ.spec :as spec]
            [writ.spec.recorded :as recorded]
            [writ.spec.surface :refer [registry]]
            [writ.trace :as trace]
            [writ.spec-demo.front-desk-spec]
            [writ.spec-demo.profile-page-spec]
            [writ.spec-demo.ticket-desk-spec]
            [writ.spec-demo.ticket-graph]
            [writ.spec-demo.ticket-graph-spec]
            [writ.spec-demo.ticket-graph-drift-spec]))

(def ^:private n (atom 0))

(defn- load-spec
  "A fresh target namespace holding target-forms and a spec of it holding
  spec-forms; the spec's name.  The spec's header names the target as
  `T`."
  [target-forms & spec-forms]
  (let [i (swap! n inc)
        t (symbol (str "writ.run-test.t" i))
        nm (symbol (str "writ.run-test.t" i "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~t) ~@target-forms))
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'outcomes ~'before ~'never ~'once
                                                      ~'always ~'after ~'leads-to]]))
                 ~@(clojure.walk/postwalk-replace {'T t} spec-forms))))
    nm))

(defn- target-of [spec-ns] (:target (get @registry spec-ns)))

(defn- strip
  "A trace's states without their values or kinds, for comparing shapes."
  [states]
  (mapv (fn [s] (if (= :par (:kind s)) {:par (mapv strip (:branches s))} (dissoc s :value :kind))) states))

;; --- the executor ------------------------------------------------------------------

(deftest run-follows-the-graph-by-tagged-outcomes
  (let [r (run/run 'writ.spec-demo.ticket-graph nil {:seat 5 :paid 60})]
    (is (= [:booked {:seat 5 :receipt 60}] r))
    (testing "the run's trace rides on the result"
      (let [t (run/trace-of r)]
        (is (= [] (trace/problems t)))
        (is (= 'writ.spec-demo.ticket-graph (get-in t [:meta :target])))
        (is (= {:seat 5 :paid 60} (get-in t [:meta :in])))
        (is (= '[{:step reserve} {:step reserve :outcome :held}
                 {:step pay} {:step pay :outcome :paid}
                 {:step issue} {:step issue :outcome :issued}
                 {:out :booked}]
               (strip (:states t))))
        (is (= {:seat 5 :receipt 60} (:value (last (:states t)))))))
    (testing "another outcome takes its own edge"
      (is (= [:refused {:seat 1}] (run/run 'writ.spec-demo.ticket-graph nil {:seat 1 :paid 60})))
      (is (= [:refused {:seat 5 :owed 10}] (writ.spec-demo.ticket-graph/sell {:seat 5 :paid 40}))))))

(deftest run-reads-outcomes-by-predicates
  (testing "pay returns plain maps, and `outcomes` gives the predicates"
    (is (= [:booked {:seat 5 :receipt 60}] (run/run 'writ.spec-demo.ticket-desk nil {:seat 5 :paid 60})))
    (is (= [:refused {:seat 5 :owed 10}] (run/run 'writ.spec-demo.ticket-desk nil {:seat 5 :paid 40})))))

(deftest run-runs-a-nested-spec-as-a-step
  (let [r (run/run 'writ.spec-demo.front-desk nil {:request {:user-id 1 :token "t"}})
        t (run/trace-of r)
        nested (some :nested (:states t))]
    (is (= :enrolled (first r)))
    (is (= '[{:step screen} {:step screen :outcome :ok}
             {:step writ.spec-demo.onboarding} {:step writ.spec-demo.onboarding :outcome :done}
             {:out :enrolled}]
           (mapv #(dissoc % :nested) (strip (:states t)))))
    (testing "the nested spec's own run is kept with the outcome it ended in"
      (is (= 'writ.spec-demo.onboarding (get-in nested [:meta :target])))
      (is (= :done (:out (last (:states nested))))))))

(deftest run-starts-all-branches-and-joins-them
  (let [r (run/run 'writ.spec-demo.profile-page nil {:user-id 1})]
    (is (= [:done {:name "Ada" :count 1}] r))
    (is (= '[{:step start} {:step start :outcome :ok}
             {:par [[{:step fetch-user} {:step fetch-user :outcome :ok}]
                    [{:step fetch-orders} {:step fetch-orders :outcome :ok}]]}
             {:step fetch-user&fetch-orders :outcome :ok}
             {:step render} {:step render :outcome :ok}
             {:out :done}]
           (strip (:states (run/trace-of r))))))
  (testing "a join gives the first outcome that is not :ok, in join order, with that step's value"
    (is (= [:failed {:error :no-orders}] (run/run 'writ.spec-demo.profile-page nil {:user-id 2})))
    (is (= [:failed {:error :no-user}] (run/run 'writ.spec-demo.profile-page nil {:user-id 3})))))

(def branches
  "all-runs-its-branches-at-once's rendezvous: a promise each branch delivers on starting."
  (atom nil))

(defn meet
  "Branch k has started; whether the other one starts while k waits for it. Branches run one
  after the other never meet, and the wait gives up rather than hang."
  [k]
  (let [ps @branches]
    (deliver (ps k) true)
    (deref (ps ({:a :b :b :a} k)) 30000 false)))

(deftest all-runs-its-branches-at-once
  ;; each branch waits for the other to start, so they meet only if they overlap; no clock read
  (reset! branches {:a (promise) :b (promise)})
  (let [s (load-spec '[(defn start [x] [:ok x])
                       (defn a [x] [:ok (if (writ.run-test/meet :a) :a :a-alone)])
                       (defn b [x] [:ok (if (writ.run-test/meet :b) :b :b-alone)])
                       (defn done [v] [:ok v])]
                     '(spec T {:in {:x Int} :out {:fin Any}})
                     '(graph start {:ok (all a b)} (join a b) {:ok done} done {:ok :fin}))
        r (run/run (target-of s) nil 1)]
    (is (= [:fin [:a :b]] r) "the branches overlap")))

(deftest a-join-may-give-its-own-combination
  (let [s (load-spec '[(defn start [x] [:ok x])
                       (defn a [x] [:ok :a])
                       (defn b [x] (if (pos? x) [:ok :b] [:error :b]))
                       (defn done [v] [:ok v])]
                     '(spec T {:in {:x Int} :out {:fin Any :half Any}})
                     '(graph start {:ok (all a b)}
                             (join [a b] {:ok [:ok :ok], :partial [:ok :error]}) {:ok done, :partial :half}
                             done {:ok :fin}))]
    (is (= [:fin [:a :b]] (run/run (target-of s) nil 1)))
    (is (= [:half [:a :b]] (run/run (target-of s) nil -1)))))

(deftest a-step-with-no-fn-is-named
  ;; the target defines no `start`: the run said only that nil is no Future
  (let [s (load-spec '[(defn done [v] [:ok v])]
                     '(spec T {:in {:x Int} :out {:fin Any}})
                     '(graph start {:ok done} done {:ok :fin}))]
    (is (thrown-with-msg? Exception #"step `start` of writ.run-test.t\d+ has no fn: writ.run-test.t\d+ defines no `start`"
          (run/run (target-of s) nil 1)))))

(def held
  "A gate the slow step of a race waits at until the run is over, so the fast one wins
  however the threads are scheduled; the wait gives up rather than hang."
  (atom nil))

(defn wait-held [] (deref @held 30000 nil))

(deftest any-goes-on-from-the-first-to-finish
  (reset! held (promise))
  (let [s (load-spec '[(defn start [x] [:ok x])
                       (defn slow [x] (writ.run-test/wait-held) [:ok :slow])
                       (defn fast [x] [:ok :fast])]
                     '(spec T {:in {:x Int} :out {:fin Any}})
                     '(graph start {:ok (any slow fast)} slow {:ok :fin} fast {:ok :fin}))
        r (try (run/run (target-of s) nil 1) (finally (deliver @held true)))]
    (is (= [:fin :fast] r))
    (is (= '[{:step start} {:step start :outcome :ok}
             {:par [[{:step slow}] [{:step fast}]]}
             {:step fast :outcome :ok} {:out :fin}]
           (strip (:states (run/trace-of r)))))))

(deftest run-goes-round-a-loop
  (let [s (load-spec '[(defn tick [n] (if (pos? n) [:more (dec n)] [:zero n]))]
                     '(spec T {:in {:n Int} :out {:done Int}})
                     '(graph tick {:more tick, :zero :done}))
        r (run/run (target-of s) nil 3)]
    (is (= [:done 0] r))
    (is (= 4 (count (filter :outcome (:states (run/trace-of r))))))
    (testing ":depth bounds a run, and one cut off is an error with its trace recorded"
      (let [seen (atom nil)
            e (try (run/run (target-of s) nil 50 {:depth 5 :record #(reset! seen %)}) nil
                   (catch Throwable e e))]
        (is (str/includes? (ex-message e) "took 5 steps"))
        (is (nil? (get-in @seen [:meta :end])))
        (is (= 5 (count (filter :outcome (:states @seen)))))))))

(deftest an-outcome-with-no-edge-is-an-error
  (let [s (load-spec '[(defn check [x] (if (pos? x) [:ok x] [:weird x]))]
                     '(spec T {:in {:x Int} :out {:fin Any}})
                     '(graph check {:ok :fin}))]
    (is (= [:fin 1] (run/run (target-of s) nil 1)))
    (let [e (try (run/run (target-of s) nil -1) nil (catch Throwable e e))]
      (is (some? e))
      (is (str/includes? (ex-message e) "step `check`") (ex-message e))
      (is (str/includes? (ex-message e) ":weird") (ex-message e))
      (is (str/includes? (ex-message e) "no edge") (ex-message e)))
    (testing "a result in none of the step's outcomes"
      (let [s (load-spec '[(defn check [x] x)]
                         '(spec T {:in {:x Int} :out {:fin Any}})
                         '(graph check {:ok :fin}))
            e (try (run/run (target-of s) nil 7) nil (catch Throwable e e))]
        (is (str/includes? (ex-message e) "step `check`") (ex-message e))
        (is (str/includes? (ex-message e) "returned 7") (ex-message e))))))

(deftest steps-see-the-resources-of-their-run
  (let [s (load-spec '[(defn start [x] [:ok (+ x (:base writ.run/*resources*))])
                       (defn a [x] [:ok (* x (:k writ.run/*resources*))])
                       (defn b [x] [:ok (:k writ.run/*resources*)])
                       (defn done [v] [:ok v])]
                     '(spec T {:in {:x Int} :out {:fin Any}})
                     '(graph start {:ok (all a b)} (join a b) {:ok done} done {:ok :fin}))]
    (is (= [:fin [33 3]] (run/run (target-of s) {:base 10 :k 3} 1)) "futures see them too")
    (is (nil? run/*resources*))))

(deftest a-run-is-recorded-with-values-or-a-digest
  (let [seen (atom [])]
    (run/run 'writ.spec-demo.ticket-graph nil {:seat 5 :paid 60} {:record #(swap! seen conj %)})
    (is (= 1 (count @seen)))
    (is (= [:booked {:seat 5 :receipt 60}] (get-in (first @seen) [:meta :end])))
    (run/run 'writ.spec-demo.ticket-graph nil {:seat 5 :paid 60} {:record #(swap! seen conj %) :digest :seat})
    (is (= 5 (get-in (second @seen) [:meta :in])))
    (is (true? (get-in (second @seen) [:meta :digested])))
    (is (every? #(= 5 (:value %)) (:states (second @seen))))
    (run/run 'writ.spec-demo.ticket-graph nil {:seat 5 :paid 60} {:record #(swap! seen conj %) :digest :none})
    (is (not-any? #(contains? % :value) (:states (nth @seen 2))))
    (testing "*record* is the default recorder, and record-runs appends runs to an EDN file"
      (let [path (str (java.io.File/createTempFile "writ-runs" ".edn"))]
        (spit path "[]")
        (run/record-runs path #(writ.spec-demo.ticket-graph/sell {:seat 5 :paid 60}))
        (run/record-runs path #(writ.spec-demo.ticket-graph/sell {:seat 1 :paid 60}))
        (let [runs (edn/read-string (slurp path))]
          (is (= 2 (count runs)))
          (is (= [:refused {:seat 1}] (get-in (second runs) [:meta :end])))
          (is (every? trace/trace? runs)))))
    (testing "a step that throws leaves a run cut short, recorded with the error"
      (let [s (load-spec '[(defn boom [x] (throw (ex-info "kaput" {})))]
                         '(spec T {:in {:x Int} :out {:fin Any}})
                         '(graph boom {:ok :fin}))
            seen (atom nil)]
        (is (thrown? Throwable (run/run (target-of s) nil 1 {:record #(reset! seen %)})))
        (is (str/includes? (get-in @seen [:meta :error]) "kaput"))
        (is (nil? (get-in @seen [:meta :end])))))))

;; --- recorded runs, held to the graph ----------------------------------------------------

(defn- verdicts
  "check-runs of spec-ns on runs: [status errors] each."
  [spec-ns runs]
  (mapv (juxt :status :errors) (recorded/check-runs (assoc (get @registry spec-ns) :writ.spec/ns spec-ns) runs)))

(def ^:private ticket 'writ.spec-demo.ticket-graph-spec)

(deftest a-run-of-writ-run-conforms
  (let [runs [(run/trace-of (run/run 'writ.spec-demo.ticket-graph nil {:seat 5 :paid 60}))
              (run/trace-of (run/run 'writ.spec-demo.ticket-graph nil {:seat 1 :paid 60}))]]
    (is (= [[:ok nil] [:ok nil]] (verdicts ticket runs))))
  (testing "nested specs and joins"
    (is (= [[:ok nil]] (verdicts 'writ.spec-demo.front-desk-spec
                                 [(run/trace-of (run/run 'writ.spec-demo.front-desk nil {:request {:user-id 1 :token "t"}}))])))
    (is (= [[:ok nil] [:ok nil]]
           (verdicts 'writ.spec-demo.profile-page-spec
                     [(run/trace-of (run/run 'writ.spec-demo.profile-page nil {:user-id 1}))
                      (run/trace-of (run/run 'writ.spec-demo.profile-page nil {:user-id 2}))])))))

(deftest a-run-the-user-supplies-is-read-in-the-documented-shape
  (is (= [[:ok nil]]
         (verdicts ticket [{:trace '[{:step reserve} {:step reserve :outcome :held}
                                     {:step pay} {:step pay :outcome :short} {:out :refused}]}]))))

(deftest every-transition-must-be-an-edge
  (let [[[st errs]] (verdicts ticket [{:trace '[{:step reserve} {:step reserve :outcome :held}
                                                {:step issue}]}])]
    (is (= :failed st))
    (is (some #(str/includes? % "goes to `issue`, but the graph sends reserve's :held to `pay`") errs) errs))
  (testing "an outcome with no edge"
    (let [[[_ errs]] (verdicts ticket [{:trace '[{:step reserve} {:step reserve :outcome :lost}]}])]
      (is (some #(str/includes? % "reserve gave :lost, which has no edge") errs) errs)))
  (testing "a run that does not start at the first step"
    (let [[[_ errs]] (verdicts ticket [{:trace '[{:step pay} {:step pay :outcome :paid}]}])]
      (is (some #(str/includes? % "starts at `pay`, but the graph's first step is `reserve`") errs) errs)))
  (testing "a run that ends where the graph does not"
    (let [[[_ errs]] (verdicts ticket [{:trace '[{:step reserve} {:step reserve :outcome :taken} {:out :booked}]}])]
      (is (some #(str/includes? % "ends in :booked, but the graph sends reserve's :taken to :refused") errs) errs)))
  (testing "a run of another target"
    (let [[[_ errs]] (verdicts ticket [{:run 'app.other :trace []}])]
      (is (some #(str/includes? % "is of `app.other`") errs) errs)))
  (testing "a join's outcome must be its steps' combined"
    (let [[[_ errs]] (verdicts 'writ.spec-demo.profile-page-spec
                               [{:trace '[{:step start} {:step start :outcome :ok}
                                          {:par [[{:step fetch-user} {:step fetch-user :outcome :ok}]
                                                 [{:step fetch-orders} {:step fetch-orders :outcome :error}]]}
                                          {:step fetch-user&fetch-orders :outcome :ok}]}])]
      (is (some #(str/includes? % "fetch-user&fetch-orders gave :ok, but its steps' outcomes [:ok :error] combine to :error") errs) errs))))

(deftest runs-are-held-to-the-temporal-patterns
  (testing "a run that breaks a pattern"
    (let [[[st errs]] (verdicts ticket [{:trace '[{:step reserve :v {:seat 5}} {:step reserve :outcome :held :v {:seat 5}}
                                                  {:step pay :v {}} {:step pay :outcome :paid :v {:receipt 10}}
                                                  {:step issue :v {:receipt 10}} {:step issue :outcome :issued :v {}}
                                                  {:out :booked :v {}}]}])]
      (is (= :failed st))
      (is (some #(str/includes? % "breaks `ticket-graph#never`") errs) errs)))
  (testing "a run cut short is inconclusive, not a pass"
    (let [[[st errs]] (verdicts ticket [{:trace '[{:step reserve :v {:seat 5 :paid 60}} {:step reserve :outcome :held :v {:seat 5 :paid 60}}]}])]
      (is (= :inconclusive st))
      (is (some #(str/includes? % "cut short") errs) errs)))
  (testing "a pattern whose predicate needs values the run does not keep is inconclusive"
    (let [[[st errs]] (verdicts ticket [{:trace '[{:step reserve} {:step reserve :outcome :held}
                                                  {:step pay} {:step pay :outcome :paid}
                                                  {:step issue} {:step issue :outcome :issued} {:out :booked}]}])]
      (is (= :inconclusive st))
      (is (some #(str/includes? % "keeps no values") errs) errs))))

(deftest a-spec-routed-by-writ-run-checks-its-recorded-runs
  (let [r (spec/check ticket {:seed 42})]
    (is (:ok r) (:message r))
    (is (= 2 (count (:recorded r))))
    (testing "the routing is the graph, and the report says so"
      (is (str/includes? (:message r) "routes through writ.run") (:message r))
      (is (str/includes? (spec/plan ticket) "routing: `sell` routes through writ.run")))))

(deftest recorded-runs-that-do-not-fit-fail-the-check
  (let [r (spec/check 'writ.spec-demo.ticket-graph-drift-spec {:seed 42})
        m (:message r)]
    (is (not (:ok r)))
    (is (= [:failed :failed :inconclusive] (mapv :status (:recorded r))))
    (is (str/includes? m "recorded run of writ.spec-demo.ticket-graph: the run goes to `issue`, but the graph sends reserve's :held to `pay`") m)
    (is (str/includes? m "recorded run of writ.spec-demo.ticket-graph from {:seat 5, :paid 10} breaks `ticket-graph#never`") m)
    (is (str/includes? m "is inconclusive for `ticket-graph#never`") m)
    (is (str/includes? m "(cut short by \"kaput\")") m)))

(deftest a-recorded-run-is-a-trace
  (testing "a trace written by hand reads as writ.run's do"
    (is (= [[:ok nil]]
           (verdicts ticket [(trace/trace {:target 'writ.spec-demo.ticket-graph}
                                          '[{:kind :step :step reserve} {:kind :outcome :step reserve :outcome :held}
                                            {:kind :step :step pay} {:kind :outcome :step pay :outcome :short}
                                            {:kind :end :out :refused}])]))))
  (testing "a recording that holds a trace that is not one fails, naming what is wrong"
    (let [path (str (java.io.File/createTempFile "writ-runs" ".edn"))
          e (assoc (get @registry ticket) :writ.spec/ns ticket :recordings [path])]
      (spit path (pr-str [(trace/trace {:target 'writ.spec-demo.ticket-graph} [{:kind :step}])]))
      (let [[r] (recorded/check-recorded e)]
        (is (= :failed (:status r)))
        (is (some #(str/includes? % "state 1 enters no step") (:errors r)) (:errors r))))))

(deftest a-run-cut-short-after-it-broke-a-pattern-is-failed
  ;; regression: the order that broke it ended in a step's outcome, which
  ;; the old text of an order read past its end and threw on
  (let [[[st errs]] (verdicts ticket [{:trace '[{:step reserve :v {:seat 5}} {:step reserve :outcome :held :v {:seat 5}}
                                                {:step pay :v {}} {:step pay :outcome :paid :v {:receipt 10}}
                                                {:step issue :v {:receipt 10}} {:step issue :outcome :issued :v {}}]
                                        :error "kaput"}])]
    (is (= :failed st))
    (is (some #(str/includes? % "breaks `ticket-graph#never`, (never (issue (fn [v] (< (:receipt v) 50)))): reserve :held -> pay :paid -> issue :issued") errs) errs)))
