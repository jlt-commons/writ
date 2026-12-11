(ns writ.recorded-replay-test
  "Recorded runs of a behaviour graph held to the code and the interface:
  each pure step is called again on the value that entered it and must
  give the outcome and value it gave, what the run hands to the spec's
  outcomes has their :out shape, and the values pass along the edges as
  they are."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk]
            [writ.run :as run]
            [writ.spec :as spec]
            [writ.spec.recorded :as recorded]
            [writ.spec.surface :refer [registry]]
            [writ.spec-demo.gate-run-spec]
            [writ.spec-demo.profile-page-spec]
            [writ.spec-demo.ticket-counter-spec]
            [writ.spec-demo.ticket-fee-spec]
            [writ.spec-demo.ticket-graph]
            [writ.spec-demo.ticket-graph-spec]
            [writ.spec-demo.ticket-stall]
            [writ.spec-demo.ticket-stall-spec]))

(defn- checked
  "check-runs of spec-ns on runs."
  [spec-ns runs]
  (recorded/check-runs (assoc (get @registry spec-ns) :writ.spec/ns spec-ns) runs))

(defn- has? [msgs s] (some #(str/includes? % s) msgs))

(def ^:private ticket 'writ.spec-demo.ticket-graph-spec)

(defn- ticket-run
  "A run of ticket-graph through pay and issue, pay passing on paid,
  issue passing on issued."
  [paid issued]
  {:run 'writ.spec-demo.ticket-graph :in {:seat 5 :paid 60}
   :trace [{:step 'reserve :v {:seat 5 :paid 60}}
           {:step 'reserve :outcome :held :v {:seat 5 :paid 60}}
           {:step 'pay :v {:seat 5 :paid 60}}
           {:step 'pay :outcome :paid :v paid}
           {:step 'issue :v paid}
           {:step 'issue :outcome :issued :v issued}
           {:out :booked :v issued}]})

(deftest a-run-of-writ-run-replays-as-recorded
  (let [[r] (checked ticket [(run/trace-of (run/run 'writ.spec-demo.ticket-graph nil {:seat 5 :paid 60}))])]
    (is (= :ok (:status r)) (:errors r))
    (is (empty? (:unchecked r)) (:unchecked r))))

(deftest each-step-is-replayed-on-its-recorded-input
  (testing "a value the code no longer gives"
    (let [[r] (checked ticket [(ticket-run {:seat 5 :receipt 99} {:seat 5 :receipt 99})])]
      (is (= :failed (:status r)))
      (is (has? (:errors r) "`pay` replays otherwise at position 4: given {:seat 5, :paid 60} it gave :paid with {:seat 5, :receipt 99}, but the code now gives :paid with {:seat 5, :receipt 60}")
          (:errors r))
      (is (not (has? (:errors r) "`issue` replays")) "issue gives what it was given, as recorded")))
  (testing "an outcome the code no longer gives"
    (let [[r] (checked ticket [{:trace '[{:step reserve :v {:seat 1 :paid 60}}
                                         {:step reserve :outcome :held :v {:seat 1 :paid 60}}]}])]
      (is (has? (:errors r) "`reserve` replays otherwise at position 2: given {:seat 1, :paid 60} it gave :held with {:seat 1, :paid 60}, but the code now gives :taken with {:seat 1}")
          (:errors r))))
  (testing "a step whose code now throws"
    (let [[r] (checked ticket [{:trace '[{:step reserve :v {:seat 5 :paid 60}}
                                         {:step reserve :outcome :held :v {:seat 5 :paid 60}}
                                         {:step pay :v {:seat 5}}
                                         {:step pay :outcome :short :v {:seat 5}}]}])]
      (is (has? (:errors r) "`pay` replays otherwise at position 4") (:errors r))
      (is (has? (:errors r) "the code now throws") (:errors r)))))

(deftest a-step-with-effects-is-not-replayed
  (let [t (run/trace-of (writ.spec-demo.ticket-stall/sell {:seat 3}))
        [r] (checked 'writ.spec-demo.ticket-stall-spec [t])]
    (is (= :ok (:status r)) (:errors r))
    (is (not (has? (:unchecked r) "`price`")) "price is pure, and replays")
    (is (has? (:unchecked r) "the replay of `stamp` is not checked at position 4: `stamp` does :time") (:unchecked r))
    (is (has? (:unchecked r) "the replay of `tax` is not checked at position 6: `tax` reads writ.run/*resources*") (:unchecked r))
    (is (has? (:unchecked r) "the replay of `count` is not checked at position 8: `count`, done by `tally`, does :state (tally -> swap!)") (:unchecked r)))
  (testing "a digested run replays nothing"
    (let [t (run/trace-of (run/run 'writ.spec-demo.ticket-graph nil {:seat 5 :paid 60} {:digest hash}))
          [r] (checked ticket [t])]
      (is (has? (:unchecked r) "the replay of `pay` is not checked at position 4: the run keeps its values digested") (:unchecked r))))
  (testing "a step entered with no value"
    (let [[r] (checked ticket [{:trace '[{:step reserve} {:step reserve :outcome :taken :v {:seat 1}} {:out :refused}]}])]
      (is (has? (:unchecked r) "the replay of `reserve` is not checked at position 2: the run keeps no value entering reserve") (:unchecked r)))))

(deftest what-ends-a-run-has-its-outcomes-shape
  (let [[r] (checked ticket [(ticket-run {:seat 5 :receipt 60} {:seat 5 :receipt "60"})])]
    (is (= :failed (:status r)))
    (is (has? (:errors r) "breaks `ticket-graph:issue:issued:out` at position 6") (:errors r))
    (is (has? (:errors r) "so it must have the shape the spec's :out gives :booked") (:errors r)))
  (testing "a join's edge to an outcome of the spec"
    (let [[r] (checked 'writ.spec-demo.profile-page-spec
                       [{:trace '[{:step start :v {:user-id 3}} {:step start :outcome :ok :v {:user-id 3}}
                                  {:par [[{:step fetch-user :v {:user-id 3}} {:step fetch-user :outcome :error :v {:error "none"}}]
                                         [{:step fetch-orders :v {:user-id 3}} {:step fetch-orders :outcome :ok :v []}]]}
                                  {:step fetch-user&fetch-orders :outcome :error :v {:error "none"}}
                                  {:out :failed :v {:error "none"}}]}])]
      (is (has? (:errors r) "breaks `profile-page:fetch-user&fetch-orders:error:out` at position 4") (:errors r)))))

(deftest values-pass-along-the-edges-as-they-are
  (let [[r] (checked ticket [(assoc-in (ticket-run {:seat 5 :receipt 60} {:seat 5 :receipt 60})
                                       [:trace 4 :v] {:seat 5 :receipt 70})])]
    (is (= :failed (:status r)))
    (is (has? (:errors r) "passes values on otherwise at position 5: the run gives `issue` {:seat 5, :receipt 70}, but the step before passed on {:seat 5, :receipt 60}")
        (:errors r)))
  (testing "the first step is given the run's input"
    (let [[r] (checked ticket [(assoc (ticket-run {:seat 5 :receipt 60} {:seat 5 :receipt 60}) :in {:seat 6 :paid 60})])]
      (is (has? (:errors r) "passes values on otherwise at position 1: the run gives `reserve` {:seat 5, :paid 60}, but its input is {:seat 6, :paid 60}") (:errors r))))
  (testing "the end is what the last step passed on"
    (let [[r] (checked ticket [(assoc-in (ticket-run {:seat 5 :receipt 60} {:seat 5 :receipt 60})
                                         [:trace 6 :v] {:seat 5})])]
      (is (has? (:errors r) "passes values on otherwise at position 7: the run ends in :booked with {:seat 5}, but the step before passed on {:seat 5, :receipt 60}") (:errors r))))
  (testing "each branch of an `all` is given what the step before it passed on"
    (let [[r] (checked 'writ.spec-demo.profile-page-spec
                       [{:trace '[{:step start :v {:user-id 1}} {:step start :outcome :ok :v {:user-id 1}}
                                  {:par [[{:step fetch-user :v {:user-id 1}} {:step fetch-user :outcome :ok :v {:name "Ada"}}]
                                         [{:step fetch-orders :v {:user-id 2}} {:step fetch-orders :outcome :ok :v []}]]}]}])]
      (is (has? (:errors r) "passes values on otherwise at position 3, branch 2, position 1: the run gives `fetch-orders` {:user-id 2}, but the step before passed on {:user-id 1}") (:errors r)))))

(deftest a-step-the-spec-maps-replays-through-its-fns
  (testing "a step done by other fns (`step`)"
    (let [t (run/trace-of (run/run 'writ.spec-demo.ticket-counter nil {:seat 5 :paid 60}))
          [ok bad] (checked 'writ.spec-demo.ticket-counter-spec
                            [t (assoc-in t [:states 3 :value] {:seat 5 :receipt 1})])]
      (is (= :ok (:status ok)) (:errors ok))
      (is (empty? (:unchecked ok)) (:unchecked ok))
      (is (has? (:errors bad) "`charge` replays otherwise at position 4: given {:seat 5, :paid 60} it gave :paid with {:seat 5, :receipt 1}, but the code now gives :paid with {:seat 5, :receipt 60}")
          (:errors bad))))
  (testing "a step that is a state of the :step fn's value"
    (let [t (run/trace-of (run/run 'writ.spec-demo.gate-run nil {:phase :locked :coins 1 :pushes 0}))
          [ok bad] (checked 'writ.spec-demo.gate-run-spec
                            [t (assoc-in t [:states 1 :value] {:phase :unlocked :coins 7 :pushes 0})])]
      (is (= :ok (:status ok)) (:errors ok))
      (is (empty? (:unchecked ok)) (:unchecked ok))
      (is (has? (:errors bad) "`locked` replays otherwise at position 2: given {:phase :locked, :coins 1, :pushes 0} it gave :coin with {:phase :unlocked, :coins 7, :pushes 0}, but the code now gives :coin with {:phase :unlocked, :coins 0, :pushes 0}")
          (:errors bad)))))

(def ^:private n (atom 0))

(defn- load-spec
  "A spec of a fresh target holding target-forms (with no source, so
  nothing of it is replayed), its header naming the target `T`; its
  name."
  [target-forms & spec-forms]
  (let [i (swap! n inc)
        t (symbol (str "writ.recorded-replay-test.t" i))
        nm (symbol (str "writ.recorded-replay-test.t" i "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~t) ~@target-forms))
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'ensures ~'passes]]))
                 ~@(clojure.walk/postwalk-replace {'T t} spec-forms))))
    nm))

(deftest an-edge-passes-on-what-passes-makes
  (let [t (run/trace-of (run/run 'writ.spec-demo.ticket-fee nil {:seat 5 :paid 30}))]
    (testing "writ.run keeps the step's own value beside what its edge passes on"
      (is (= {:kind :outcome :step 'reserve :outcome :held :value {:seat 5 :paid 30 :fee 5} :own {:seat 5 :paid 30}}
             (get-in t [:states 1]))))
    (let [[ok bad] (checked 'writ.spec-demo.ticket-fee-spec
                            [t (-> t (assoc-in [:states 1 :value] {:seat 5 :paid 30 :fee 9})
                                   (assoc-in [:states 2 :value] {:seat 5 :paid 30 :fee 9}))])]
      (is (= :ok (:status ok)) (:errors ok))
      (is (empty? (:unchecked ok)) (:unchecked ok))
      (is (has? (:errors bad) "passes values on otherwise at position 2: reserve's :held edge passes on {:seat 5, :paid 30, :fee 9}, but `passes` makes {:seat 5, :paid 30, :fee 5} of its value {:seat 5, :paid 30}")
          (:errors bad))
      (is (has? (:errors bad) "`reserve` replays otherwise at position 2") (:errors bad))))
  (testing "a run that keeps only what the edge passes on is replayed through `passes`"
    (let [t (run/trace-of (run/run 'writ.spec-demo.ticket-fee nil {:seat 5 :paid 30}))
          [r] (checked 'writ.spec-demo.ticket-fee-spec [(update-in t [:states 1] dissoc :own)])]
      (is (= :ok (:status r)) (:errors r))))
  (testing "a law of the step's own value, where the run keeps only what the edge passes on"
    (let [s (load-spec '[(defn a [x] [:ok x])]
                       '(spec T {:in {:x Int} :out {:fin Any}})
                       '(graph a {:ok :fin})
                       '(ensures a (fn [s s'] (= s s')))
                       '(passes a {:ok (fn [v] (inc v))}))
          [kept only] (checked s [{:trace '[{:step a :v 1} {:step a :outcome :ok :v 2 :own 1} {:out :fin :v 2}]}
                                  {:trace '[{:step a :v 1} {:step a :outcome :ok :v 2} {:out :fin :v 2}]}])]
      (is (= :ok (:status kept)) (:errors kept))
      (is (not (has? (:unchecked kept) ":ensures")) (:unchecked kept))
      (is (has? (:unchecked only) ":a:ensures` is not checked at position 2: the run keeps only what a's :ok edge passes on (`passes`), not a's own value")
          (:unchecked only)))))

(deftest the-check-replays-recorded-runs
  (let [r (spec/check ticket {:seed 42})]
    (is (:ok r) (:message r))
    (is (every? #(empty? (:unchecked %)) (:recorded r)) (mapv :unchecked (:recorded r)))))
