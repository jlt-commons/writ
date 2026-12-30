(ns writ.behaviour-env-test
  "Events from outside a behaviour spec (`on`): the forms and their static
  errors, writ.run's :env, recorded runs that hold events, and the
  checked laws, a pattern searched over every state a run reaches, and
  deadlock.  The conformance cases come from quint's own tests and
  fixtures (Apache-2.0, Copyright 2022 Informal Systems): two_phase_commit
  ok and bug, tictactoe ok and violation, lock and oneOf_empty_test."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk]
            [writ.run :as run]
            [writ.spec :as spec]
            [writ.spec.behaviour-env :as benv]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.check-scope :as scope]
            [writ.spec.env-run :as env-run]
            [writ.spec.laws :as laws]
            [writ.spec.recorded :as recorded]
            [writ.spec.state-search :as ss]
            [writ.spec.surface :refer [registry]]
            [writ.trace :as trace]
            [writ.spec-demo.beacon-spec]
            [writ.spec-demo.courier-spec]
            [writ.spec-demo.ticker-forever-spec]
            [writ.spec-demo.lock-spec]
            [writ.spec-demo.lock-few-spec]
            [writ.spec-demo.semaphore-spec]
            [writ.spec-demo.ballot-spec]
            [writ.spec-demo.ballot-inv-spec]
            [writ.spec-demo.ballot-keys-inv-spec]
            [writ.spec-demo.lock-inv-spec]
            [writ.spec-demo.semaphore-inv-spec]
            [writ.spec-demo.semaphore-mutex-inv-spec]
            [writ.spec-demo.ticker-spec]
            [writ.spec-demo.tictactoe-spec]
            [writ.spec-demo.tictactoe-x-spec]
            [writ.spec-demo.two-phase-spec]
            [writ.spec-demo.two-phase-bug-spec]))

(def ^:private n (atom 0))

(defn- load-spec
  "A fresh target namespace holding target-forms and a spec of it holding
  spec-forms, whose header names the target `T`; the spec's name."
  [target-forms & spec-forms]
  (let [i (swap! n inc)
        t (symbol (str "writ.behaviour-env-test.t" i))
        nm (symbol (str "writ.behaviour-env-test.t" i "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~t) ~@target-forms))
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'on ~'always ~'never]]))
                 ~@(clojure.walk/postwalk-replace {'T t} spec-forms))))
    nm))

(defn- errors-of [spec-ns]
  ;; the target loaded here: a shard of this namespace may run no test that loads it first
  (let [e (get @registry spec-ns)
        _ (require (:target e))]
    (bgraph/graph-errors e (set (keys (ns-interns (:target e)))))))

(defn- has? [msgs s] (some #(str/includes? % s) msgs))

(defn- search [spec-ns x pattern]
  (let [e (get @registry spec-ns)
        p (some (fn [[nm p]] (when (= pattern nm) p)) (bgraph/pattern-names e))]
    (brun/env-search (str spec-ns) x 20 p {})))

;; --- the forms -----------------------------------------------------------------------------

(deftest an-on-names-its-steps-and-events
  (let [e (get @registry 'writ.spec-demo.courier-spec)]
    (is (empty? (errors-of 'writ.spec-demo.courier-spec)))
    (is (= 2 (count (:behaviour-ons e))))))

(deftest static-errors-of-on
  (testing "an `on` naming no step"
    (let [s (load-spec '[(defn a [x] [:ok x])]
                       '(spec T "t" {:in {:n Int} :out {:done {:n Int}}})
                       '(graph a {:ok :done})
                       '(on nowhere {:poke :done}))]
      (is (has? (errors-of s) "nowhere") (errors-of s))))
  (testing "an event at a wait step with its own :to"
    (let [s (load-spec '[(defn a [x] [:ok x])]
                       '(spec T "t" {:in {:n Int} :out {:done {:n Int}}})
                       '(graph a {:ok w} w {:poke :done})
                       '(on w {:poke {:to :done}}))]
      (is (seq (errors-of s)))))
  (testing "an event named twice at a step"
    (let [s (load-spec '[(defn a [x] [:ok x])]
                       '(spec T "t" {:in {:n Int} :out {:done {:n Int}}})
                       '(graph a {:ok :done})
                       '(on a {:poke :done})
                       '(on a {:poke :done}))]
      (is (has? (errors-of s) ":poke") (errors-of s)))))

(deftest a-with-must-draw-from-a-set
  ;; quint's NondetChecker: nondet's value must be a oneOf over a set (QNT204)
  (let [s (load-spec '[(defn a [x] [:ok x])]
                     '(spec T "t" {:in {:n Int} :out {:done {:n Int}}})
                     '(graph a {:ok :done})
                     '(on a {:with {k 5}} {:poke :done}))]
    (is (has? (benv/set-errors s (get @registry s)) "draws from a set")))
  (testing "a fn named where a set goes is refused when the spec is read, not called as
            one of the state and the parameters"
    (let [s (load-spec '[(defn a [x] [:ok x])]
                       '(spec T "t" {:in {:n Int} :out {:done {:n Int}}})
                       '(graph a {:ok :done})
                       '(on a {:with {k identity}} {:poke :done}))]
      (is (has? (benv/set-errors s (get @registry s)) "identity is a fn")))))

;; --- writ.run -----------------------------------------------------------------------------

(deftest writ-run-takes-events-from-its-env
  (let [r (run/run 'writ.spec-demo.courier {} {:items 3}
                   {:env (fn [{:keys [step]}] (when (= step 'await) [:collected {:courier :van}]))})]
    (is (= [:delivered {:items 3 :courier :van :shipped true}] r))
    (is (= {:courier :van} (:with (first (filter :env (:states (run/trace-of r))))))
        (pr-str (run/trace-of r))))
  (testing "a wait step with no :env stops the run"
    (is (thrown-with-msg? Exception #"waits for an event" (run/run 'writ.spec-demo.courier {} {:items 3}))))
  (testing "an event whose guard does not hold"
    (is (thrown-with-msg? Exception #"guard does not hold"
                          (run/run 'writ.spec-demo.courier {} {:items 3}
                                   {:env (fn [{:keys [step]}] (when (= step 'await) :lost))}))))
  (testing "a parameter not drawn from its set"
    (is (thrown-with-msg? Exception #"not drawn from its set"
                          (run/run 'writ.spec-demo.courier {} {:items 3}
                                   {:env (fn [{:keys [step]}] (when (= step 'await) [:collected {:courier :bike}]))}))))
  (testing "an event at a step with code takes the place of its code"
    (is (= [:cancelled {:items 3}]
           (run/run 'writ.spec-demo.courier {} {:items 3} {:env (fn [{:keys [step]}] (when (= step 'pack) :cancel))}))))
  (testing ":simulate picks as quint's simulator does, and a seed replays it"
    (let [go #(run/run 'writ.spec-demo.courier {} {:items 30} {:env :simulate :seed %})]
      (is (= (go 7) (go 7)))
      (is (contains? #{:delivered :refused :cancelled} (first (go 7)))))))

;; --- recorded runs --------------------------------------------------------------------------

(defn- checked [spec-ns runs]
  (recorded/check-runs (assoc (get @registry spec-ns) :writ.spec/ns spec-ns) runs))

(deftest a-recorded-run-with-events-is-checked-against-on
  (let [s 'writ.spec-demo.courier-spec
        good (run/trace-of (run/run 'writ.spec-demo.courier {} {:items 3}
                                    {:env (fn [{:keys [step]}] (when (= step 'await) [:collected {:courier :van}]))}))]
    (is (= [:ok] (map :status (checked s [good]))) (pr-str (checked s [good])))
    (let [run {:run 'writ.spec-demo.courier :in {:items 3}
               :trace [{:step 'pack :v {:items 3}} {:step 'pack :outcome :packed :v {:items 3}}
                       {:step 'await :v {:items 3}}
                       {:step 'await :outcome :collected :env true :with {:courier :van} :v {:items 3 :courier :post}}
                       {:step 'ship :v {:items 3 :courier :post}}
                       {:step 'ship :outcome :shipped :v {:items 3 :courier :post :shipped true}}
                       {:out :delivered :v {:items 3 :courier :post :shipped true}}]}]
      (testing "what an event passes on is what its :by makes"
        (is (has? (:errors (first (checked s [run]))) "the spec's `on` makes")))
      (testing "a parameter not drawn from its set"
        (is (has? (:errors (first (checked s [(assoc-in run [:trace 3 :with] {:courier :bike})]))) "not drawn")))
      (testing "a wait step that gives an outcome of its own"
        (is (has? (:errors (first (checked s [(update-in run [:trace 3] dissoc :env)]))) "wait step")))
      (testing "an event no `on` has"
        (is (has? (:errors (first (checked s [(assoc-in run [:trace 3 :outcome] :stolen)]))) "stolen"))))))

;; --- the checks ---------------------------------------------------------------------------

(deftest quint-lock-holds-and-a-weaker-lock-fails
  ;; quint testFixture/veil/lock.qnt: mutual exclusion holds
  (let [x (:in (get @registry 'writ.spec-demo.lock-spec))
        x {:stage {:a {:at :idle, :visits 0}, :b {:at :idle, :visits 0}, :c {:at :idle, :visits 0}}
           :lock :free, :entries 0}]
    (is (not= :violated (:verdict (search 'writ.spec-demo.lock-spec x "lock#always"))))
    (is (= :violated (:verdict (search 'writ.spec-demo.lock-few-spec x "lock#always"))))
    ;; lock#always's search takes about 20 s here and passed its 120 s wall-clock stop on a
    ;; loaded CI runner, leaving the law inconclusive (writ-c7d.138); its heartbeats still
    ;; bound it
    (let [r (spec/check 'writ.spec-demo.lock-spec {:adequacy false :search {:timeout-ms 900000}})]
      (is (:ok r) (:message r)))
    (is (not (:ok (spec/check 'writ.spec-demo.lock-few-spec {:adequacy false}))))))

(deftest quint-two-phase-commit
  ;; two_phase_commit_ok.out: 288 states, no violation; _bug.out: consistencyInv broken
  (let [x (second (#'writ.spec-demo.two-phase/init {}))
        ok (brun/env-search "writ.spec-demo.two-phase-spec" x 20
                            (some (fn [[nm p]] (when (= "two-phase#always" nm) p))
                                  (bgraph/pattern-names (get @registry 'writ.spec-demo.two-phase-spec))) {})
        bug (brun/env-search "writ.spec-demo.two-phase-bug-spec" x 20
                             (some (fn [[nm p]] (when (= "two-phase#always" nm) p))
                                   (bgraph/pattern-names (get @registry 'writ.spec-demo.two-phase-bug-spec))) {})]
    ;; the 288 states Veil counts, and the one before init runs
    (is (= [:holds 289] [(:verdict ok) (:states ok)]))
    (is (= :violated (:verdict bug)))))

(deftest quint-tictactoe
  ;; simulator_tests.rs tictactoe_ok (inv = OHasNotWon holds) and
  ;; tictactoe_violation (XHasNotWon is broken)
  (let [x {:board (into {} (for [r (range 1 4) c (range 1 4)] [[r c] :empty])) :next :x}]
    (is (= :holds (:verdict (search 'writ.spec-demo.tictactoe-spec x "tictactoe#always"))))
    (is (= :violated (:verdict (search 'writ.spec-demo.tictactoe-x-spec x "tictactoe#always"))))))

(deftest deadlock-is-reported
  (is (= :violated (:verdict (brun/env-search "writ.spec-demo.ticker-spec" {} 20 nil {}))))
  (is (= 'wait (:deadlock (brun/env-search "writ.spec-demo.ticker-spec" {} 20 nil {}))))
  (let [r (spec/check 'writ.spec-demo.ticker-spec {:adequacy false})]
    (is (not (:ok r)))
    (is (str/includes? (:message r) "ticker#deadlock") (:message r))
    (is (str/includes? (:message r) "deadlocked at `wait`") (:message r))))

(deftest a-search-its-budget-cut-short-is-open-and-not-kept
  ;; depth 23, which no other test searches with, so no search is kept from before
  (let [r (ss/with-budget {:max-heartbeats 1} #(brun/env-search "writ.spec-demo.ticker-spec" {} 23 nil {}))]
    (is (= :open (:verdict r)))
    (is (= :heartbeats (:limit r))))
  (testing "the next search of the same input has a budget of its own: the open one was not kept"
    (is (= 'wait (:deadlock (brun/env-search "writ.spec-demo.ticker-spec" {} 23 nil {}))))))

(deftest one-of-an-empty-set-is-a-disabled-event
  ;; quint evaluator/fixtures/oneOf_empty_test.qnt, simulator_tests.rs
  ;; one_of_empty_set_ok: oneOf on an empty set is false, not an error; at
  ;; x = 0 the only action draws from Set(), so nothing is enabled, which
  ;; quint's simulator reports as no violation and writ as a deadlock
  (let [s (load-spec '[(defn init [_] [:ok {:n 0}])]
                     '(spec T "t" {:in {:n Int} :out {}})
                     '(graph init {:ok w} w {:step w})
                     '(on w {:step {:with {v #{}} :by (fn [x {:keys [v]}] {:n v})}})
                     '(always (fn [x] true)))]
    (is (= :holds (:verdict (search s {:n 0} (str (bgraph/graph-name (get @registry s)) "#always")))))
    (is (:deadlock (brun/env-search (str s) {:n 0} 20 nil {})))))

(deftest plan-and-mermaid-show-the-environment
  (let [m (spec/mermaid 'writ.spec-demo.courier-spec)
        p (spec/plan 'writ.spec-demo.courier-spec)]
    (is (str/includes? m "state \"await (waits)\" as await"))
    (is (str/includes? m "await --> ship : collected (event)"))
    (is (str/includes? m "pack --> out_cancelled : cancel (event)"))
    (is (str/includes? p "a wait step: no code, every outcome an event from outside"))
    (is (str/includes? p "courier#deadlock"))))

(deftest quint-semaphore
  ;; Veil's semaphore.qnt: mutex and freeWhenEmpty hold
  (let [e (get @registry 'writ.spec-demo.semaphore-spec)]
    (doseq [[nm p] (bgraph/pattern-names e)]
      (is (= :holds (:verdict (brun/env-search "writ.spec-demo.semaphore-spec" {} 20 p {}))) nm))
    (is (:ok (spec/check 'writ.spec-demo.semaphore-spec {:adequacy false})))))

(deftest quint-ballot
  ;; Veil's ballot.qnt: a :with drawn from the keys of a map in the state;
  ;; counted holds (integration-tests/veil.md). Every participant votes,
  ;; then nothing is enabled: writ reports that as a deadlock.
  (let [e (get @registry 'writ.spec-demo.ballot-spec)
        [[_ p]] (bgraph/pattern-names e)
        r (brun/env-search "writ.spec-demo.ballot-spec" {} 20 p {})]
    (is (= :holds (:verdict r)))
    (is (= 'system (:deadlock (brun/env-search "writ.spec-demo.ballot-spec" {} 20 nil {}))))))

;; quint test/effects/NondetChecker.test.ts, in writ's terms: a nondet is
;; an `on`'s :with, so its value is always drawn from a set (no oneOf
;; outside a nondet, QNT203, and no top-level nondet, QNT206, can be
;; written), and an event's scope is its guard (QNT205 has no analog: a
;; guard is any fn, read for truth)

(deftest nondet-checker-no-problems
  ;; 'returns empty map for effects with no problems'
  (let [s (load-spec '[(defn a [x] [:ok x])]
                     '(spec T "t" {:in {:n Int} :out {:done {:n Int}}})
                     '(graph a {:ok :done})
                     '(on a {:poke {:with {bar #{1 2}} :to :done :by (fn [x {:keys [bar]}] (assoc x :n bar))}}))]
    (is (empty? (benv/set-errors s (get @registry s))))))

(deftest nondet-checker-outermost-is-a-set
  ;; 'finds an error when oneOf is not the outermost expression' (QNT204):
  ;; Set(1,2).oneOf() + 1
  (let [s (load-spec '[(defn a [x] [:ok x])]
                     '(spec T "t" {:in {:n Int} :out {:done {:n Int}}})
                     '(graph a {:ok :done})
                     '(on a {:poke {:with {bar (+ (count #{1 2}) 1)} :to :done}}))]
    (is (has? (benv/set-errors s (get @registry s)) "draws from a set"))))

(deftest nondet-checker-survives-what-it-cannot-read
  ;; 'can survive missing types and lookup table entries': a set naming
  ;; nothing is an error, not a crash
  (let [s (load-spec '[(defn a [x] [:ok x])]
                     '(spec T "t" {:in {:n Int} :out {:done {:n Int}}})
                     '(graph a {:ok :done})
                     '(on a {:poke {:with {bar no-such-set} :to :done}}))]
    (is (seq (benv/set-errors s (get @registry s))))))

;; --- events as transitions of inductive invariants ------------------------------------------

(defn- invariants-of [spec-ns]
  (into {} (for [i (:invariants (spec/check spec-ns {:adequacy false}))] [(:invariant i) i])))

(defn- obligation-laws [inv] (set (map (comp str :law) (:obligations inv))))

(deftest events-are-transitions-of-an-invariant
  ;; Veil's semaphore: mutex and freeWhenEmpty, each by the other
  (let [is (invariants-of 'writ.spec-demo.semaphore-inv-spec)]
    (is (= :proved (get-in is ['mutex :verdict])) (pr-str (get is 'mutex)))
    (is (= :proved (get-in is ['free-when-empty :verdict])))
    (is (contains? (obligation-laws (get is 'mutex)) "semaphore#invariant:mutex:system:enter"))
    (is (contains? (obligation-laws (get is 'mutex)) "semaphore#invariant:mutex:system:leave")))
  ;; mutex alone is not inductive: entering from a state with one in and the lock free
  (let [inv (get (invariants-of 'writ.spec-demo.semaphore-mutex-inv-spec) 'mutex)]
    (is (= :not-inductive (:verdict inv)))
    (is (some #(and (:cti? %) (= "semaphore#invariant:mutex:system:enter" (str (:law %)))) (:obligations inv)))))

(deftest quint-lock-safe-is-inductive
  (let [inv (get (invariants-of 'writ.spec-demo.lock-inv-spec) 'safe)]
    (is (= :proved (:verdict inv)) (pr-str inv))
    (is (= #{"lock#invariant:safe:start:ready" "lock#invariant:safe:system:request"
             "lock#invariant:safe:system:enter" "lock#invariant:safe:system:leave"}
           (obligation-laws inv)))))

(deftest quint-ballot-by-induction
  ;; counted alone breaks at a key that is no participant; with the keys
  ;; the participants it is inductive
  (is (= :not-inductive (get-in (invariants-of 'writ.spec-demo.ballot-inv-spec) ['counted :verdict])))
  (let [is (invariants-of 'writ.spec-demo.ballot-keys-inv-spec)]
    (is (= :proved (get-in is ['counted :verdict])))
    (is (= :proved (get-in is ['keys-ok :verdict])))))

(deftest quint-ballot-keys-inv-is-kernel-checked
  ;; the votes map is a (Map (Or lits) Bool) case per literal key, and the vote step's
  ;; obligations close by reduction split at the stuck Int tests (clj-model.split)
  (let [r (spec/check 'writ.spec-demo.ballot-keys-inv-spec {:seed 42 :adequacy false :cache false :kernel true})
        is (into {} (map (juxt :invariant identity)) (:invariants r))]
    (doseq [i '[keys-ok counted]]
      (is (= :proved (get-in is [i :verdict])) (pr-str (get is i)))
      (is (= :kernel-checked (get-in is [i :kernel :status])) (pr-str (get is i))))
    (doseq [l (:laws r) :when (str/includes? (str (:law l)) "#invariant:")
            :when (str/includes? (str (:law l)) ":system:vote")]
      (is (= :kernel-checked (get-in l [:kernel :status])) (str (:law l))))))

(deftest sampled-runs-spend-the-law's-budget
  ;; writ-c7d.99: past a search it could not finish, a law samples runs instead, and those
  ;; spend heartbeats too, from a budget of their own the size of the searches'.  A run cut
  ;; short by it is no pass: the law is inconclusive, and says why
  (let [s 'writ.spec-demo.ticker-forever-spec
        nd? #(ss/with-budget {:max-heartbeats %} (fn [] (brun/no-deadlock? (str s) {} 100 {})))]
    (testing "the budget runs out in the sampled runs: no verdict, the run cut off"
      (let [ex (try (nd? 300) nil (catch clojure.lang.ExceptionInfo e e))]
        (is (some? ex))
        (is (:writ/cut-off (ex-data ex)))
        (is (re-find #"sampled runs" (str (ex-message ex))) (ex-message ex))
        (is (re-find #"heartbeats ran out" (str (ex-message ex))) (ex-message ex))))
    (testing "with budget enough, they run"
      (is (true? (nd? 1000000))))
    (testing "in a check, the law is inconclusive"
      (let [r (spec/check s {:adequacy false :cache false :search {:max-heartbeats 300}})
            l (first (filter #(str/ends-with? (str (:law %)) "#deadlock") (:laws r)))]
        (is (= :inconclusive (:status l)) (pr-str (select-keys l [:law :status :why])))
        (is (re-find #"sampled runs" (str (:why l))) (pr-str (:why l)))))))

(deftest a-check-compiles-the-spec's-forms-as-they-are-now
  ;; a :with set computed from a var is a value: a check after the var changes (its
  ;; namespace reloaded) draws from the new one, not one compiled by an earlier check
  (let [ns-sym 'writ.behaviour-env-test.compiled
        form '(set (keys sets))]
    (binding [*ns* (create-ns ns-sym)]
      (eval '(clojure.core/refer-clojure))
      (eval '(def sets {:a 1})))
    (is (= #{:a} (scope/within (env-run/eval-in ns-sym form))))
    (binding [*ns* (the-ns ns-sym)] (eval '(def sets {:b 2})))
    (is (= #{:b} (scope/within (env-run/eval-in ns-sym form))))))

(def ^:private sampled
  "The runs a law's trials sampled (sampled-run), in order."
  (atom []))

(defn sampled-run
  "Sample tictactoe's runs, and keep them; true."
  [_]
  (let [nm 'writ.spec-demo.tictactoe-spec
        empty-board {:board (into {} (for [r [1 2 3], c [1 2 3]] [[r c] :empty])) :next :x}]
    (swap! sampled into (map :trace (brun/walks (brun/machine-of nm (get @registry nm) #{}) empty-board 6)))
    true))

(defn- sampled-by
  "[runs result] of a law whose trials each sample tictactoe's runs, tried with seed."
  [seed]
  (reset! sampled [])
  (let [r (laws/test-law {:ev (laws/evaluator 'writ.behaviour-env-test) :tenv {}}
                         {:name 'l :prop '(forall [b Bool] (writ.behaviour-env-test/sampled-run b))}
                         {:trials 3 :seed seed :max-size 5})]
    [@sampled r]))

(deftest the-runs-a-law-samples-are-its-seed's
  (let [[runs r] (sampled-by 7)]
    (is (= :tested (:status r)) (pr-str r))
    (is (= (* 3 brun/env-samples) (count runs)))
    (is (< 1 (count (distinct (partition brun/env-samples runs))))
        "one input, sampled again, runs other choices")
    (is (= runs (first (sampled-by 7))) "whatever ran before it")
    (is (not= runs (first (sampled-by 8))) "another seed, other runs")))

(deftest the-seed-a-law-reports-replays-its-runs
  (let [[runs r] (sampled-by nil)]
    (is (integer? (:seed r)))
    (is (= runs (first (sampled-by (:seed r)))))))

(deftest a-check-reads-a-named-predicate-as-it-is-now
  ;; `(always ok?)`, ok? redefined between two checks of one process
  (let [ns-sym 'writ.behaviour-env-test.named
        define #(binding [*ns* (create-ns ns-sym)]
                  (eval '(clojure.core/refer-clojure))
                  (eval %))
        ok? #(scope/within ((brun/pred-fn ns-sym 'ok?) 1))]
    (define '(def ok? (fn [x] (= 1 x))))
    (is (true? (ok?)))
    (define '(def ok? (fn [x] (= 2 x))))
    (is (false? (ok?)))))

(deftest a-check-searches-the-graph-as-it-is-now
  ;; the spec's `on` read again between two checks of one process, its event now always enabled
  (let [nm 'writ.spec-demo.ticker-spec
        was (get @registry nm)
        deadlock #(scope/within (:deadlock (brun/env-search (str nm) {:n 0} 21 nil {})))]
    (is (= 'wait (deadlock)))
    (try
      (binding [*ns* (the-ns nm)]
        (eval '(on wait {:tick {:when (fn [_] true) :by (fn [x] (update x :n (fn [n] (mod (inc n) 5))))}})))
      (is (nil? (deadlock)))
      (finally (swap! registry assoc nm was)))))

(deftest a-wrong-event-fn-is-judged-by-its-own-runs
  ;; the search kept from the real fn's runs once answered for the stand-ins too
  (let [r (spec/check 'writ.spec-demo.beacon-spec {:cache false :seed 1})
        survivors (mapcat :survivors (:gaps r))]
    (is (= :tested (some #(when (str/ends-with? (str (:law %)) "#deadlock") (:status %)) (:laws r))))
    (is (not-any? #(str/includes? (str %) "the spec rejects") survivors) (pr-str survivors))))
