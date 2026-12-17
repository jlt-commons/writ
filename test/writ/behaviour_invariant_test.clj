(ns writ.behaviour-invariant-test
  "A behaviour spec's `invariant`: proved by induction over the graph's transitions, a
  failing obligation reported with its counterexample to induction, and a run that breaks
  it reported as a real violation.  The Quint lock and semaphore fixtures
  (quint/testFixture/veil) come back with Quint's verdicts."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-induction :as ind]
            [writ.spec-demo.inv-tick-spec]
            [writ.spec-demo.inv-tick-weak-spec]
            [writ.spec-demo.inv-tick-broken-spec]
            [writ.spec-demo.inv-count-spec]
            [writ.spec-demo.profile-page-inv-spec]
            [writ.spec-demo.mirror-inv-spec]
            [writ.spec-demo.mirror-inv-broken-spec]
            [writ.spec-demo.box-office-inv-spec]
            [writ.spec-demo.quint-lock-spec]
            [writ.spec-demo.quint-lock-mutex-spec]
            [writ.spec-demo.quint-semaphore-spec]
            [writ.spec-demo.quint-semaphore-mutex-spec]
            [writ.spec-demo.quint-semaphore-unfinished-spec]
            [writ.spec-demo.quint-semaphore-broken-spec]
            [writ.spec-demo.quint-token-spec]
            [writ.spec-demo.quint-token-alone-spec]
            [writ.spec-demo.inv-route-spec]
            [writ.spec-demo.inv-route-extra-spec]
            [writ.spec-demo.inv-route-vars-spec]
            [writ.spec-demo.pair-split-ind-spec]
            [writ.spec-demo.shared-crossing-spec]))

(def ^:private n (atom 0))

(defn- load-spec
  "A fresh spec namespace holding forms; its name."
  [& forms]
  (let [nm (symbol (str "writ.behaviour-invariant-test.s" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'vars ~'invariant ~'ann]]))
                 ~@forms)))
    nm))

(def ^:private tick-head
  '[(spec writ.spec-demo.inv-tick {:in {:n Int} :out {:done Any, :refused Any} :entry count-down})
    (graph start {:go tick, :bad :refused} tick {:more tick, :stop :done})
    (vars {total Nat})
    (ann tick [{:n Int} -> Any])])

(defn- check [s] (spec/check s {:seed 42 :adequacy false}))

(defn- by-law [r] (into {} (map (juxt :law identity) (:laws r))))

(defn- summary [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(defn- obligation-names [s inv]
  (let [e (get @spec/registry s)
        ctx (assoc (bh/law-ctx e) :spec-ns s)
        obs (ind/obligations ctx (first (filter #(= inv (:name %)) (ind/invariants e))))]
    (set (map str (concat (when (:init obs) [(:name (:init obs))]) (keep (comp :name :law) (:transitions obs)))))))

(deftest the-form
  (testing "outside a behaviour spec, invariant is still retired"
    (is (thrown-with-msg? Exception #"migrating-to-behaviour-graphs"
                          (load-spec '(spec writ.spec-demo.inv-tick)
                                     '(invariant x (fn [s] true))))))
  (testing "a 2-arity pred needs vars"
    (let [r (check (load-spec '(spec writ.spec-demo.inv-count {:in {:n Int} :out {:done Any, :refused Any} :entry count-down})
                              '(graph start {:go tick, :bad :refused} tick {:more tick, :stop :done})
                              '(invariant x (fn [s v] true))))]
      (is (false? (:ok r)))
      (is (re-find #"vars" (:message r)))))
  (testing "an unknown position, a duplicate name, an unknown :by are refused before any law"
    (doseq [[form why] [['(invariant x {nowhere (fn [s] true)}) #"nowhere"]
                        ['(invariant x (fn [s v] true) :by [y]) #"no invariant of the spec"]]]
      (let [r (check (apply load-spec (conj tick-head form)))]
        (is (false? (:ok r)))
        (is (re-find why (:message r)))))
    (let [r (check (apply load-spec (conj tick-head '(invariant x (fn [s v] true)) '(invariant x (fn [s v] true)))))]
      (is (false? (:ok r))))))

(deftest induction
  (testing "one obligation per transition into a position it claims, and the first state"
    (is (= #{"inv-tick#invariant:even-total:init" "inv-tick#invariant:even-total:start:go"
             "inv-tick#invariant:even-total:tick:more"}
           (obligation-names 'writ.spec-demo.inv-tick-spec 'even-total)))
    (is (= #{"inv-tick#invariant:counting:start:go" "inv-tick#invariant:counting:tick:more"}
           (obligation-names 'writ.spec-demo.inv-tick-spec 'counting))))
  (testing "a fork's branches, its join, an any and a nested spec each have theirs"
    (is (= #{"profile-page#invariant:checked:start:ok->fetch-user"
             "profile-page#invariant:checked:start:ok->fetch-orders"
             "profile-page#invariant:checked:fetch-user&fetch-orders:ok"
             "profile-page#invariant:checked:render:ok"}
           (obligation-names 'writ.spec-demo.profile-page-inv-spec 'checked)))
    (is (= #{"mirror#invariant:asked:ask:ok->mirror-a" "mirror#invariant:asked:ask:ok->mirror-b"
             "mirror#invariant:asked:mirror-a:found" "mirror#invariant:asked:mirror-b:found"}
           (obligation-names 'writ.spec-demo.mirror-inv-spec 'asked)))
    (is (contains? (obligation-names 'writ.spec-demo.box-office-inv-spec 'seated)
                   "box-office#invariant:seated:writ.spec-demo.ticket-desk:booked")))
  (testing "inductive invariants pass, strengthened by :by"
    (let [r (check 'writ.spec-demo.inv-tick-spec)]
      (is (:ok r))
      (is (= :tested (:verdict (summary r 'never-three))))
      (is (= '[even-total] (:by (summary r 'never-three))))))
  (doseq [s '[writ.spec-demo.profile-page-inv-spec writ.spec-demo.mirror-inv-spec writ.spec-demo.box-office-inv-spec]]
    (testing (str s " passes through all, any and a nested spec")
      (is (:ok (check s)))))
  (testing "proved obligations make a proved invariant"
    (let [r (spec/check 'writ.spec-demo.inv-count-spec {:seed 42 :adequacy false :kernel true})
          s (summary r 'counting)]
      (is (contains? #{:proved :tested} (:verdict s)))
      (testing "the kernel checks holds% of the composition"
        (is (re-find #"^WritInd\..*\.holds$" (str (get-in s [:kernel :theorem]))))
        (is (every? #{"propext" "Quot.sound" "Classical.choice"} (get-in s [:kernel :axioms])))))))

(deftest not-inductive-vs-violated
  (testing "an invariant true of every run but not inductive fails with a CTI, not a run"
    (let [r (check 'writ.spec-demo.inv-tick-weak-spec)
          f (get (by-law r) 'inv-tick#invariant:never-three:tick:more)]
      (is (false? (:ok r)))
      (is (= :not-inductive (:verdict (summary r 'never-three))))
      (is (= :failed (:status f)))
      (is (= {:source :induction :kind :cti :reachable :unknown}
             (select-keys (:meta (:cti f)) [:source :kind :reachable])))
      (is (re-find #"counterexample to induction" (:message r)))
      (is (= :tested (:status (get (by-law r) 'inv-tick#invariant:never-three))))))
  (testing "an invariant a run breaks fails with the run"
    (let [r (check 'writ.spec-demo.inv-tick-broken-spec)
          f (get (by-law r) 'inv-tick#invariant:small)]
      (is (= :violated (:verdict (summary r 'small))))
      (is (= :failed (:status f)))
      (is (true? (get-in f [:run :meta :reachable])))
      (is (= :violation (get-in f [:run :meta :kind])))
      (is (re-find #"which breaks it" (:message r))))))

(deftest quint-lock
  ;; quint/testFixture/veil/lock_induction.out: mutex alone is disproven at enter, with
  ;; the initializer, request and leave proven; safe is inductive
  (testing "mutex alone is not inductive, and fails only at enter's transition"
    (let [r (check 'writ.spec-demo.quint-lock-mutex-spec)
          laws (by-law r)
          failing (set (for [[l x] laws :when (and (str/includes? (str l) "#invariant:mutex:")
                                                    (= :failed (:status x)))]
                         (str l)))]
      (is (= #{"quint-lock#invariant:mutex:enter:ok"} failing))
      (is (= :tested (:status (get laws 'quint-lock#invariant:mutex:init))))
      (is (= :tested (:status (get laws 'quint-lock#invariant:mutex:request:ok))))
      (is (= :tested (:status (get laws 'quint-lock#invariant:mutex:leave:ok))))
      (testing "with a CTI at enter: one process critical, another waiting, the lock free"
        (let [cti (:cti (get laws 'quint-lock#invariant:mutex:enter:ok))
              st (first (:states cti))]
          (is (= 'enter (:step st)))
          (is (= :free (get st 'lock)))
          (is (some #(= :critical (:at %)) (vals (get st 'stage))))))))
  (testing "safe is inductive"
    (let [r (check 'writ.spec-demo.quint-lock-spec)]
      (is (:ok r))
      (is (= :tested (:verdict (summary r 'safe)))))))

(deftest quint-semaphore
  (testing "semaphore_proofs, semaphore_split_proofs: mutex with freeWhenEmpty, accepted"
    (is (:ok (check 'writ.spec-demo.quint-semaphore-spec))))
  (testing "mutex alone is not inductive: enter fails with a CTI"
    (let [r (check 'writ.spec-demo.quint-semaphore-mutex-spec)]
      (is (false? (:ok r)))
      (is (= :not-inductive (:verdict (summary r 'mutex))))
      (is (:cti (get (by-law r) 'quint-semaphore#invariant:mutex:enter:ok)))))
  (testing "semaphore_unfinished_proofs: a strengthening that does not hold, refused"
    (let [r (check 'writ.spec-demo.quint-semaphore-unfinished-spec)]
      (is (false? (:ok r)))
      (is (= :not-inductive (:verdict (summary r 'mutex))))))
  (testing "semaphore_broken_proofs: strengthened by what the spec does not declare, refused"
    (let [r (check 'writ.spec-demo.quint-semaphore-broken-spec)]
      (is (false? (:ok r)))
      (is (re-find #"no invariant of the spec" (:message r))))))

(deftest quint-token
  ;; token_updr.out: no universal strengthening proves neverStopped; the existential one,
  ;; some node holds the token, does
  (testing "neverStopped alone is not inductive: finish, from a state with no holder"
    (let [r (check 'writ.spec-demo.quint-token-alone-spec)
          cti (:cti (get (by-law r) 'quint-token#invariant:never-stopped:finish:ok))
          st (first (:states cti))]
      (is (= :not-inductive (:verdict (summary r 'never-stopped))))
      (is (= #{} (get st 'holders)))
      (testing "a var false in the counterexample is false in the CTI, not nil"
        (is (false? (get st 'stopped))))))
  (testing "strengthened by an existential, inductive"
    (is (:ok (check 'writ.spec-demo.quint-token-spec)))))

(deftest the-verdict-rests-on-the-routing
  ;; induction over the graph says something of the code only if the code takes the
  ;; graph's transitions and no other, and changes the vars only in its steps
  (testing "obligations and routing laws all proved: proved"
    (let [r (check 'writ.spec-demo.inv-route-spec)
          s (summary r 'positive)]
      (is (every? #(= :proved (:status %)) (:obligations s)))
      (is (some #{'inv-route:bump} (map :law (get-in s [:routing :laws]))))
      (is (= :proved (:verdict s)) (str (:routing s)))
      (testing "a routing law only tested: at most tested"
        (let [e (get @spec/registry 'writ.spec-demo.inv-route-spec)
              rs (mapv #(cond-> (assoc % :status :proved)
                          (= 'inv-route:bump (:law %)) (assoc :status :tested))
                       (:laws r))
              {:keys [summaries]} (ind/results-with 'writ.spec-demo.inv-route-spec e rs {})
              s (first summaries)]
          (is (= :tested (:verdict s)))
          (is (re-find #"inv-route:bump is tested" (str/join (get-in s [:routing :capped]))))))
      (testing "a routing law failed: unproved"
        (let [e (get @spec/registry 'writ.spec-demo.inv-route-spec)
              rs (mapv #(cond-> (assoc % :status :proved)
                          (= 'inv-route:bump (:law %)) (assoc :status :failed))
                       (:laws r))
              {:keys [summaries]} (ind/results-with 'writ.spec-demo.inv-route-spec e rs {})]
          (is (= :unproved (:verdict (first summaries))))))))
  (testing "code that takes a transition the graph lacks fails the check, never proved"
    (let [r (check 'writ.spec-demo.inv-route-extra-spec)]
      (is (false? (:ok r)))
      (is (not-any? #(= :proved (:verdict %)) (:invariants r)))))
  (testing "a driver that updates a var between the steps: unproved, whatever the obligations"
    (let [r (check 'writ.spec-demo.inv-route-vars-spec)
          s (summary r 'even-total)
          e (get @spec/registry 'writ.spec-demo.inv-route-vars-spec)
          proved (mapv #(assoc % :status :proved) (:laws r))]
      (is (= :unproved (:verdict s)))
      (is (re-find #"`go` updates `total` outside the steps" (str/join (:unstated s))))
      (is (= :unproved (:verdict (first (:summaries (ind/results-with 'writ.spec-demo.inv-route-vars-spec e proved {})))))))))

(deftest a-fork-whose-branches-update-the-vars-is-not-read-branch-by-branch
  ;; each transition keeps a-untouched on its own, but left may run before right-again is
  ;; reached: the induction does not state the interleavings, so it is unproved, not proved
  ;; (the fork's target was read wrongly, so such a fork was taken as pure)
  (let [r (spec/check 'writ.spec-demo.pair-split-ind-spec {:seed 1 :adequacy false})
        s (summary r 'a-untouched)]
    (is (= :unproved (:verdict s)) (:text s))
    (is (some #(re-find #"not stated of the interleavings" %) (:unstated s)))))

(deftest a-nested-spec-that-shares-a-var-is-not-taken-to-keep-it
  ;; writ-c7d.12: the light updates the counter the crossing declares, under its own name;
  ;; its interface says nothing of it, so its transition is unstated, not taken as keeping it
  (let [r (spec/check 'writ.spec-demo.shared-crossing-spec {:seed 1 :adequacy false})
        e (get @spec/registry 'writ.spec-demo.shared-crossing-spec)
        ctx (assoc (bh/law-ctx e) :spec-ns 'writ.spec-demo.shared-crossing-spec)
        tr (first (filter #(= :nested (:kind %)) (ind/transitions ctx)))]
    (is (not= :proved (:verdict (summary r 'untouched))))
    (is (re-find #"var `seen` holds a reference this spec's vars hold" (str (ind/why-unstated ctx tr))))))

(deftest a-breach-at-a-branch-shows-the-walk-that-took-it
  ;; writ-c7d.21: an `any`'s walks each show the branch that answered first; a breach at
  ;; mirror-b is shown on the walk where mirror-b answered, not on the first walk
  (let [r (check 'writ.spec-demo.mirror-inv-broken-spec)
        f (get (by-law r) 'mirror#invariant:short-path)]
    (is (= :violated (:verdict (summary r 'short-path))))
    (is (= :failed (:status f)))
    (is (= 'mirror-b (get-in f [:run :meta :breaks :at])))
    (is (= [:served {:body "from b"}] (get-in f [:run :meta :end])) (pr-str (:run f)))))
