(ns writ.behaviour-routing-test
  "Where a behaviour spec's graph is routed in the code, the transitions
  the code makes, and the check that they are the graph's edges."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-run :as brun]))

(def ^:private n (atom 0))

(defn- load-spec
  "A fresh spec namespace holding forms; its name."
  [& forms]
  (let [nm (symbol (str "writ.behaviour-routing-test.s" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'outcomes]]))
                 ~@forms)))
    nm))

(defn- load-error [& forms]
  (try (apply load-spec forms) nil (catch Throwable e (ex-message e))))

(defn- entry [spec-ns] (require spec-ns) (get @spec/registry spec-ns))

(defn- static-error [spec-ns]
  (let [r (spec/check spec-ns {:seed 42 :adequacy false :prove false :trials 5})]
    (when-not (:ok (:static r)) (:error (:static r)))))

(defn- edges
  "The edges of the transitions routing found, as [from outcome to]."
  [spec-ns]
  (set (map (juxt :from :outcome :to) (:transitions (bh/routing (entry spec-ns))))))

(def ^:private ticket-edges
  '#{[:start nil reserve] [reserve :held pay] [reserve :taken :refused]
     [pay :paid issue] [pay :short :refused] [issue :issued :booked]})

;; --- where the routing is ---------------------------------------------------------

(deftest the-routing-is-found
  (testing "a driver the spec names by :entry"
    (is (= '{:kind :driver :fn sell}
           (select-keys (bh/routing (entry 'writ.spec-demo.ticket-desk-spec)) [:kind :fn]))))
  (testing "a driver named run, handle, or for the graph"
    (is (= '{:kind :driver :fn run}
           (select-keys (bh/routing (entry 'writ.spec-demo.ticket-loop-spec)) [:kind :fn])))
    (is (= '{:kind :driver :fn handle}
           (select-keys (bh/routing (entry 'writ.spec-demo.ticket-detour-spec)) [:kind :fn])))
    (is (= '{:kind :driver :fn ticket-gap}
           (select-keys (bh/routing (entry 'writ.spec-demo.ticket-gap-spec)) [:kind :fn]))))
  (testing "steps that call each other"
    (is (= :steps (:kind (bh/routing (entry 'writ.spec-demo.ticket-chain-spec))))))
  (testing "code that does not route: nothing to check"
    (is (= :none (:kind (bh/routing (entry 'writ.spec-demo.onboarding-spec)))))))

(deftest entry-names-a-fn
  (is (re-find #":entry names the fn that routes the graph, a symbol, had \"sell\""
               (load-error '(spec writ.spec-demo.ticket-desk {:in {:seat Int} :out {:booked Any} :entry "sell"}))))
  (is (re-find #"`:entry nope`: `writ.spec-demo.ticket-desk` defines no fn `nope`"
               (static-error (load-spec '(spec writ.spec-demo.ticket-desk
                                           {:in {:seat Int, :paid Int} :out {:booked Any :refused Any} :entry nope})
                                        '(graph reserve {:held pay, :taken :refused}
                                                pay     {:paid issue, :short :refused}
                                                issue   {:issued :booked})
                                        '(outcomes pay {:paid (fn [r] (contains? r :receipt))
                                                        :short (fn [r] (contains? r :owed))}))))))

;; --- the transitions --------------------------------------------------------------

(deftest a-driver-with-case-on-the-tag-routes-the-graph
  (testing "every edge, and the routes its test of pay's result leaves to laws"
    (is (= (into ticket-edges '#{[pay :short issue] [pay :paid :refused]})
           (edges 'writ.spec-demo.ticket-desk-spec))))
  (is (nil? (static-error 'writ.spec-demo.ticket-desk-spec))))

(deftest a-loop-routes-the-graph
  (is (= ticket-edges (edges 'writ.spec-demo.ticket-loop-spec)))
  (is (nil? (static-error 'writ.spec-demo.ticket-loop-spec))))

(deftest steps-that-call-each-other-route-the-graph
  (testing "a call is an edge, and so is a tagged return"
    (is (= (disj ticket-edges '[:start nil reserve]) (edges 'writ.spec-demo.ticket-chain-spec))))
  (is (nil? (static-error 'writ.spec-demo.ticket-chain-spec))))

(deftest a-path-that-may-hide-a-step-call-is-open
  (testing "steps: a call in a form too large to spell, and one past the rounds of a loop writ follows"
    (let [{:keys [kind open]} (bh/routing (entry 'writ.spec-demo.ticket-bulk-spec))]
      (is (= :steps kind))
      (is (= '{reserve "it holds a value too large to read"
               pay "the loop went round 32 times on one path"}
             (into {} (map (juxt :by :why)) open)))))
  (testing "a driver whose last call is too large to spell"
    (let [s (load-spec '(spec writ.spec-demo.ticket-bulk
                          {:in {:seat Int, :paid Int} :out {:booked Any, :refused Any} :entry sell})
                       '(graph reserve {:held pay, :taken :refused}
                               pay     {:paid issue, :short :refused}
                               issue   {:issued :booked}))]
      (is (some #{"it holds a value too large to read"} (map :why (:open (bh/routing (entry s))))))))
  (testing "steps read to their end leave nothing open"
    (is (empty? (:open (bh/routing (entry 'writ.spec-demo.ticket-chain-spec)))))))

(deftest a-route-the-graph-lacks-is-a-static-error
  (let [err (static-error 'writ.spec-demo.ticket-detour-spec)]
    (is (str/includes? err "`handle` sends reserve's :taken to `pay`, but the graph sends it to :refused: [:booked")
        err)
    (is (str/includes? err "the graph sends reserve's :taken to :refused, but no path of `handle` does")
        err)))

(deftest an-edge-the-code-misses-is-a-static-error
  (let [err (static-error 'writ.spec-demo.ticket-gap-spec)]
    (is (= "the graph sends reserve's :taken to :refused, but no path of `ticket-gap` does" err))))

(deftest a-route-decided-by-data-is-left-to-a-law
  (let [r (bh/routing (entry 'writ.spec-demo.ticket-desk-spec))
        open (:laws r)]
    (testing "sell tests (:receipt p), not pay's predicates: whether that is the graph's routing is a law"
      (is (= '#{[pay :short issue] [pay :paid :refused]}
             (set (map (juxt :from :outcome :to) open))))
      (is (= '[(not (:receipt r))] (:when (first (filter #(= :refused (:to %)) open))))))))

;; --- the laws over what reaches each step -------------------------------------------

(defn- law-of [spec-ns nm]
  (first (filter #(= nm (:name %)) (bh/behaviour-laws spec-ns (entry spec-ns)))))

(defn- mentions? [form x] (boolean (some #(= x %) (tree-seq coll? seq form))))

(deftest a-step-ranges-over-what-its-upstream-edges-carry
  (testing "validate-session's inputs are parse-request's :ok values, from :in"
    (let [{:keys [prop walked]} (law-of 'writ.spec-demo.onboarding-spec 'onboarding:validate-session)]
      (is (nil? walked))
      (is (= '[in {:request {:user-id Int, :token String}}] (second prop)))
      (is (mentions? prop 'parse-request))
      (is (not (mentions? prop `brun/visits-tagged?)))))
  (testing "where the steps call each other, the hop is the caller's code path"
    (let [{:keys [prop]} (law-of 'writ.spec-demo.ticket-chain-spec 'ticket-chain:issue)]
      (is (mentions? prop 'taken))
      (is (mentions? prop 'issue))
      (is (not (mentions? prop 'pay)))))
  (testing "a loop that passes on what it was given brings nothing new: the paths that do not go round it"
    (let [{:keys [prop walked]} (law-of 'writ.spec-demo.orbit-spec 'orbit:circle)]
      (is (nil? walked))
      (is (mentions? prop 'launch))
      (is (not (mentions? prop `brun/visits-tagged?)))
      (is (not-any? #(str/includes? % "circle") (bh/reach-notes (entry 'writ.spec-demo.orbit-spec)))))
    (testing "and that it passes it on is a law"
      (let [{:keys [prop]} (law-of 'writ.spec-demo.orbit-spec 'orbit:circle:again#same)]
        (is (mentions? prop 'launch))
        (is (mentions? prop 'circle)))))
  (testing "a loop that changes what it passes on is composed from its root, the first step, over :in's type"
    (let [{:keys [prop walked]} (law-of 'writ.spec-demo.ticket-spin-spec 'ticket-spin:pay)]
      (is (nil? walked))
      (is (= '[reserve__in {:seat Int, :paid Int}] (second prop)))
      (is (not (mentions? prop `brun/visits-tagged?)))
      (is (empty? (bh/reach-notes (entry 'writ.spec-demo.ticket-spin-spec)))))
    (testing "and that the loop keeps that type is a law"
      (let [{:keys [prop]} (law-of 'writ.spec-demo.ticket-spin-spec 'ticket-spin:reserve#loop)]
        (is (mentions? prop 'reserve))
        (is (mentions? prop '(integer? (get in__2 :seat)))))))
  (testing "a loop whose values writ cannot read still walks, and the report says so"
    (let [{:keys [prop walked]} (law-of 'writ.spec-demo.drift-spec 'drift:circle)]
      (is (= "a loop leads to it, circle -> circle" walked))
      (is (mentions? prop `brun/visits-tagged?))
      (is (some #(str/includes? % "step `circle`: a loop leads to it, circle -> circle, so its laws walk the graph")
                (bh/reach-notes (entry 'writ.spec-demo.drift-spec)))))))

(deftest a-loop-that-passes-on-its-input-has-composed-laws
  (let [r (spec/check 'writ.spec-demo.orbit-spec {:seed 42 :adequacy false})
        st (into {} (map (juxt :law :status)) (:laws r))]
    (is (contains? #{:proved :tested} (st 'orbit:circle:again#same)) (:message r))
    (is (contains? #{:proved :tested} (st 'orbit:circle)) (:message r))))

(deftest the-composed-laws-hold
  (doseq [s '[writ.spec-demo.ticket-desk-spec writ.spec-demo.ticket-chain-spec writ.spec-demo.ticket-loop-spec]]
    (let [r (spec/check s {:seed 42 :adequacy false})]
      (is (:ok r) (:message r))))
  (testing "a route left to a law"
    (let [r (spec/check 'writ.spec-demo.ticket-desk-spec {:seed 42 :adequacy false})]
      (is (= #{:proved :tested}
             (into #{:tested} (keep #(when (str/includes? (str (:law %)) "#route") (:status %)) (:laws r))))
          (:message r))
      (is (= '#{ticket-desk:pay#route.1 ticket-desk:pay#route.2}
             (set (filter #(str/includes? (str %) "#route") (map :law (:laws r)))))))))

(deftest composed-step-laws-are-kernel-checked
  (testing "every step law the kernel route attempts, through (nth r 1), (first r) and [o v] of a tagged vector"
    (doseq [s '[writ.spec-demo.ticket-chain-spec writ.spec-demo.ticket-desk-spec writ.spec-demo.ticket-loop-spec
                writ.spec-demo.ticket-state-spec writ.spec-demo.orbit-spec
                ;; through validate-session's (seq (:token session)), a String
                writ.spec-demo.onboarding-spec writ.spec-demo.signup-spec writ.spec-demo.signup-every-spec]]
      (let [r (spec/check s {:seed 42 :adequacy false :kernel {}})
            tried (remove #(= :not-attempted (get-in % [:kernel :reason])) (:laws r))]
        (is (seq tried) (str s))
        (doseq [l tried]
          (is (= :kernel-checked (get-in l [:kernel :status])) (str (:law l) " " (get-in l [:kernel :detail]))))))))

;; --- routing split between a driver and the steps ------------------------------------

(deftest a-driver-and-a-step-route-the-graph-together
  (let [r (bh/routing (entry 'writ.spec-demo.ticket-relay-spec))]
    (testing "each transition is the one the fn that makes it makes"
      (is (= ticket-edges (edges 'writ.spec-demo.ticket-relay-spec)))
      (is (= '#{[reserve :held pay reserve] [:start nil reserve run] [reserve :taken :refused run]
                [pay :paid issue run] [pay :short :refused run] [issue :issued :booked run]}
             (set (map (juxt :from :outcome :to :by) (:transitions r))))))
    (testing "what run gets back from reserve may be pay's outcome"
      (is (empty? (:errors r)) (pr-str (:errors r)))))
  (is (nil? (static-error 'writ.spec-demo.ticket-relay-spec)))
  (let [r (spec/check 'writ.spec-demo.ticket-relay-spec {:seed 42 :adequacy false})]
    (is (:ok r) (:message r))
    (testing "the steps after reserve have composed laws, though reserve reads a private var"
      (is (= :tested (some #(when (= 'ticket-relay:pay (:law %)) (:status %)) (:laws r))) (:message r))
      (is (= :tested (some #(when (= 'ticket-relay:issue (:law %)) (:status %)) (:laws r))) (:message r)))))

(deftest a-driver-and-a-step-that-disagree-is-a-static-error
  (let [err (static-error 'writ.spec-demo.ticket-clash-spec)]
    (is (str/includes? (str err) "reserve's :held goes to `pay` in `reserve`") err)
    (is (str/includes? (str err) "and to `issue` in `run`") err)))

;; --- loops over a state, and over a queue of events -----------------------------------

(deftest a-loop-over-its-state-routes-the-graph
  (is (= ticket-edges (edges 'writ.spec-demo.ticket-state-spec)))
  (is (nil? (static-error 'writ.spec-demo.ticket-state-spec)))
  (let [r (spec/check 'writ.spec-demo.ticket-state-spec {:seed 42 :adequacy false})]
    (is (:ok r) (:message r))))

(deftest a-loop-over-a-map-of-its-state-with-cond-routes-the-graph
  (is (= ticket-edges (edges 'writ.spec-demo.ticket-turn-spec)))
  (is (nil? (static-error 'writ.spec-demo.ticket-turn-spec))))

(deftest a-loop-over-a-queue-of-events-routes-the-graph
  (let [r (bh/routing (entry 'writ.spec-demo.ticket-queue-spec))]
    (is (empty? (:errors r)) (pr-str (:errors r)))
    (is (empty? (:open r)) (pr-str (:open r))))
  (is (= ticket-edges (edges 'writ.spec-demo.ticket-queue-spec)))
  (is (nil? (static-error 'writ.spec-demo.ticket-queue-spec)))
  (let [r (spec/check 'writ.spec-demo.ticket-queue-spec {:seed 42 :adequacy false})]
    (is (:ok r) (:message r))))

(deftest a-loop-that-can-come-back-to-a-state-must-descend
  (testing "its routing is still read"
    (is (= '#{[:start nil reserve] [reserve :held pay] [reserve :taken reserve]
              [pay :paid issue] [pay :short :refused] [issue :issued :booked]}
           (edges 'writ.spec-demo.ticket-spin-spec))))
  (testing "but writ cannot say it stops, so it is not accepted"
    (let [err (static-error 'writ.spec-demo.ticket-spin-spec)]
      (is (str/includes? (str err) "`recur` in `run` does not descend") err)
      (is (str/includes? (str err) "comes back to a state it was in") err))))
