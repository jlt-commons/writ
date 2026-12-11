(ns writ.step-map-test
  "A step the code does under another name, or as several fns in turn:
  (step hold reserve), (step charge [price settle]).  It is read, routed
  and checked as a fn step is."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.run :as run]))

(defn- law [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(defn- check
  ([spec-ns] (check spec-ns {}))
  ([spec-ns opts] (spec/check spec-ns (merge {:seed 42 :adequacy false} opts))))

(def ^:private n (atom 0))

(defn- load-error [& forms]
  (let [nm (symbol (str "writ.step-map-test.s" (swap! n inc) "-spec"))]
    (try (binding [*ns* *ns*]
           (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'step]]))
                      ~@forms)))
         nil
         (catch Throwable e (ex-message e)))))

(deftest a-mapped-step-is-read-routed-and-checked
  (let [r (check 'writ.spec-demo.ticket-counter-spec)]
    (is (:ok r) (:message r))
    (doseq [l '[ticket-counter:hold ticket-counter:hold:held ticket-counter:charge ticket-counter:charge:paid
                ticket-counter:charge:short ticket-counter:charge:paid:ensures]]
      (is (law r l) (str l)))
    (is (#{:proved :tested} (:status (law r 'ticket-counter:charge:paid:ensures))) (:message r))))

(deftest the-driver-s-calls-of-a-mapped-step-s-fns-route-it
  (let [r (bh/routing (do (require 'writ.spec-demo.ticket-counter-spec) (get @spec/registry 'writ.spec-demo.ticket-counter-spec)))]
    (is (= :driver (:kind r)))
    (is (empty? (:errors r)) (pr-str (:errors r)))
    (is (= '#{[:start nil hold] [hold :held charge] [hold :taken :refused] [charge :paid issue]
              [charge :short :refused] [issue :issued :booked]}
           (set (map (juxt :from :outcome :to) (:transitions r)))))))

(deftest a-mapped-step-s-laws-run-its-fns
  (let [r (check 'writ.spec-demo.ticket-counter-spec {:target 'writ.spec-demo.ticket-counter-slip})]
    (is (not (:ok r)))
    (is (= :failed (:status (law r 'ticket-counter-slip:charge:paid:ensures))) (:message r))))

(deftest writ-run-runs-a-mapped-step
  (is (= :booked (first (run/run 'writ.spec-demo.ticket-counter {} {:seat 5 :paid 60}))))
  (is (= :refused (first (run/run 'writ.spec-demo.ticket-counter {} {:seat 5 :paid 10})))))

(deftest a-step-form-is-checked
  (is (str/includes? (str (load-error '(spec writ.nothing) '(step a f)))
                     "a step form maps a step of a behaviour spec's graph"))
  (is (str/includes? (str (load-error '(spec writ.nothing {:in {:x Int}}) '(step a "f")))
                     "takes the fn that does the step"))
  (is (str/includes? (str (load-error '(spec writ.nothing {:in {:x Int}}) '(step a a)))
                     "maps the step to itself")))

(deftest a-mapped-step-names-fns-the-target-has
  (let [e (-> (get @spec/registry 'writ.spec-demo.ticket-counter-spec)
              (assoc :behaviour-step-maps [['hold ['reserv]]]))]
    (is (some #(str/includes? % "step `hold` is done by `reserv`, which `writ.spec-demo.ticket-counter` does not define")
              ((requiring-resolve 'writ.spec.behaviour-graph/graph-errors) e #{'reserve 'price 'settle 'issue 'sell})))))

(deftest the-plan-says-what-does-a-mapped-step
  (let [p (spec/plan 'writ.spec-demo.ticket-counter-spec)]
    (is (str/includes? p "hold  done by (reserve s), the first step") p)
    (is (str/includes? p "charge  done by (settle (price s))") p)))

;; --- steps named by a state ---------------------------------------------------------

(deftest a-step-may-be-a-state-of-one-step-fn
  (let [r (check 'writ.spec-demo.gate-run-spec)]
    (is (:ok r) (:message r))
    (doseq [l '[gate-run:locked gate-run:locked:coin gate-run:locked:empty gate-run:locked:at
                gate-run:unlocked gate-run:unlocked:push gate-run:unlocked:at]]
      (is (law r l) (str l)))))

(deftest a-transition-the-graph-lacks-fails
  (let [r (check 'writ.spec-demo.gate-run-spec {:target 'writ.spec-demo.gate-run-slip})]
    (is (not (:ok r)))
    (is (= :failed (:status (law r 'gate-run-slip:unlocked))) (:message r))))

(deftest writ-run-runs-a-graph-of-states
  (is (= [:done {:phase :done :coins 0 :pushes 2}]
         (vec (run/run 'writ.spec-demo.gate-run {} {:phase :locked :coins 2 :pushes 0})))))

(deftest a-state-step-needs-the-header-s-step-fn
  (is (str/includes? (str (load-error '(spec writ.nothing {:in {:x Int}}) '(step a (fn [s] true))))
                     "the fn the spec's header names with :step")))

(deftest the-plan-says-a-step-is-a-state
  (let [p (spec/plan 'writ.spec-demo.gate-run-spec)]
    (is (str/includes? p "locked  the state (= :locked (:phase s)), stepped by `turn`, the first step") p)
    (is (str/includes? p "outcomes: the state its result is in, :push in locked") p)))

(deftest a-state-s-edges-lead-to-states-or-out
  (let [e (-> (do (require 'writ.spec-demo.gate-run-spec) (get @spec/registry 'writ.spec-demo.gate-run-spec))
              (assoc :behaviour-graph '[[locked {:coin unlocked, :empty :done, :jam :done}]
                                        [unlocked {:push locked}]]))]
    (is (some #(str/includes? % "step `locked` is a state with more than one edge to :out")
              ((requiring-resolve 'writ.spec.behaviour-graph/outcomes-form-errors) e)))))
