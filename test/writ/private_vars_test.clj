(ns writ.private-vars-test
  "A spec names the target's private fns and values as the code does, in
  its own laws and in every law writ makes, so the code need not make
  anything public for the spec's sake."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.laws :as laws]))

(defn- statuses [r] (into {} (map (juxt :law :status)) (:laws r)))

(def ^:private hatch
  (delay (spec/check 'writ.spec-demo.hatch-spec {:seed 42 :adequacy false})))

(deftest a-spec-of-private-fns-holds
  (is (:ok @hatch) (:message @hatch))
  (is (not-any? #{:vacuous :failed} (vals (statuses @hatch))) (:message @hatch)))

(deftest the-spec-s-own-laws-call-private-fns
  (testing "a private fn, and a private value, by their own names"
    (is (= :proved ((statuses @hatch) 'opening-bumps-the-count)))
    (is (= :proved ((statuses @hatch) 'the-count-stops-at-the-limit)))))

(deftest generated-laws-call-private-fns
  (let [s (statuses @hatch)]
    (testing "ensures, and an arity's ensures"
      (is (= :proved (s 'bump:ensures)))
      (is (= :proved (s 'clamp%1:ensures))))
    (testing "the state graph's steps, and a guarded edge's"
      (is (= :proved (s 'hatch:shut:open-hatch)))
      (is (= :witnessed (s 'hatch:shut:open-hatch->opened)))
      (is (= :proved (s 'hatch:shut:shove:refused)))
      (is (= :witnessed (s 'hatch:shut:shove:when))))
    (testing "a declared failure, an example and a termination measure"
      (is (= :proved (s 'take-out:fails:Zero)))
      (is (= :witnessed (s 'take-out:fails:Zero:reachable)))
      (is (= :evaluated (s 'example:bump:1)))
      (is (= :proved (s 'walk-list:decreases:1))))
    (testing "a private fn has no totality law: its callers' cover what it is given"
      (is (not-any? #(str/ends-with? (str %) ":total") (keys s))))))

(deftest tested-laws-run-private-fns
  (let [r (spec/check 'writ.spec-demo.hatch-spec {:seed 42 :prove false})
        s (statuses r)]
    (doseq [l '[opening-bumps-the-count bump:ensures clamp%1:ensures hatch:shut:open-hatch
                hatch:shut:shove:refused take-out:fails:Zero taking-out-what-is-there-leaves-the-rest]]
      (is (= :tested (s l)) (str l)))
    (testing "the graph's runs call the private steps"
      (is (= [{:graph 'hatch :status :ok :runs 20}]
             (mapv #(select-keys % [:graph :status :runs]) (:graphs r)))))))

(deftest a-behaviour-graph-of-private-steps
  (testing "each step's laws"
    (let [r (spec/check 'writ.spec-demo.latch-spec {:seed 42 :adequacy false})]
      (is (:ok r) (:message r))
      (is (= '{latch:find-account :tested, latch:find-account:found :witnessed
               latch:find-account:unknown :witnessed, latch:check-pin :tested
               latch:check-pin:bad-pin :witnessed, latch:check-pin:ok :witnessed}
             (statuses r)))))
  (testing "routed in a private driver: the same laws as the public ticket-desk's"
    (let [r (spec/check 'writ.spec-demo.ticket-booth-spec {:seed 42 :adequacy false})
          desk (spec/check 'writ.spec-demo.ticket-desk-spec {:seed 42 :adequacy false})
          unprefixed (fn [r] (into {} (for [[k v] (statuses r)] [(str/replace (str k) #"^ticket-\w+:" "") v])))]
      (is (:ok r) (:message r))
      (is (= (unprefixed desk) (unprefixed r)))
      (is (contains? (statuses r) 'ticket-booth:pay#route.1)))))

(deftest mixed-routing-over-private-fns
  (testing "a private driver and a private step: the same laws as ticket-relay's"
    (let [r (spec/check 'writ.spec-demo.ticket-baton-spec {:seed 42 :adequacy false})]
      (is (:ok r) (:message r))
      (is (= '{ticket-baton:reserve :tested, ticket-baton:reserve:held :witnessed
               ticket-baton:reserve:taken :witnessed, ticket-baton:pay :tested
               ticket-baton:pay:paid :witnessed, ticket-baton:pay:short :witnessed
               ticket-baton:issue :tested, ticket-baton:issue:issued :witnessed}
             (statuses r))
          (:message r)))))

(deftest a-loop-of-private-steps-that-passes-on-its-input
  (let [r (spec/check 'writ.spec-demo.loiter-spec {:seed 42 :adequacy false})
        s (statuses r)]
    (is (:ok r) (:message r))
    (is (= :proved (s 'loiter:circle:again#same)) (:message r))
    (is (= :tested (s 'loiter:circle)) (:message r))))

(def ^:private n (atom 0))

(defn- load-spec [& forms]
  (let [nm (symbol (str "writ.private-vars-test.s" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'ann ~'law]]))
                 ~@forms)))
    nm))

(deftest a-law-over-a-private-fn-reads-as-written
  (let [r (spec/check 'writ.spec-demo.ticket-booth-wrong-spec {:seed 42 :adequacy false :prove false})
        msg (:message r)]
    (is (= :failed ((statuses r) 'issuing-drops-the-seat)) msg)
    (is (str/includes? msg "(issue {:seat n, :receipt n}) =>") msg)
    (is (not (str/includes? msg "deref")) msg)
    (is (not (str/includes? msg "(var ")) msg)))

(deftest a-private-name-comes-after-the-spec-s-own
  (require 'writ.spec-demo.hatch 'writ.spec-demo.hatch-spec)
  (testing "a private name of the target the spec ns does not name is the target's"
    (is (= '(+ writ.spec-demo.hatch/limit 1)
           (laws/qualify '(+ limit 1) #{} #{} #{} 'writ.spec-demo.hatch 'writ.spec-demo.hatch-spec))))
  (testing "one the spec ns also names is the spec's"
    (let [s (load-spec '(spec writ.spec-demo.hatch {:test false})
                       '(defn bump [x] x))]
      (is (= (list (symbol (str s) "bump") 1)
             (laws/qualify '(bump 1) #{} #{} (set (keys (ns-interns s))) 'writ.spec-demo.hatch s))))))

(deftest open-private-reads-a-private-var-through-it
  (require 'writ.spec-demo.hatch 'writ.spec-demo.ticket-desk)
  (is (= '(clojure.core/+ ((deref (var writ.spec-demo.hatch/bump)) x) (deref (var writ.spec-demo.hatch/limit)))
         (laws/open-private '(clojure.core/+ (writ.spec-demo.hatch/bump x) writ.spec-demo.hatch/limit))))
  (testing "a quoted form, and a public var, are left alone"
    (is (= '(quote writ.spec-demo.hatch/bump) (laws/open-private '(quote writ.spec-demo.hatch/bump))))
    (is (= 'writ.spec-demo.ticket-desk/sell (laws/open-private 'writ.spec-demo.ticket-desk/sell))))
  (is (= 5 (laws/eval-in 'writ.spec-demo.hatch-spec '(writ.spec-demo.hatch/bump 4)))))

(deftest the-kernel-checks-laws-over-private-fns
  (let [r (spec/check 'writ.spec-demo.hatch-spec {:seed 42 :adequacy false :kernel {:budget-ms 600000}})
        k (into {} (for [l (:laws r)] [(:law l) (get-in l [:kernel :status])]))]
    (doseq [l '[hatch:shut:shove hatch:opened:close-hatch take-out:fails:Zero shoving-moves-it-on]]
      (is (= :kernel-checked (k l)) (str l)))))
