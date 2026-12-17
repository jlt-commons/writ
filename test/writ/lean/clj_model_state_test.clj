(ns writ.lean.clj-model-state-test
  "The state-passing rewrite of fns that touch declared vars (writ.lean.clj-model.state): run
  beside the real fns, the rewritten ones give the same value and leave the same state, and
  what the rewrite cannot model faithfully it refuses."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.walk :as walk]
            [writ.lean.clj-model.laws :as ml]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.lean.clj-model.state :as st]
            [writ.spec.vars :as sv]
            [writ.spec-demo.drawer]
            [writ.spec-demo.drawer-odd]
            [writ.spec-demo.drawer-watched]
            [writ.spec-demo.drawer-watched-spec]
            [writ.spec-demo.jar-odd]))

(use-fixtures :once core-support/isolated-session)

(defn- v [ns nm] (ns-resolve (the-ns ns) nm))

(defn- vars-of [ns nms]
  (into {} (for [nm nms :let [x (v ns nm)]] [x {:key (st/var-key x) :kind (st/kind-of x)}])))

(defn- rewritten
  "The rewritten fn of ns/nm, evaluated in its namespace, with every touching fn it calls
  bound to its own rewrite by a letfn."
  [ns nms nm]
  (let [vars (vars-of ns nms)
        t (st/touching (set (keys vars)) ml/find-source #{(v ns nm)})
        srcs (for [f t] [(:name (meta f)) (:form (st/state-source f (ml/find-source f) vars t))])]
    (binding [*ns* (the-ns ns)]
      (eval (list 'letfn (vec (for [[n [_ _ ps body]] srcs] (list n ps body))) nm)))))

(defn- real-run
  "[value state'] of the real fn on args, from state s."
  [ns nms nm s args]
  (let [vs (mapv #(v ns %) nms)]
    (sv/with-vars* (mapv (fn [x] [x (get s (st/var-key x))]) vs)
      (fn [] (let [r (apply @(v ns nm) args)]
               [(if (seq? r) (doall r) r) (into {} (for [x vs] [(st/var-key x) (sv/state-of x)]))])))))

(defn- outcome [f] (try (f) (catch Throwable _ :threw)))

(defn- agrees? [ns nms nm states argss]
  (let [f (rewritten ns nms nm)]
    (every? true? (for [s states, args argss]
                    (= (outcome #(real-run ns nms nm s args)) (outcome #(apply f (concat args [s]))))))))

(deftest the-rewrite-runs-as-the-real-fns-do
  (testing "the drawer's steps"
    (let [states (for [c [0 5 100] s [0 3]] {:cash c :sales s})
          orders (for [k [:sale :refund] a [-1 0 4 50 200]] [{:kind k :amount a}])]
      (doseq [nm '[take-cash give-cash ring]]
        (is (agrees? 'writ.spec-demo.drawer '[cash sales] nm states orders) (str nm)))
      (is (agrees? 'writ.spec-demo.drawer '[cash sales] 'record-sale! states [[]]))))
  (testing "reads after updates, refs in dosync, volatiles, swap-vals!"
    (let [ns 'writ.spec-demo.drawer-odd]
      (is (agrees? ns '[n] 'both (for [x [-2 0 3]] {:n x}) [[1] [5]]))
      (is (agrees? ns '[n] 'reads (for [x [-2 0 3]] {:n x}) [[1] [5]]))
      (is (agrees? ns '[n] 'olds (for [x [-2 0 3]] {:n x}) [[1] [5]]))
      (is (agrees? ns '[n] 'reset-then (for [x [-2 0 3]] {:n x}) [[1] [5]]))
      (is (agrees? ns '[ledger] 'logged [{:ledger []} {:ledger [1 2]}] [[1] [:x]]))
      (is (agrees? ns '[hits] 'hit [{:hits 0} {:hits 9}] [[]]))
      (testing "a statement after the update still throws where it did"
        (is (agrees? ns '[n] 'asserts [{:n 0}] [[1] [-1]]))
        (is (= :threw (outcome #((rewritten ns '[n] 'asserts) -1 {:n 0}))))))))

(declare refusal)

(deftest a-send-is-held-in-the-agents-queue
  ;; an agent's state is its value and the actions sent it that have not run; a send adds
  ;; to the queue and runs nothing, as Clojure's runs its action later on another thread
  (let [ns 'writ.spec-demo.jar-odd
        states (for [x [0 5 12] q [[] [[:clojure.core/+ 2]]] s [0 1]] {:jar {:value x :pending q} :seen s})]
    (is (agrees? ns '[jar seen] 'tip states [[1] [3]]))
    (is (agrees? ns '[jar seen] 'tips states [[0] [2]]))
    (is (agrees? ns '[jar seen] 'peek-then-tip states [[1]]))
    (is (agrees? ns '[jar seen] 'via-helper states [[4]]))
    (testing "the action is named by its fn's var, as the runs name it"
      (is (= [nil {:jar {:value 5 :pending [[:clojure.core/+ 3]]} :seen 1}]
             (let [[_ st] ((rewritten ns '[jar seen] 'tip) 3 {:jar {:value 5 :pending []} :seen 0})]
               [nil st]))))
    (testing "the program's agent is as it was, its actions never run"
      (is (= 0 @writ.spec-demo.jar-odd/jar)))))

(deftest a-step-that-is-not-atomic-over-an-agent-is-refused
  (let [ns 'writ.spec-demo.jar-odd
        law (fn [body] (try (st/rewrite-law-body body ns ml/find-source) nil
                            (catch clojure.lang.ExceptionInfo e (:why (ex-data e)))))]
    (is (re-find #"value, the agent, is used" (str (refusal ns '[jar seen] 'sends-back))))
    (is (re-find #"no fn a var names" (str (refusal ns '[jar seen] 'lambda))))
    (is (nil? (law '(writ.spec.vars/with-vars [jar {:value 0 :pending []} seen 0] (peek-then-tip 1)))))
    (is (re-find #"after it sends" (str (law '(writ.spec.vars/with-vars [jar {:value 0 :pending []} seen 0] (tip-then-peek 1))))))
    (is (re-find #"after it sends" (str (law '(writ.spec.vars/with-vars [jar {:value 0 :pending []} seen 0] (tip-then-helper-peeks 1))))))
    (is (re-find #"twice" (str (law '(writ.spec.vars/with-vars [jar {:value 0 :pending []} seen 0] (peeks))))))
    (testing "two steps of one law that touch the agent: its actions may run between them"
      (is (re-find #"two of the steps" (str (law '(writ.spec.vars/with-vars [jar {:value 0 :pending []} seen 0]
                                                     (let [a (tip 1)] (peek-then-tip 2))))))))))

(defn- refusal [ns nms nm]
  (try (rewritten ns nms nm) nil
       (catch clojure.lang.ExceptionInfo e (:why (ex-data e)))))

(deftest what-it-cannot-model-it-refuses
  (let [ns 'writ.spec-demo.drawer-odd]
    (is (re-find #"used as a value" (str (refusal ns '[n] 'escapes))))
    (is (re-find #"a fn, loop" (str (refusal ns '[n] 'lazily))))
    (is (re-find #"outside dosync" (str (refusal ns '[ledger] 'unsynced))))
    (is (re-find #"agent" (str (refusal ns '[mail] 'mailed))))
    (is (re-find #"map or set literal" (str (refusal ns '[n] 'two-in-a-map))))
    (is (re-find #"recur" (str (refusal ns '[n] 'counts-down))))
    (is (re-find #"does not work on ref" (str (refusal ns '[ledger] 'wrong-kind)))))
  (testing "a validator may refuse an update, so a var with one is not modelled"
    (is (re-find #"validator"
                 (try (st/rewrite-law-body '(writ.spec.vars/with-vars [writ.spec-demo.drawer-odd/checked 1]
                                             (writ.spec-demo.drawer-odd/validated 2))
                                           'writ.lean.clj-model-state-test ml/find-source)
                      nil
                      (catch clojure.lang.ExceptionInfo e (:why (ex-data e))))))))

(deftest a-law-body-reads-with-vars-as-state-passing
  (let [{:keys [form vars touches]}
        (st/rewrite-law-body '(writ.spec.vars/with-vars [writ.spec-demo.drawer/cash c0 writ.spec-demo.drawer/sales s0]
                                (clojure.core/let [pre (writ.spec.vars/vars-now [writ.spec-demo.drawer/cash writ.spec-demo.drawer/sales])
                                                   out (writ.spec-demo.drawer/take-cash {:kind :sale :amount 5})
                                                   post (writ.spec.vars/vars-now [writ.spec-demo.drawer/cash writ.spec-demo.drawer/sales])]
                                  [pre out post]))
                             'writ.lean.clj-model-state-test ml/find-source)]
    (is (= #{:cash :sales} (set (map :key (vals vars)))))
    (is (contains? touches #'writ.spec-demo.drawer/take-cash))
    (is (not (re-find #"with-vars|vars-now|swap!" (pr-str form))))
    (is (re-find #"take-cash \{:kind :sale, :amount 5\} st__\d+\)" (pr-str form)))))

(deftest each-with-vars-of-a-law-body-names-its-touching-fns
  ;; a law that tries several transitions, each setting the vars itself, as a rank's
  ;; enabled obligation over a fork's branches does: the fns each calls are all modelled,
  ;; not only the last one's
  (let [{:keys [touches]}
        (st/rewrite-law-body '(clojure.core/or
                                (writ.spec.vars/with-vars [writ.spec-demo.drawer/cash c0 writ.spec-demo.drawer/sales s0]
                                  (writ.spec-demo.drawer/take-cash {:kind :sale :amount 5}))
                                (writ.spec.vars/with-vars [writ.spec-demo.drawer/cash c0 writ.spec-demo.drawer/sales s0]
                                  (writ.spec-demo.drawer/give-cash {:kind :refund :amount 5})))
                             'writ.lean.clj-model-state-test ml/find-source)]
    (is (contains? touches #'writ.spec-demo.drawer/take-cash))
    (is (contains? touches #'writ.spec-demo.drawer/give-cash))))

(defn- refused-why [form]
  (try (st/rewrite-law-body form 'writ.lean.clj-model-state-test ml/find-source)
       nil
       (catch clojure.lang.ExceptionInfo e (:why (ex-data e)))))

(deftest a-fn-that-sets-the-vars-itself-is-read
  ;; an event's obligation tries each value of its parameters from the state the transition
  ;; starts in: a fn, outside any with-vars, whose body sets the vars itself
  (let [body '(clojure.core/every?
                (clojure.core/fn [a]
                  (writ.spec.vars/with-vars [writ.spec-demo.drawer/cash c0 writ.spec-demo.drawer/sales s0]
                    (clojure.core/let [out (writ.spec-demo.drawer/take-cash {:kind :sale :amount a})]
                      (clojure.core/>= (:cash (writ.spec.vars/vars-now [writ.spec-demo.drawer/cash])) 0))))
                [1 2 3])
        {:keys [form vars]} (st/rewrite-law-body body 'writ.lean.clj-model-state-test ml/find-source)]
    (is (= #{:cash :sales} (set (map :key (vals vars)))))
    (is (not (re-find #"with-vars|vars-now|swap!" (pr-str form))))
    (testing "it runs as the real law does"
      ;; the real body in the drawer's namespace, whose private take-cash it calls; the
      ;; rewritten one with take-cash as its own rewrite
      (let [real (binding [*ns* (the-ns 'writ.spec-demo.drawer)] (eval (list 'fn '[c0 s0] body)))
            tc (rewritten 'writ.spec-demo.drawer '[cash sales] 'take-cash)
            model (binding [*ns* (the-ns 'writ.lean.clj-model-state-test)]
                    (eval (list 'fn '[tc c0 s0] (walk/prewalk-replace {'writ.spec-demo.drawer/take-cash 'tc} form))))]
        (doseq [c [0 2 5 100]]
          (is (= (real c 0) (model tc c 0)) (str c))))))
  (testing "inside a with-vars, a fn over the state is still refused"
    (is (re-find #"a fn, loop"
                 (str (refused-why '(writ.spec.vars/with-vars [writ.spec-demo.drawer/cash 1]
                                      (clojure.core/every? (clojure.core/fn [a] (writ.spec-demo.drawer/take-cash {:kind :sale :amount a}))
                                                           [1]))))))))

(deftest a-reference-that-is-not-a-cell-of-its-own-is-refused
  (testing "a watch runs code on every update: here it copies cash into spare, which the
            model of (swap! cash inc) would leave as it was, so a law that spare is kept
            would be proved and false"
    (let [cash @#'writ.spec-demo.drawer-watched/cash
          spare @#'writ.spec-demo.drawer-watched/spare]
      (sv/with-vars* [[#'writ.spec-demo.drawer-watched/cash 0] [#'writ.spec-demo.drawer-watched/spare 0]]
        #(do (writ.spec-demo.drawer-watched/bump {:n 1})
             (is (= [1 1] [@cash @spare]) "the real run changes spare")))
      (is (re-find #"watch"
                   (str (refused-why '(writ.spec.vars/with-vars [writ.spec-demo.drawer-watched/cash 0
                                                                 writ.spec-demo.drawer-watched/spare 0]
                                        (clojure.core/let [pre (writ.spec.vars/vars-now [writ.spec-demo.drawer-watched/spare])
                                                           out (writ.spec-demo.drawer-watched/bump {:n 1})
                                                           post (writ.spec.vars/vars-now [writ.spec-demo.drawer-watched/spare])]
                                          (= pre post)))))))))
  (testing "two vars holding one reference are one cell"
    (is (re-find #"same reference as writ.spec-demo.drawer-watched/plain"
                 (str (refused-why '(writ.spec.vars/with-vars [writ.spec-demo.drawer-watched/plain 0
                                                               writ.spec-demo.drawer-watched/till 0]
                                      (writ.spec-demo.drawer-watched/ring {:n 1})))))))
  (testing "a reference inside a var's value is a cell the state has not"
    (is (re-find #"value holds a reference"
                 (str (refused-why '(writ.spec.vars/with-vars [writ.spec-demo.drawer-watched/box {}]
                                      (clojure.core/deref writ.spec-demo.drawer-watched/box)))))))
  (testing "a reference past any bound on how much of a value is searched is still found, or
            the value is refused as too large to search: never taken as holding none"
    (let [deep (atom (conj (vec (range 200000)) (atom 0)))]
      (is (seq (st/independence-problems [(intern *ns* 'deep-cell deep)]))))))

(deftest the-kernel-certifies-no-law-over-a-watched-var
  ;; drawer-watched's ensures is false in Jolt (cash's watch sets spare), and the static
  ;; check refuses its vars; the kernel route, asked on its own, refuses it too
  (ml/ensure-session!)
  (let [sn 'writ.spec-demo.drawer-watched-spec
        l (first (filter #(= 'drawer-watched:bump:ensures (:name %))
                         (bh/behaviour-laws sn (get @spec/registry sn))))
        p (walk/postwalk #(if (= % 'bump) 'writ.spec-demo.drawer-watched/bump %) (:prop l))
        r (ml/check-law sn 'drawer-watched:bump:ensures p {} {})]
    (is (= :not-checked (:kernel r)) r)
    (is (re-find #"has a watch" (str (:detail r))) r)))
