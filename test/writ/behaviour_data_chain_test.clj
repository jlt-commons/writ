(ns writ.behaviour-data-chain-test
  "A behaviour spec's data chain and its steps' frames: what each step
  changes of the map it is given, read from its code and held to its
  `changes`; the keys each step reads, and a nested spec's :in, against
  what reaches it; and what a driver hands on between the steps, which
  must be a step's result as it is."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-join :as bjoin]
            [writ.spec.behaviour-reading :as breading]
            [writ.spec.interface :as iface]
            [writ.spec.returns :as returns]))

(def ^:private n (atom 0))

(defn- load-spec
  "A fresh spec namespace holding forms; its name."
  [& forms]
  (let [nm (symbol (str "writ.behaviour-data-chain-test.s" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'outcomes ~'changes ~'passes]]))
                 ~@forms)))
    nm))

(defn- static-error [spec-ns]
  (let [r (spec/check spec-ns {:seed 42 :adequacy false :prove false :trials 5})]
    (when-not (:ok (:static r)) (:error (:static r)))))

(defn- reads-clean?
  "Does the code of spec-ns's target pass every static check of its
  graph, its outcomes, its routing and its data chain?"
  [spec-ns]
  (let [e (get @spec/registry spec-ns)]
    (empty? (:errors (breading/code-reading e (set (keys (returns/target-defns (:target e)))))))))

(defn- step-of [spec-ns step]
  (require spec-ns)
  (first (filter #(= step (:step %)) (:steps (breading/describe spec-ns (get @spec/registry spec-ns))))))

(def ^:private ticket-graph
  '(graph reserve {:held pay, :taken :refused}
          pay     {:paid issue, :short :refused}
          issue   {:issued :booked}))

(defn- ticket [target & {:as opts}]
  (load-spec (list 'spec target (merge '{:in {:seat Int, :paid Int} :out {:booked Any, :refused Any}} opts))
             ticket-graph))

;; --- frames -------------------------------------------------------------------------

(deftest a-steps-frame-is-read-from-its-code
  (testing "per outcome, the keys a step changes of the map it is given"
    (is (= {:found {:keys #{:profile}} :not-found {:keys #{:user-id :token :error}}}
           (:frame (step-of 'writ.spec-demo.signup-spec 'fetch-profile))))
    (is (= {:authorized {:keys #{}} :unauthorized {:keys #{:user-id :token :error}}}
           (:frame (step-of 'writ.spec-demo.signup-spec 'validate-session)))))
  (testing "a value writ cannot read leaves the frame whole, with why"
    (is (re-find #"writ cannot read what it changes of its input from \(merge session \(record-of "
                 (str (:whole (:found (:frame (step-of 'writ.spec-demo.signup-blend-spec 'fetch-profile)))))))))

(deftest the-plan-shows-frames-and-reads
  (let [p (str/replace (spec/plan 'writ.spec-demo.signup-spec) #"(\S) {2,}" "$1 ")]
    (is (str/includes? p "\n      reads :user-id, each brought by something that reaches it") p)
    (is (str/includes? p "\n      frame, what it changes of the map it is given, read from its code\n        :found: :profile\n        :not-found: :error, :token, :user-id") p)
    (is (str/includes? p "\n        :authorized: nothing: it passes on its input as it was") p)))

(deftest a-changes-cap-the-code-breaks-is-a-static-error
  (is (re-find #"`changes fetch-profile` lets it change only :profile when it gives :found, but its code changes :token: \[:found \(assoc \(dissoc session :token\) :profile p\)\]"
               (str (static-error 'writ.spec-demo.signup-slip-changes-spec))))
  (testing "a cap the frame keeps is no error, and its law still runs"
    (let [r (spec/check 'writ.spec-demo.signup-spec {:seed 42 :adequacy false})]
      (is (:ok r) (:message r))
      (is (contains? #{:proved :tested} (:status (first (filter #(= 'signup:fetch-profile:found:changes (:law %)) (:laws r)))))))))

(deftest a-frame-writ-cannot-read-is-left-to-the-law
  (let [s 'writ.spec-demo.signup-blend-spec
        r (spec/check s {:seed 42 :adequacy false})]
    (is (:ok (:static r)) (:message r))
    (is (= :failed (:status (first (filter #(= 'signup-blend:fetch-profile:found:changes (:law %)) (:laws r)))))
        (:message r))))

;; --- the keys a step reads -------------------------------------------------------------

(deftest a-key-nothing-brings-is-a-static-error
  (testing "a step that reads what the step before it dropped"
    (is (re-find #"step `pay` reads :paid of its input, but nothing that reaches it brings :paid: reserve's :held passes on \{:seat Int\}; it reads it in"
                 (str (static-error (ticket 'writ.spec-demo.ticket-dropped))))))
  (testing "the first step reads what :in does not give"
    (let [s (load-spec '(spec writ.spec-demo.ticket-forged {:in {:seat Int} :out {:booked Any, :refused Any} :entry sell})
                       ticket-graph)]
      (is (re-find #"step `reserve` reads :paid of its input, but nothing that reaches it brings :paid: :in passes on \{:seat Int\}"
                   (str (static-error s))))))
  (testing "a key some path brings is not an error"
    (is (reads-clean? (ticket 'writ.spec-demo.ticket-forged :entry 'sell)))))

(deftest nested-specs-in-the-chain
  (let [s (load-spec '(spec writ.spec-demo.enrol-misfed
                        {:in {:request {:user-id Int, :token String}} :out {:done Any, :refused Any}})
                     '(graph intake                    {:ok writ.spec-demo.onboarding}
                             writ.spec-demo.onboarding {:done greet, :error :refused}
                             greet                     {:greeted :done}))
        err (str (static-error s))]
    (testing "what reaches a nested spec must bring the keys of its :in"
      (is (str/includes? err "`writ.spec-demo.onboarding` takes :request, by its :in, but nothing that reaches it brings :request: intake's :ok passes on {:req {:user-id Int, :token String}}") err))
    (testing "a step after a nested spec reads only what its :out carries"
      (is (str/includes? err "step `greet` reads :account of its input, but nothing that reaches it brings :account: writ.spec-demo.onboarding's :done passes on {:profile {:email String, :name String}}") err))))

(deftest what-a-join-passes-on-has-a-shape
  (require 'writ.spec-demo.profile-page-spec)
  (let [page (fn [target] (load-spec (list 'spec target '{:in  {:user-id Int}
                                                          :out {:done Any, :failed Any}})
                                     '(graph start                          {:ok (all fetch-user fetch-orders), :bad :failed}
                                             (join fetch-user fetch-orders) {:ok render, :error :failed}
                                             render                         {:ok :done})))]
    (testing "a key of a joined step's value that it does not pass on"
      (let [err (str (static-error (page 'writ.spec-demo.profile-page-misread)))]
        (is (str/includes? err "step `render` reads :email of item 0 of its input, but nothing that reaches it brings it: (join fetch-user fetch-orders)'s :ok passes on (Tuple {:name Any} Any); it reads it in [:ok {:name (:email user), :count (count os)}]") err)))
    (testing "the vector of the joined values, read item by item"
      (let [s (page 'writ.spec-demo.profile-page-steps)]
        (is (reads-clean? s))
        (testing "unchecked where a step's value has no shape writ knows"
          (is (= {:keys [[0 :name]] :unshaped ["(join fetch-user fetch-orders)'s :ok"]} (:reads (step-of s 'render)))))))
    (testing "the shape is the joined steps' :ok values, in the join's order"
      (let [e (assoc (get @spec/registry 'writ.spec-demo.profile-page-spec) :target 'writ.spec-demo.profile-page-misread)]
        (is (= '(Tuple {:name Any} Any) (get-in (bh/edge-shapes (bh/law-ctx e)) [:values ['fetch-user&fetch-orders :ok]])))
        (is (= '{:error Keyword} (get-in (bh/edge-shapes (bh/law-ctx e)) [:values ['fetch-user&fetch-orders :error]])))))))

;; --- what a driver hands on ------------------------------------------------------------

(deftest a-driver-hands-on-each-steps-result-as-it-is
  (testing "invented"
    (let [err (str (static-error (ticket 'writ.spec-demo.ticket-forged :entry 'forge)))]
      (is (str/includes? err "`forge` passes `pay` {:seat (:seat order), :paid 100}, which holds no step's result: it invents the value the graph passes on to `pay`: ") err)))
  (testing "altered"
    (let [err (str (static-error (ticket 'writ.spec-demo.ticket-forged :entry 'pad)))]
      (is (str/includes? err "`pad` passes `pay` (assoc v :paid 100), which alters the outcome value of (reserve order), where the graph passes it on as it is: ") err)
      (is (not (str/includes? err "no path of `pad` does")) err)))
  (testing "part of it dropped, with the code path"
    (let [err (str (static-error (ticket 'writ.spec-demo.ticket-forged :entry 'trim)))]
      (is (str/includes? err "`trim` returns [:refused (select-keys p [:seat])], whose value drops part of the outcome value of (pay v), where the graph passes it on as it is: [:refused (select-keys p [:seat])], when (= o :held) and (= o2 :short)") err)))
  (testing "altered on the way round a loop"
    (let [err (str (static-error (ticket 'writ.spec-demo.ticket-forged :entry 'spin)))]
      (is (str/includes? err "`spin` passes `pay` (assoc v :paid 100), which alters the outcome value of (reserve order)") err)))
  (testing "the first step is given the input as it was"
    (let [err (str (static-error (ticket 'writ.spec-demo.ticket-forged :entry 'skim)))]
      (is (str/includes? err "`skim` passes `reserve`, the first step, (assoc order :paid 0), not its input as it was") err)))
  (testing "passed on as it is"
    (is (reads-clean? (ticket 'writ.spec-demo.ticket-forged :entry 'sell)))))

(deftest a-driver-calls-a-nested-spec-by-the-fn-that-runs-it
  (testing "the nested spec's driver is the nested step"
    (require 'writ.spec-demo.box-office-spec)
    (is (= '#{[:start nil admit] [admit :in writ.spec-demo.ticket-desk] [admit :out :turned-away]
              [writ.spec-demo.ticket-desk :booked print-ticket] [writ.spec-demo.ticket-desk :refused :turned-away]
              [print-ticket :printed :done]}
           (set (map (juxt :from :outcome :to)
                     (:transitions (bh/routing (get @spec/registry 'writ.spec-demo.box-office-spec)))))))
    (let [r (spec/check 'writ.spec-demo.box-office-spec {:seed 42 :adequacy false})]
      (is (:ok r) (:message r))))
  (testing "and is handed what the step before it passes on, as it is"
    (let [s (load-spec '(spec writ.spec-demo.box-office
                          {:in {:seat Int, :paid Int} :out {:done Any, :turned-away Any} :entry meddle})
                       '(graph admit                      {:in writ.spec-demo.ticket-desk, :out :turned-away}
                               writ.spec-demo.ticket-desk {:booked print-ticket, :refused :turned-away}
                               print-ticket               {:printed :done}))]
      (is (re-find #"`meddle` passes `writ.spec-demo.ticket-desk` \(assoc v :paid 100\), which alters the outcome value of \(admit buyer\)"
                   (str (static-error s))))))
  (testing "an error names the nested step's call as the driver writes it"
    (let [s (load-spec '(spec writ.spec-demo.box-office
                          {:in {:seat Int, :paid Int} :out {:done Any, :turned-away Any} :entry fiddle})
                       '(graph admit                      {:in writ.spec-demo.ticket-desk, :out :turned-away}
                               writ.spec-demo.ticket-desk {:booked print-ticket, :refused :turned-away}
                               print-ticket               {:printed :done}))
          err (str (static-error s))]
      (is (str/includes? err "alters the outcome value of (desk/sell v), where") err)
      (is (str/includes? err "[o2 b] is (desk/sell v)") err)
      (is (not (str/includes? err "(writ.spec-demo.ticket-desk v)")) err))))

;; --- a transformation the spec allows between steps --------------------------------------

(defn- fee [entry & more]
  (apply load-spec (list 'spec 'writ.spec-demo.ticket-fee {:in '{:seat Int, :paid Int} :out '{:booked Any, :refused Any}
                                                            :entry entry})
         ticket-graph more))

(defn- passes-law [r] (first (filter #(= 'ticket-fee:reserve:held#passes (:law %)) (:laws r))))

(deftest passes-lets-a-driver-hand-on-what-the-spec-allows
  (testing "without it, adding the fee alters what reserve passes on"
    (is (re-find #"`sell` passes `pay` \(assoc v :fee 5\), which alters the outcome value of \(reserve order\)"
                 (str (static-error (fee 'sell))))))
  (testing "with it, the driver must hand on what the fn makes"
    (require 'writ.spec-demo.ticket-fee-spec)
    (let [s 'writ.spec-demo.ticket-fee-spec
          r (spec/check s {:seed 42 :adequacy false})]
      (is (:ok r) (:message r))
      (is (= :proved (:status (passes-law r))) (:message r))
      (testing "and pay, which reads :fee, is given what the fn makes, in its laws and the shapes"
        (is (= :proved (:status (first (filter #(= 'ticket-fee:pay (:law %)) (:laws r))))))
        (is (reads-clean? s))
        (is (= '{:seat Int, :paid Int, :fee Int}
               (get-in (bh/edge-shapes (bh/law-ctx (get @spec/registry s))) [:in 'pay]))))))
  (testing "the plan shows what the edge passes on"
    (is (str/includes? (spec/plan 'writ.spec-demo.ticket-fee-spec) ":held -> pay, passing on (assoc v :fee 5), v its value")))
  (testing "writ.run hands on what the fn makes"
    (require 'writ.run)
    (is (= [:booked {:seat 5 :receipt 25}] ((resolve 'writ.run/run) 'writ.spec-demo.ticket-fee {} {:seat 5 :paid 30}))))
  (testing "more than it allows"
    (require 'writ.spec-demo.ticket-fee-over-spec)
    (let [r (spec/check 'writ.spec-demo.ticket-fee-over-spec {:seed 42 :adequacy false})]
      (is (not (:ok r)))
      (is (= :failed (:status (passes-law r))))))
  (testing "less: the value as it is, where the fn changes it"
    (require 'writ.spec-demo.ticket-fee-plain-spec)
    (let [r (spec/check 'writ.spec-demo.ticket-fee-plain-spec {:seed 42 :adequacy false})]
      (is (= :failed (:status (passes-law r))))))
  (testing "an edge with no fn still passes its value on as it is"
    (is (re-find #"`skip` returns \[:refused \(assoc p :fee 5\)\], whose value alters the outcome value of \(pay"
                 (str (static-error (fee 'skip '(passes reserve {:held (fn [v] (assoc v :fee 5))}))))))))

(deftest passes-is-checked-as-it-loads
  (let [s (fee 'sell '(passes reserve {:gone (fn [v] v)}))]
    (is (some #(str/includes? % "`passes reserve` gives :gone, which is not an outcome of the step in the graph")
              (bh/spec-errors (get @spec/registry s) {}))))
  (is (re-find #"`passes reserve`: :held takes a fn of one argument"
               (try (fee 'sell '(passes reserve {:held (fn [a b] a)})) nil (catch Throwable e (ex-message e)))))
  (testing "where a step routes the edge in its own code, nothing applies the fn"
    (let [s (load-spec '(spec writ.spec-demo.profile-page-steps {:in {:user-id Int} :out {:done Any, :failed Any}})
                       '(graph start                          {:ok (all fetch-user fetch-orders), :bad :failed}
                               (join fetch-user fetch-orders) {:ok render, :error :failed}
                               render                         {:ok :done})
                       '(passes render {:ok (fn [v] (dissoc v :count))}))]
      (is (re-find #"`passes render` gives a fn for :ok, but `render` routes that edge in its own code"
                   (str (static-error s)))))))


(deftest update-keeps-the-shape-it-reads
  ;; writ-c7d.21: inv-tick's tick passes on (update s :n dec), which was Any, so with no ann
  ;; tick had no carrier and the invariant's obligations at it were unstated
  (is (= '{:n Int} (iface/type-of '(update s :n dec) '{s {:n Int}})))
  (is (= '{:n Int :m String} (iface/type-of '(update s :n + 2) '{s {:n Nat :m String}})))
  (is (= '{:n String} (iface/type-of '(update s :n str) '{s {:n Int}})))
  (is (= 'Any (iface/type-of '(update s :n dec) '{s Any})))
  (require 'writ.spec-demo.inv-tick-unannotated-spec)
  (let [s 'writ.spec-demo.inv-tick-unannotated-spec
        e (get @spec/registry s)]
    (is (= '{:n Int} (get-in (bh/edge-shapes (bh/law-ctx e)) [:in 'tick])))
    (let [inv (first (:invariants (spec/check s {:seed 42 :adequacy false :cache false})))]
      (is (= [] (:unstated inv)))
      (is (contains? #{:tested :proved} (:verdict inv)) (pr-str inv)))))

;; --- what a step hands a join (writ-s87.23) ----------------------------------------------

(defn- order-count [entry & more]
  (apply load-spec (list 'spec 'writ.spec-demo.order-count {:in '{:user-id Int}
                                                            :out '{:done {:name String, :count Int}
                                                                   :failed {:error Keyword}}
                                                            :entry entry})
         '(graph start                          {:ok (all fetch-user fetch-orders), :bad :failed}
                 (join fetch-user fetch-orders) {:ok render, :error :failed}
                 render                         {:ok :done})
         more))

(def ^:private count-passes '(passes fetch-orders {:ok (fn [os] (count os))}))

(defn- law-of [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(deftest passes-on-an-edge-into-a-join
  (testing "the driver hands the join what the fn makes, and the laws after the join compose through it"
    (require 'writ.spec-demo.order-count-spec)
    (let [r (spec/check 'writ.spec-demo.order-count-spec {:seed 42 :adequacy false})]
      (is (:ok r) (:message r))
      (is (= :proved (:status (law-of r 'order-count:fetch-orders:ok#passes))) (:message r))
      (is (= :proved (:status (law-of r 'order-count:render:ok:out))) (:message r))))
  (testing "the plan shows it"
    (is (str/includes? (spec/plan 'writ.spec-demo.order-count-spec)
                       ":ok -> fetch-user&fetch-orders, passing on (count os), os its value")))
  (testing "writ.run hands the join what the fn makes"
    (require 'writ.run)
    (is (= [:done {:name "Ada" :count 1}] ((resolve 'writ.run/run) 'writ.spec-demo.order-count {} {:user-id 1}))))
  (testing "a driver that hands the join the orders as they are is refused"
    (require 'writ.spec-demo.order-count-raw-spec)
    (let [r (spec/check 'writ.spec-demo.order-count-raw-spec {:seed 42 :adequacy false})]
      (is (not (:ok r)))
      (is (= :failed (:status (law-of r 'order-count:fetch-orders:ok#passes))) (:message r))))
  (testing "and one that hands it other than the fn makes"
    (require 'writ.spec-demo.order-count-off-spec)
    (let [r (spec/check 'writ.spec-demo.order-count-off-spec {:seed 42 :adequacy false})]
      (is (not (:ok r)))
      (is (= :failed (:status (law-of r 'order-count:fetch-orders:ok#passes))) (:message r))))
  (testing "without `passes`, handing the join the count alters the step's value"
    (is (re-find #"`run` passes `render` \[uv \(count ov\)\], which alters the outcome value of \(fetch-user v\)"
                 (str (static-error (order-count 'run))))))
  (testing "where a step starts the join's steps in its own code, nothing applies the fn"
    (let [s (load-spec '(spec writ.spec-demo.profile-page-steps {:in {:user-id Int} :out {:done Any, :failed Any}})
                       '(graph start                          {:ok (all fetch-user fetch-orders), :bad :failed}
                               (join fetch-user fetch-orders) {:ok render, :error :failed}
                               render                         {:ok :done})
                       count-passes)]
      (is (re-find #"`passes fetch-orders` says what `fetch-orders` hands the join, but `start` starts the join's steps"
                   (str (static-error s)))))))

(deftest passes-into-a-join-with-its-combination
  (require 'writ.spec-demo.order-count-partial-spec)
  (testing "a fn per outcome, each held of the driver where the step gives it"
    (let [r (spec/check 'writ.spec-demo.order-count-partial-spec {:seed 42 :adequacy false})]
      (is (:ok r) (:message r))
      (is (every? #(= :proved (:status (law-of r %)))
                  '[order-count-partial:fetch-orders:ok#passes.1 order-count-partial:fetch-orders:error#passes.1])
          (:message r))))
  (testing "the vector the join passes on holds what each outcome's edge passes, not the first edge's"
    (let [s 'writ.spec-demo.order-count-partial-spec
          e (get @spec/registry s)
          ctx (bh/law-ctx e)
          j 'fetch-user&fetch-orders
          value (:value (bjoin/join-outcome e #(bh/outcome-hop ctx %1 %2) j :partial))
          f (binding [*ns* (the-ns s)] (eval (list 'fn '[u o] (value '[u o]))))]
      (is (= [{:name "Ada"} 0] (f [:ok {:name "Ada"}] [:error {:error :no-orders}])))
      (is (= [{:name "Ada"} 2] (f [:ok {:name "Ada"}] [:ok [1 2]])))))
  (testing "writ.run passes on what each edge passes"
    (require 'writ.run)
    (is (= [:done {:name "Bob" :count 0}]
           ((resolve 'writ.run/run) 'writ.spec-demo.order-count-partial {} {:user-id 2})))))
