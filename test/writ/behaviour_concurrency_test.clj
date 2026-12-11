(ns writ.behaviour-concurrency-test
  "Steps that run at once: `(all a b)` and `(any a b)` as an edge's
  target, and `(join a b)`, the step that waits for the steps `all`
  started and combines their outcomes."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.temporal :as temporal]
            [writ.spec.returns :as returns]
            [writ.spec.surface :refer [registry]]
            [writ.trace :as trace]))

(def ^:private n (atom 0))

(def ^:private header
  '(spec writ.spec-demo.profile-page
     {:in  {:user-id Int}
      :out {:done Any, :failed Any}}))

(defn- load-spec
  "A fresh spec namespace holding forms; its name."
  [& forms]
  (let [nm (symbol (str "writ.behaviour-concurrency-test.s" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'ann ~'before ~'never ~'once
                                                      ~'ensures ~'outcomes]]))
                 ~@forms)))
    nm))

(defn- load-error
  "The message loading forms fails with, or nil."
  [& forms]
  (try (apply load-spec forms) nil (catch Throwable e (ex-message e))))

(defn- entry-of
  "The registry entry of a fresh spec of forms."
  [& forms]
  (let [nm (apply load-spec forms)]
    (get @registry nm)))

(defn- errors-of
  "The static errors of the spec forms make, by the graph alone."
  [& forms]
  (bh/spec-errors (apply entry-of forms) {}))

(def ^:private page-graph
  '(graph
     start                          {:ok (all fetch-user fetch-orders), :bad :failed}
     (join fetch-user fetch-orders) {:ok render, :error :failed}
     render                         {:ok :done}))

;; --- the form ----------------------------------------------------------------------

(deftest a-join-is-a-step-of-the-graph
  (let [e (entry-of header page-graph)]
    (testing "the steps a join names take their outcomes to it; they have no edges of their own"
      (is (= '[[start {:ok (all fetch-user fetch-orders), :bad :failed}]
               [fetch-user {:ok fetch-user&fetch-orders, :error fetch-user&fetch-orders}]
               [fetch-orders {:ok fetch-user&fetch-orders, :error fetch-user&fetch-orders}]
               [fetch-user&fetch-orders {:ok render, :error :failed}]
               [render {:ok :done}]]
             (:behaviour-graph e))))
    (is (= '{fetch-user&fetch-orders {:members [fetch-user fetch-orders] :combine nil}}
           (:behaviour-joins e)))
    (is (= '#{start fetch-user fetch-orders render} (bgraph/step-fns e)))
    (is (empty? (bh/spec-errors e {})))))

(deftest a-join-may-give-its-combination
  (let [e (entry-of header
                          '(graph
                             start {:ok (all fetch-user fetch-orders), :bad :failed}
                             (join [fetch-user fetch-orders] {:ok [:ok :ok], :partial [:ok :error]})
                             {:ok render, :partial render}
                             render {:ok :done}))]
    (testing "each step's outcomes are the ones its column of the combination names"
      (is (= '{:ok fetch-user&fetch-orders} (get (into {} (:behaviour-graph e)) 'fetch-user)))
      (is (= '{:ok fetch-user&fetch-orders, :error fetch-user&fetch-orders}
             (get (into {} (:behaviour-graph e)) 'fetch-orders))))
    (is (= '{:ok #{[:ok :ok]}, :partial #{[:ok :error]}}
           (get-in e [:behaviour-joins 'fetch-user&fetch-orders :combine])))
    (is (empty? (bh/spec-errors e {})))))

(deftest the-forms-are-checked-as-they-load
  (testing "all and any start two steps or more, each named once"
    (is (re-find #"`\(all fetch-user\)` starts two steps or more"
                 (load-error header '(graph start {:ok (all fetch-user)}))))
    (is (re-find #"`\(any a a\)` names `a` twice"
                 (load-error header '(graph start {:ok (any a a)}))))
    (is (re-find #"`\(all a :done\)`: a step it starts is a fn's name, had :done"
                 (load-error header '(graph start {:ok (all a :done)})))))
  (testing "a join names two steps or more"
    (is (re-find #"`\(join a\)` joins two steps or more"
                 (load-error header '(graph start {:ok (all a b)} (join a) {:ok :done})))))
  (testing "a joined step has no edges of its own"
    (is (re-find #"`fetch-user` is joined by `\(join fetch-user fetch-orders\)`, which takes its outcomes"
                 (load-error header '(graph start {:ok (all fetch-user fetch-orders)}
                                            fetch-user {:ok :done}
                                            (join fetch-user fetch-orders) {:ok :done})))))
  (testing "the default combination is :ok when every step gives :ok, so the join maps :ok"
    (is (re-find #"`\(join a b\)` gives :ok when every step it joins gives :ok, so it maps :ok"
                 (load-error header '(graph start {:ok (all a b)} (join a b) {:error :failed})))))
  (testing "a combination names the join's outcomes, each by one outcome of every step"
    (is (re-find #"`\(join \[a b\] \.\.\.\)` maps :bad, which its combination does not give"
                 (load-error header '(graph start {:ok (all a b)}
                                            (join [a b] {:ok [:ok :ok]}) {:ok :done, :bad :failed}))))
    (is (re-find #"`\(join \[a b\] \.\.\.\)`: :ok is \[:ok\], but the join has 2 steps"
                 (load-error header '(graph start {:ok (all a b)} (join [a b] {:ok [:ok]}) {:ok :done}))))
    (is (re-find #"leaves out \[:error :ok\]"
                 (load-error header '(graph start {:ok (all a b)}
                                            (join [a b] {:ok [:ok :ok], :bad #{[:error :error] [:ok :error]}})
                                            {:ok :done, :bad :failed}))))
    (is (re-find #"\[:ok :ok\] is both :any and :ok"
                 (load-error header '(graph start {:ok (all a b)}
                                            (join [a b] {:ok [:ok :ok], :any [_ _]})
                                            {:ok :done, :any :failed}))))))

;; --- proper completion -----------------------------------------------------------------

(deftest every-branch-reaches-its-join
  (testing "a branch that ends the run before the join"
    (is (some #(re-find #"step `load-orders`, on the branch `\(all fetch-user load-orders\)` starts at `load-orders`, sends :error to :failed; every branch must reach its join" %)
              (errors-of header '(graph start {:ok (all fetch-user load-orders)}
                                        load-orders {:ok fetch-orders, :error :failed}
                                        (join fetch-user fetch-orders) {:ok :done, :error :failed})))))
  (testing "a branch may take several steps to its join"
    (is (empty? (errors-of header '(graph start {:ok (all fetch-user load-orders)}
                                          load-orders {:ok fetch-orders}
                                          (join fetch-user fetch-orders) {:ok :done, :error :failed})))))
  (testing "a branch that never reaches its join"
    (is (some #(re-find #"the branch `\(all fetch-user load-orders\)` starts at `load-orders` reaches no join from `load-orders`: it loops load-orders -> load-orders" %)
              (errors-of header '(graph start {:ok (all fetch-user load-orders)}
                                        load-orders {:ok load-orders}
                                        (join fetch-user fetch-orders) {:ok :done, :error :failed})))))
  (testing "branches that reach the same step of the join"
    (is (some #(re-find #"`\(join a b\)` joins `b`, which no branch of `\(all a c\)` reaches" %)
              (errors-of header '(graph start {:ok (all a c)}
                                        c {:ok a}
                                        (join a b) {:ok :done, :error :failed})))))
  (testing "a join no all starts"
    (is (some #(re-find #"`\(join a b\)` joins steps no `\(all \.\.\.\)` starts" %)
              (errors-of header '(graph start {:ok a}
                                        (join a b) {:ok :done})))))
  (testing "a step on a branch reached from outside it"
    (is (some #(re-find #"step `fetch-orders` is on the branch `\(all fetch-user fetch-orders\)` starts at `fetch-orders`, but `start` leads to it from outside the branch" %)
              (errors-of header '(graph start {:ok (all fetch-user fetch-orders), :bad fetch-orders}
                                        (join fetch-user fetch-orders) {:ok :done, :error :failed})))))
  (testing "any continues with the first to finish, so its branches are joined by none"
    (is (some #(re-find #"`\(join a b\)` joins `a`, which `\(any a b\)` starts; any continues with the first step to finish, and only all is joined" %)
              (errors-of header '(graph start {:ok (any a b)}
                                        (join a b) {:ok :done, :error :failed}))))
    (is (empty? (errors-of header '(graph start {:ok (any a b)}
                                          a {:ok :done, :error :failed}
                                          b {:ok :done, :error :failed})))))
  (testing "no steps at once inside a branch"
    (is (some #(re-find #"`\(all c d\)` starts steps at once inside the branch" %)
              (errors-of header '(graph start {:ok (all a b)}
                                        a {:ok (all c d)}
                                        (join c d) {:ok x}
                                        x {:ok y}
                                        (join y b) {:ok :done, :error :failed}))))))

(deftest step-laws-and-outcomes-name-no-join
  (is (some #(re-find #"`ensures fetch-user&fetch-orders`: `fetch-user&fetch-orders` is a join" %)
            (bgraph/graph-errors (entry-of header page-graph '(ensures fetch-user&fetch-orders (fn [s s'] true)))
                                 #{}))))

;; --- the code: what it does with the results, not how it schedules them -----------------

(deftest scheduling-is-read-away
  (testing "futures, pmap, pcalls, pvalues and core.async read as the calls they run"
    (is (= '(let [u (do (f x)) v (g x)] [u v])
           (returns/unscheduled 'clojure.core '(let [u (future (f x)) v (deref (future-call (fn [] (g x))))] [@u v]))))
    (is (= '(map (fn [s] (s x)) [f g])
           (returns/unscheduled 'clojure.core '(pmap (fn [s] (s x)) [f g]))))
    (is (= '(vector (f) (g)) (returns/unscheduled 'clojure.core '(pcalls f g))))
    (is (= '(vector a b) (returns/unscheduled 'clojure.core '(pvalues a b))))
    (is (= '(map identity xs) (returns/unscheduled 'clojure.core '(map deref xs))))
    (is (= '(do (f x)) (returns/unscheduled 'clojure.core.async '(clojure.core.async/<!! (clojure.core.async/thread (f x))))))
    (testing "for the static check, every channel of alts!! is read, the first's value taken"
      ;; regression: only the first channel's code was read, so a wrong call in another went unseen
      (require 'writ.spec-demo.mirror)
      (is (= '[(do (do (g x)) (do (f x))) nil]
             (returns/unscheduled 'writ.spec-demo.mirror '(async/alts!! [(async/thread (f x)) (async/thread (g x))])))))
    (testing "a deref with a timeout may give its default, so it is not read as the value"
      ;; regression: (deref f 10 :late) was read as f's value
      (is (= '(deref (do (f x)) 10 :late) (returns/unscheduled 'clojure.core '(deref (future (f x)) 10 :late)))))
    (testing "a quoted form is left as it is"
      (is (= ''(future x) (returns/unscheduled 'clojure.core ''(future x))))))
  (testing "futures that deliver to one promise, then a deref of it, race"
    (is (= (list 'let ['p (list (quote writ.spec.returns/first-delivered) '(f x) '(g x))] '(let [r p] r))
           (returns/unscheduled 'clojure.core '(let [p (promise)]
                                                 (future (deliver p (f x)))
                                                 (future (deliver p (g x)))
                                                 (let [r @p] r))
                                {:race? true})))
    (testing "as bindings, the deref in a later one"
      (is (= (list 'let ['a 1 '_ nil '_ nil 'p (list (quote writ.spec.returns/first-delivered) '(f a) '(g a)) 'r 'p] 'r)
             (returns/unscheduled 'clojure.core '(let [a 1
                                                       p (promise)
                                                       _ (future (deliver p (f a)))
                                                       _ (future (deliver p (g a)))
                                                       r (deref p)]
                                                   r)
                                  {:race? true}))))
    (testing "for the static check, every delivery is read, the first the value"
      (is (= '(let [p (do (g x) (f x))] (let [r p] r))
             (returns/unscheduled 'clojure.core '(let [p (promise)]
                                                   (future (deliver p (f x)))
                                                   (future (deliver p (g x)))
                                                   (let [r @p] r))))))
    (testing "what is not such a race is left as it is"
      (doseq [f '[;; delivered in order, not at once: the first always wins
                  (let [p (promise)] (deliver p (f x)) (future (deliver p (g x))) @p)
                  ;; read twice
                  (let [p (promise)] (future (deliver p (f x))) (future (deliver p (g x))) [@p @p])
                  ;; read before a delivery
                  (let [p (promise) r @p] (future (deliver p (f x))) r)
                  ;; delivered where it is not seen
                  (let [p (promise)] (future (deliver p (f x))) (h p) @p)
                  ;; a deref with a timeout
                  (let [p (promise)] (future (deliver p (f x))) (deref p 10 nil))
                  ;; a delivery that reads what a later binding rebinds
                  (let [p (promise) _ (future (deliver p (f x))) x 2] @p)]]
        (let [u (returns/unscheduled 'clojure.core f {:race? true})
              syms (set (filter symbol? (tree-seq coll? seq u)))]
          (is (not (contains? syms (quote writ.spec.returns/first-delivered))) (pr-str f))
          (is (contains? syms 'deliver) (pr-str f))))))
  (testing "a collection the code shows is mapped over item by item"
    (is (= '[(f x) (g x)]
           (:closed (first (returns/returns-of '(fn [x] (vec (map (fn [s] (s x)) [f g]))))))))))

(defn- check
  ([spec-ns] (check spec-ns {}))
  ([spec-ns opts] (spec/check spec-ns (merge {:seed 42 :adequacy false :prove false} opts))))

(defn- law [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(deftest the-join-is-read-from-the-code-however-it-schedules
  (doseq [t '[writ.spec-demo.profile-page writ.spec-demo.profile-page-async writ.spec-demo.profile-page-pmap
              writ.spec-demo.profile-page-seq]]
    (testing (str t)
      (is (= {:ok true} (:static (check 'writ.spec-demo.profile-page-spec {:target t})))))))

(deftest the-code-must-do-what-the-join-says
  (testing "rendering where the join fails"
    (is (re-find #"`run` passes on \[uv ov\] to `render`, every step's value, where `\(join fetch-user fetch-orders\)` may give :error, which passes on the value of the first step it joins that is not :ok"
                 (:error (:static (check 'writ.spec-demo.profile-page-spec {:target 'writ.spec-demo.profile-page-lost}))))))
  (testing "failing with another step's value"
    (is (re-find #"`run` passes on uv, the value of `fetch-user`, where `\(join fetch-user fetch-orders\)` may give :error from \[:ok :error\]"
                 (:error (:static (check 'writ.spec-demo.profile-page-spec {:target 'writ.spec-demo.profile-page-swap}))))))
  (testing "a combination: the code's routes by the outcomes it gives"
    (is (= {:ok true} (:static (check 'writ.spec-demo.profile-page-partial-spec))))))

(deftest a-step-after-a-join-composes-through-it
  (let [r (check 'writ.spec-demo.profile-page-spec)]
    (is (:ok r))
    (is (empty? (:behaviour-notes r)))
    (testing "the joined steps range over what start passes on, and give the join's outcomes"
      (is (= :tested (:status (law r 'profile-page:fetch-user))))
      (is (nil? (law r 'profile-page:fetch-user:error)) "a step the join combines by default need not give each"))
    (testing "the join's edges, each given by some input"
      (is (= :witnessed (:status (law r 'profile-page:fetch-user&fetch-orders:ok))))
      (is (= :witnessed (:status (law r 'profile-page:fetch-user&fetch-orders:error))))
      (is (= :tested (:status (law r 'profile-page:fetch-user&fetch-orders:error:out)))))
    (testing "render's law runs both fetches on start's value and renders their values"
      (let [p (pr-str (:prop (first (filter #(= 'profile-page:render (:name %))
                                            (bh/behaviour-laws 'writ.spec-demo.profile-page-spec
                                                               (get @registry 'writ.spec-demo.profile-page-spec))))))]
        (is (str/includes? p "(fetch-user f__1)"))
        (is (str/includes? p "(fetch-orders f__1)"))
        (is (str/includes? p "[(nth m__1_0 1) (nth m__1_1 1)]"))
        (is (not (str/includes? p "brun")))))
    (is (= :tested (:status (law r 'profile-page:render))))))

(deftest a-combination-gives-each-steps-outcomes
  (let [r (check 'writ.spec-demo.profile-page-partial-spec)]
    (is (:ok r))
    (is (= :witnessed (:status (law r 'profile-page-partial:fetch-orders:error))))
    (is (= :witnessed (:status (law r 'profile-page-partial:fetch-user&fetch-orders:partial))))
    (is (= :tested (:status (law r 'profile-page-partial:render))))))

;; --- runs: walked, and read in every order the steps may run in ---------------------------

(deftest a-walk-runs-the-branches-and-joins-them
  (let [m (#'brun/machine-of 'writ.spec-demo.profile-page-spec (get @registry 'writ.spec-demo.profile-page-spec) #{})
        [w :as ws] (brun/walks m {:user-id 1})]
    (is (= 1 (count ws)))
    (is (= '[[start :ok] [fetch-user :ok] [fetch-orders :ok] [fetch-user&fetch-orders :ok] [render :ok]] (:visits w)))
    (is (= [:done {:name "Ada" :count 1}] (:end w)))
    (testing "the join fails with the first step that is not :ok, and passes on its value"
      (is (= [:failed {:error :no-orders}] (:end (brun/walk m {:user-id 2}))))
      (is (= [:failed {:error :no-user}] (:end (brun/walk m {:user-id 3})))))
    (testing "the trace keeps the branches apart, so each order is read"
      (is (= 6 (count (temporal/interleavings (:trace w))))))))

(deftest patterns-range-over-every-order
  (testing "what holds whatever order the branches run in"
    (let [r (check 'writ.spec-demo.profile-page-runs-spec)]
      (is (:ok r))
      (is (some #(re-find #"profile-page#before.*holds over the graph" %) (:behaviour-notes r)))
      (is (some #(re-find #"profile-page#leads-to.*holds over the graph" %) (:behaviour-notes r)))
      (testing "a value pattern, composed over every order the branches may run in, so it may be proved"
        (is (= :tested (:status (law r 'profile-page#never))))
        (is (not-any? #(re-find #"profile-page#never" %) (:behaviour-notes r)) (pr-str (:behaviour-notes r)))
        (let [l (first (filter #(= 'profile-page#never (:name %))
                               (bh/behaviour-laws 'writ.spec-demo.profile-page-runs-spec
                                                  (get @registry 'writ.spec-demo.profile-page-runs-spec))))
              p (pr-str (:prop l))]
          (is (nil? (:walked l)))
          (is (not (str/includes? p "brun")) p)
          (is (str/includes? p "(fetch-user ") p)
          (is (str/includes? p "(fetch-orders ") p))
        (is (= :proved (:status (law (check 'writ.spec-demo.profile-page-runs-spec {:prove true}) 'profile-page#never)))))))
  (testing "an order the branches may run in breaks it"
    (let [r (check 'writ.spec-demo.profile-page-order-spec)]
      (is (not (:ok r)))
      (is (= :failed (:status (law r 'profile-page#before))))
      (testing "the failure shows the order that breaks it"
        (is (re-find #"start :ok -> fetch-orders starts -> fetch-user :ok -> fetch-orders :ok .* \(one order the steps run at once may take\)"
                     (trace/show (:run (law r 'profile-page#before)))))
        (is (= :counterexample (get-in (law r 'profile-page#before) [:run :meta :kind])))
        (is (true? (get-in (law r 'profile-page#before) [:run :meta :order])))))))

;; --- any: the first to finish goes on --------------------------------------------------

(deftest any-goes-on-with-the-first-to-finish
  (testing "a race of alts!! is read as each step finishing first in turn"
    (let [r (check 'writ.spec-demo.mirror-spec)]
      (is (:ok r))
      (is (= :witnessed (:status (law r 'mirror:mirror-b:found))))
      (is (= :tested (:status (law r 'mirror:mirror-b:found:out))))))
  (testing "a race of futures delivering to one promise is read as alts!! is"
    (let [r (check 'writ.spec-demo.mirror-spec {:target 'writ.spec-demo.mirror-promise})]
      (is (:ok r) (:message r))
      (is (= :witnessed (:status (law r 'mirror-promise:mirror-a:found))))
      (is (= :witnessed (:status (law r 'mirror-promise:mirror-b:missing))))))
  (testing "a promise one step is delivered to before the other starts is no race"
    (is (re-find #"in `run` is effect code"
                 (str (:error (:static (check 'writ.spec-demo.mirror-spec {:target 'writ.spec-demo.mirror-promise-first})))))))
  (testing "code that never goes on from one of the steps any starts"
    (is (re-find #"the graph sends ask's :ok to \(any mirror-a mirror-b\), but no path of `run` does"
                 (:error (:static (check 'writ.spec-demo.mirror-spec {:target 'writ.spec-demo.mirror-first}))))))
  (testing "a pattern over a race is composed for each step finishing first"
    (require 'writ.spec-demo.mirror-runs-spec)
    (let [r (check 'writ.spec-demo.mirror-runs-spec {:prove true})
          ls (bh/behaviour-laws 'writ.spec-demo.mirror-runs-spec (get @registry 'writ.spec-demo.mirror-runs-spec))]
      (is (:ok r) (:message r))
      (doseq [nm '[mirror#never mirror#once]
              :let [l (first (filter #(= nm (:name %)) ls))]]
        (is (nil? (:walked l)) (str nm))
        (is (not (str/includes? (pr-str (:prop l)) "brun")) (str nm))
        (is (contains? #{:proved :tested} (:status (law r nm))) (str nm)))))
  (testing "a walk goes on from each step in turn"
    (let [m (#'brun/machine-of 'writ.spec-demo.mirror-spec (get @registry 'writ.spec-demo.mirror-spec) #{})]
      (is (= [[:served {:body "from a"}] [:served {:body "from b"}]]
             (map :end (brun/walks m {:path 2}))))
      (is (= [[:failed {:error :not-on-a}] [:failed {:error :not-on-b}]]
             (map :end (brun/walks m {:path 101})))))))

;; --- the plan and the diagram ------------------------------------------------------------

(deftest the-plan-shows-the-join
  (let [p (spec/plan 'writ.spec-demo.profile-page-spec)]
    (is (str/includes? p ":ok -> (all fetch-user fetch-orders)"))
    (is (str/includes? p "fetch-user  fn `fetch-user`, a step (join fetch-user fetch-orders) waits for"))
    (is (str/includes? p "fetch-user&fetch-orders  the join (join fetch-user fetch-orders), which has no code"))
    (is (str/includes? p "outcomes: its steps' combined: :ok when fetch-user and fetch-orders each give :ok, else the first other outcome"))
    (is (str/includes? p "laws over what start passes on, each step it joins run on it"))
    (is (str/includes? p "profile-page:fetch-user&fetch-orders:ok         some input gives :ok")))
  (testing "a combination"
    (is (str/includes? (spec/plan 'writ.spec-demo.profile-page-partial-spec)
                       "by its combination, :error when they give [:error _], :ok when they give [:ok :ok] and :partial when they give [:ok :error]"))))

(deftest the-diagram-forks-and-joins
  (let [d (spec/mermaid 'writ.spec-demo.profile-page-spec)]
    (is (str/includes? d "state fetch_user_fetch_orders <<join>>"))
    (is (str/includes? d "state all_start_ok <<fork>>"))
    (is (str/includes? d "start --> all_start_ok : ok"))
    (is (str/includes? d "all_start_ok --> fetch_orders"))
    (is (str/includes? d "fetch_user_fetch_orders --> render : ok")))
  (is (str/includes? (spec/mermaid 'writ.spec-demo.mirror-spec) "state any_ask_ok <<choice>>")))

(deftest a-branch-of-all-runs-fns
  (is (some #(re-find #"step `app.payment`, on the branch `\(all fetch-user app.payment\)` starts at `app.payment`, is a spec" %)
            (errors-of header '(graph start {:ok (all fetch-user app.payment)}
                                      app.payment {:paid fetch-orders}
                                      (join fetch-user fetch-orders) {:ok :done, :error :failed})))))

(deftest a-test-of-a-steps-tag-keeps-its-paths-when-its-outcomes-are-not-given
  ;; regression: read with no :outcomes, a case on a step's tag left that
  ;; step no outcome on each arm, and dropped every path through it
  (let [ps (returns/returns-of '(fn [x] (case (nth (other x) 0 nil) :a [:yes 1] :b [:no 2])))]
    (is (= 2 (count ps))))
  (let [defns (returns/forms-defns 'user '[(defn other [x] [:a x])
                                           (defn f [x] (case (nth (other x) 0 nil) :a [:yes 1] :b [:no 2]))])]
    (is (= #{:yes :no} (set (map :tag (returns/step-returns 'user 'f defns {:steps '#{other}}))))))
  (testing "a step that starts steps at once and drops the join"
    (let [err (:error (:static (check 'writ.spec-demo.profile-page-spec {:target 'writ.spec-demo.profile-page-chain})))]
      (is (str/includes? err "the graph sends `(join fetch-user fetch-orders)`'s :ok to `render`, but `start`, which starts the steps it joins, does not call it with what it passes on") err)
      (is (str/includes? err "the graph sends `(join fetch-user fetch-orders)`'s :error to :failed, but no path of `start`, which starts the steps it joins, gives it") err))))

;; --- where the steps call each other ---------------------------------------------------

(deftest a-step-may-run-the-join-itself
  (let [r (check 'writ.spec-demo.profile-page-spec {:target 'writ.spec-demo.profile-page-steps})]
    (is (:ok r) (:message r))
    (testing "start's run ends in its own outcomes, the join's, or render's"
      (is (= :tested (:status (law r 'profile-page-steps:start)))))
    (testing "the join's edges, each taken by a path of start's code"
      (is (= :witnessed (:status (law r 'profile-page-steps:fetch-user&fetch-orders:ok))))
      (is (= :witnessed (:status (law r 'profile-page-steps:fetch-user&fetch-orders:error))))
      (is (= :tested (:status (law r 'profile-page-steps:fetch-user&fetch-orders:error:out)))))
    (testing "render's laws compose through start's call of it"
      (is (= :tested (:status (law r 'profile-page-steps:render))))
      (let [p (pr-str (:prop (first (filter #(= 'profile-page-steps:render (:name %))
                                            (bh/behaviour-laws 'writ.spec-demo.profile-page-spec
                                                               (assoc (get @registry 'writ.spec-demo.profile-page-spec)
                                                                      :target 'writ.spec-demo.profile-page-steps))))))]
        (is (str/includes? p "(render ") p)
        (is (not (str/includes? p "brun")) p))))
  (testing "what start passes on must be what the join passes on"
    (is (re-find #"step `start` passes `render` \[ov uv\], which is not what `\(join fetch-user fetch-orders\)` passes on"
                 (:error (:static (check 'writ.spec-demo.profile-page-spec {:target 'writ.spec-demo.profile-page-steps-swap}))))))
  (testing "any, raced in a step's own code"
    (is (:ok (check 'writ.spec-demo.mirror-spec {:target 'writ.spec-demo.mirror-steps}))))
  (testing "a step that starts only some of the steps any races"
    ;; regression: where the steps call each other, an edge to (all ..) or (any ..) was never checked
    (is (re-find #"the graph sends ask's :ok to \(any mirror-a mirror-b\), but no path of `ask` calls `mirror-b`"
                 (:error (:static (check 'writ.spec-demo.mirror-spec {:target 'writ.spec-demo.mirror-steps-half})))))))

(deftest the-laws-after-a-join-are-kernel-checked
  (let [r (check 'writ.spec-demo.profile-page-spec {:seed 42 :adequacy false :kernel {:budget-ms 600000}})]
    (doseq [nm '[profile-page:fetch-user profile-page:fetch-user&fetch-orders:error:out
                 profile-page:render profile-page:render:ok:out]
            :let [l (law r nm)]]
      (is (= :kernel-checked (get-in l [:kernel :status])) (str nm " " (get-in l [:kernel :detail]))))
    (testing "an exists law is witnessed, not proved"
      (is (= :not-checked (get-in (law r 'profile-page:fetch-user&fetch-orders:ok) [:kernel :status]))))))
