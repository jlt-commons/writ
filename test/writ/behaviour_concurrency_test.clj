(ns writ.behaviour-concurrency-test
  "Steps that run at once: `(all a b)` and `(any a b)` as an edge's
  target, and `(join a b)`, the step that waits for the steps `all`
  started and combines their outcomes."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.returns :as returns]
            [writ.spec.surface :refer [registry]]))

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

(defn- errors-of
  "The static errors of the spec forms make, by the graph alone."
  [& forms]
  (let [e (get @registry (apply load-spec forms))]
    (bh/spec-errors e {})))

(def ^:private page-graph
  '(graph
     start                          {:ok (all fetch-user fetch-orders), :bad :failed}
     (join fetch-user fetch-orders) {:ok render, :error :failed}
     render                         {:ok :done}))

;; --- the form ----------------------------------------------------------------------

(deftest a-join-is-a-step-of-the-graph
  (let [e (get @registry (load-spec header page-graph))]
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
  (let [e (get @registry
               (load-spec header
                          '(graph
                             start {:ok (all fetch-user fetch-orders), :bad :failed}
                             (join [fetch-user fetch-orders] {:ok [:ok :ok], :partial [:ok :error]})
                             {:ok render, :partial render}
                             render {:ok :done})))]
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
            (bgraph/graph-errors (get @registry (load-spec header page-graph
                                                           '(ensures fetch-user&fetch-orders (fn [s s'] true))))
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
    (testing "a quoted form is left as it is"
      (is (= ''(future x) (returns/unscheduled 'clojure.core ''(future x))))))
  (testing "a collection the code shows is mapped over item by item"
    (is (= '[(f x) (g x)]
           (:closed (first (returns/returns-of '(fn [x] (vec (map (fn [s] (s x)) [f g]))))))))))
