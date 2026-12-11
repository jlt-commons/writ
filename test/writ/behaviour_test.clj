(ns writ.behaviour-test
  "Behaviour specs: a header with :in and :out, and a graph of steps whose
  outcomes lead to other steps or to the spec's own outcomes."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-run :as brun]))

(def ^:private n (atom 0))

(def ^:private onboarding-header
  '(spec writ.spec-demo.onboarding
     {:in  {:request {:user-id Int, :token String}}
      :out {:done Any, :error Any}}))

(defn- load-spec
  "A fresh spec namespace holding forms; its name."
  [& forms]
  (let [nm (symbol (str "writ.behaviour-test.s" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'ann]]))
                 ~@forms)))
    nm))

(defn- load-error
  "The message loading forms fails with, or nil."
  [& forms]
  (try (apply load-spec forms) nil (catch Throwable e (ex-message e))))

(defn- static-error
  "What the static check of the spec forms make says, or nil."
  [& forms]
  (let [r (spec/check (apply load-spec forms) {:seed 42 :adequacy false :prove false})]
    (when-not (:ok (:static r)) (:error (:static r)))))

(defn- law [r nm] (first (filter #(= nm (:law %)) (:laws r))))

;; --- the forms ----------------------------------------------------------------

(deftest the-header-takes-a-doc-and-an-interface
  (let [nm (load-spec '(spec writ.spec-demo.onboarding "Sign a user up."
                         {:in {:request Any} :out {:done Any} :test false})
                      '(graph parse-request {:ok :done}))
        e (get @spec/registry nm)]
    (is (= 'writ.spec-demo.onboarding (:target e)))
    (is (= "Sign a user up." (:doc e)))
    (is (= '{:request Any} (:in e)))
    (is (= '[[parse-request {:ok :done}]] (:behaviour-graph e)))))

(deftest the-header-interface-is-checked
  (is (re-find #":in takes a map of keywords to types"
               (load-error '(spec writ.spec-demo.onboarding {:in [:request]}))))
  (is (re-find #":out takes a map of outcome keywords to shapes"
               (load-error '(spec writ.spec-demo.onboarding {:out {"done" Any}})))))

(deftest the-graph-form-is-checked-as-it-loads
  (testing "an entry is a step and a map of its outcomes"
    (is (re-find #"`parse-request` maps its outcomes to targets"
                 (load-error onboarding-header '(graph parse-request [:ok :done]))))
    (is (re-find #"takes a step and its outcome map"
                 (load-error onboarding-header '(graph parse-request)))))
  (testing "an outcome is a keyword, or a state's type"
    (is (re-find #"`parse-request` names an outcome by a keyword, or a state by its type, had \"ok\""
                 (load-error onboarding-header '(graph parse-request {"ok" :done})))))
  (testing "a step is given once"
    (is (re-find #"`parse-request` is given twice"
                 (load-error onboarding-header '(graph parse-request {:ok :done}
                                                       parse-request {:bad :error}))))))

(deftest concurrency-is-refused-for-now
  (is (re-find #"`\(all fetch-user fetch-orders\)`.*not supported yet"
               (load-error onboarding-header
                           '(graph start {:ok (all fetch-user fetch-orders)}))))
  (is (re-find #"`\(any fetch-user fetch-orders\)`.*not supported yet"
               (load-error onboarding-header
                           '(graph start {:ok (any fetch-user fetch-orders)}))))
  (is (re-find #"`\(join fetch-user fetch-orders\)`.*not supported yet"
               (load-error onboarding-header
                           '(graph (join fetch-user fetch-orders) {:ok :done})))))

;; --- the static checks ----------------------------------------------------------

(deftest a-step-names-a-fn-of-the-target
  (is (= "step `nope`: `writ.spec-demo.onboarding` defines no fn `nope`"
         (static-error onboarding-header '(graph parse-request {:ok nope :bad :error}
                                                 nope {:ok :done})))))

(deftest a-nested-step-names-a-behaviour-spec
  (is (re-find #"step `writ.spec-demo.nowhere`: no behaviour spec has `writ.spec-demo.nowhere` as its target"
               (static-error onboarding-header
                             '(graph parse-request {:ok writ.spec-demo.nowhere :bad :error}
                                     writ.spec-demo.nowhere {:done :done})))))

(deftest every-target-is-a-step-or-an-outcome
  (is (re-find #"step `parse-request` sends :ok to `validate`, which is neither a step nor an outcome in :out"
               (static-error onboarding-header '(graph parse-request {:ok validate :bad :error}))))
  (is (re-find #"step `parse-request` sends :ok to :finished, which is not an outcome in :out"
               (static-error onboarding-header '(graph parse-request {:ok :finished :bad :error})))))

(deftest every-outcome-of-the-spec-is-reached
  (is (re-find #"no edge reaches :done, an outcome in :out"
               (static-error onboarding-header '(graph parse-request {:ok :error :bad :error})))))

(deftest every-step-is-reached-and-can-finish
  (testing "a step the first step never leads to"
    (is (re-find #"step `fetch-profile` cannot be reached from `parse-request`, the first step"
                 (static-error onboarding-header
                               '(graph parse-request {:ok :done :bad :error}
                                       fetch-profile {:found :done})))))
  (testing "a step from which no outcome can be reached"
    (is (re-find #"from step `validate-session` no outcome in :out can be reached: it loops validate-session -> fetch-profile -> validate-session"
                 (static-error onboarding-header
                               '(graph parse-request {:ok validate-session :bad :error}
                                       validate-session {:authorized fetch-profile}
                                       fetch-profile {:found validate-session}))))))

(deftest the-graph-is-checked-before-the-code
  (testing "with no source for the target, the checks that need no code still run"
    (let [r (spec/check (load-spec '(spec writ.behaviour-test.unwritten
                                      {:in {:seat Int} :out {:booked Any :refused Any} :test false})
                                   '(graph reserve {:held pay, :taken :refused}
                                           pay     {:paid :booked, :short :refused}
                                           audit   {:ok :booked}))
                        {:seed 42})]
      (is (:no-code r))
      (is (not (:spec-ok r)))
      (is (str/includes? (:message r) "step `audit` cannot be reached from `reserve`, the first step")
          (:message r))))
  (testing "a law may call a step, which needs no ann"
    (let [r (spec/check (load-spec '(spec writ.behaviour-test.unwritten
                                      {:in {:seat Int} :out {:booked Any :refused Any} :test false})
                                   '(graph reserve {:held pay, :taken :refused}
                                           pay     {:paid :booked, :short :refused})
                                   '(writ.spec/law pay-keeps-the-seat
                                      (forall [o {:seat Int}]
                                        (= (:seat o) (:seat (second (pay o)))))))
                        {:seed 42})]
      (is (:no-code r))
      (is (:spec-ok r) (:message r))))
  (testing "a sound graph is no problem"
    (let [r (spec/check (load-spec '(spec writ.behaviour-test.unwritten
                                      {:in {:seat Int} :out {:booked Any :refused Any} :test false})
                                   '(graph reserve {:held pay, :taken :refused}
                                           pay     {:paid :booked, :short :refused}))
                        {:seed 42})]
      (is (:no-code r))
      (is (:spec-ok r) (:message r)))))

(deftest a-spec-may-not-contain-itself
  (testing "directly"
    (is (re-find #"`writ.spec-demo.onboarding` contains itself: writ.spec-demo.onboarding -> writ.spec-demo.onboarding"
                 (static-error onboarding-header
                               '(graph parse-request {:ok writ.spec-demo.onboarding :bad :error}
                                       writ.spec-demo.onboarding {:done :done :error :error})))))
  (testing "through another spec"
    (let [r (spec/check 'writ.spec-demo.nest-a-spec {:seed 42 :adequacy false :prove false})]
      (is (not (:ok r)))
      (is (re-find #"`writ.spec-demo.nest-a` contains itself: writ.spec-demo.nest-a -> writ.spec-demo.nest-b -> writ.spec-demo.nest-a"
                   (:error (:static r)))
          (:message r)))))

(deftest a-nested-step-maps-exactly-its-specs-outcomes
  (let [err (static-error '(spec writ.spec-demo.enrol
                             {:in {:request {:user-id Int, :token String}} :out {:enrolled Any :refused Any}})
                          '(graph writ.spec-demo.onboarding {:done seat, :oops :refused}
                                  seat {:seated :enrolled, :full :refused}))]
    (is (re-find #"step `writ.spec-demo.onboarding` maps :oops, which is not an outcome of `writ.spec-demo.onboarding` \(:done, :error\)" err))
    (is (re-find #"step `writ.spec-demo.onboarding` leaves out :error, an outcome of `writ.spec-demo.onboarding`" err))))

;; --- the laws -------------------------------------------------------------------

(deftest the-onboarding-spec-holds
  (let [r (spec/check 'writ.spec-demo.onboarding-spec {:seed 42})]
    (is (:ok r) (:message r))
    (testing "a law per step that its result is one of its outcomes, and one per edge that it is taken"
      (is (= '#{onboarding:parse-request onboarding:parse-request:ok onboarding:parse-request:bad
                onboarding:validate-session onboarding:validate-session:authorized
                onboarding:validate-session:unauthorized
                onboarding:fetch-profile onboarding:fetch-profile:found onboarding:fetch-profile:not-found
                ;; each edge to an outcome of the spec, that what it carries has :out's shape
                onboarding:parse-request:bad:out onboarding:validate-session:unauthorized:out
                onboarding:fetch-profile:found:out onboarding:fetch-profile:not-found:out}
             (set (keep #(when (str/starts-with? (str (:law %)) "onboarding:") (:law %)) (:laws r))))))
    (testing "the first step ranges over :in"
      (is (= '[in {:request {:user-id Int, :token String}}]
             (second (:prop (first (bh/behaviour-laws 'writ.spec-demo.onboarding-spec (get @spec/registry 'writ.spec-demo.onboarding-spec))))))))))

(deftest the-nesting-spec-holds
  (let [r (spec/check 'writ.spec-demo.enrol-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= '#{enrol:seat enrol:seat:seated enrol:seat:full enrol:seat:seated:out enrol:seat:full:out
              enrol:writ.spec-demo.onboarding:error:out}
           (set (keep #(when (str/starts-with? (str (:law %)) "enrol:") (:law %)) (:laws r)))))))

(deftest a-step-with-an-ann-takes-its-inputs-from-it
  (let [r (spec/check 'writ.spec-demo.onboarding-ann-spec {:seed 42 :adequacy false})
        laws (bh/behaviour-laws 'writ.spec-demo.onboarding-ann-spec (get @spec/registry 'writ.spec-demo.onboarding-ann-spec))]
    (is (= '[in {:user-id Int, :token String}]
           (second (:prop (first (filter #(= 'onboarding:fetch-profile (:name %)) laws))))))
    (is (= :witnessed (:status (law r 'onboarding:fetch-profile:found))) (:message r))))

(deftest an-outcome-the-graph-lacks-fails
  (testing "read from the code, before anything runs"
    (let [r (spec/check 'writ.spec-demo.onboarding-stray-spec {:seed 42 :adequacy false})
          err (:error (:static r))]
      (is (not (:ok r)))
      (is (str/includes? err "step `validate-session` can return :expired, which has no edge: [:expired {:error :expired}], when (not (seq (:token session)))")
          err)
      (is (str/includes? err "step `validate-session` maps :unauthorized, but no return path of its code gives it")
          err))))

(deftest an-outcome-never-produced-fails
  (let [r (spec/check 'writ.spec-demo.onboarding-never-spec {:seed 42 :adequacy false})]
    (is (not (:ok r)))
    (is (= :failed (:status (law r 'onboarding-never:parse-request:bad))) (:message r))
    (is (= :witnessed (:status (law r 'onboarding-never:parse-request:ok))) (:message r))
    (is (str/includes? (:message r) "the graph says parse-request can give :bad, but no generated input makes it")
        (:message r))))

;; --- reading a step's outcome ----------------------------------------------------

(deftest an-outcome-is-read-from-a-tagged-return
  (is (= :ok (brun/outcome-of [:ok :bad] [:ok 1])))
  (is (= :not-found (brun/outcome-of [:found :not-found] [:NotFound])))
  (is (nil? (brun/outcome-of [:ok] [:expired 1])))
  (is (nil? (brun/outcome-of [:ok] {:ok 1})))
  (is (= 1 (brun/value-of [:ok 1])))
  (is (nil? (brun/value-of [:Leaf])))
  (is (= [1 2] (brun/value-of [:Node 1 2]))))
