(ns writ.behaviour-vars-test
  "A behaviour spec's state vars (`vars`): the atoms its steps share are part of its state.
  writ reads what each step reads and updates of them, checks the declarations, the frames
  over them and the steps that run at once, and every law ranges over the vars' values."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.run :as run]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-reading :as breading]
            [writ.spec.recorded :as recorded]
            [writ.spec.static :as static]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec-demo.drawer]
            [writ.spec-demo.drawer-loose]
            [writ.spec-demo.drawer-pair]
            [writ.spec-demo.drawer-retry]
            [writ.spec-demo.drawer-retry-spec]
            [writ.spec-demo.drawer-spec]
            [writ.spec-demo.ticket-desk]
            [writ.trace :as trace]))

(def ^:private n (atom 0))

(defn- load-spec
  "A fresh spec namespace holding forms; its name."
  [& forms]
  (let [nm (symbol (str "writ.behaviour-vars-test.s" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'vars ~'ensures ~'changes ~'at]]))
                 ~@forms)))
    nm))

(def ^:private drawer-forms
  '[(spec writ.spec-demo.drawer
      {:in {:kind Keyword, :amount Int} :out {:done Any, :rejected Any} :entry ring})
    (graph
      classify  {:sale take-cash, :refund give-cash, :bad :rejected}
      take-cash {:paid :done}
      give-cash {:refunded :done, :short :rejected})])

(defn- static-error
  "The static error of spec-ns, read as check reads it before any law runs; nil when none."
  [spec-ns]
  (let [e (get @spec/registry spec-ns)]
    (or (seq (bvars/declaration-errors spec-ns e))
        (let [r (static/static-check e)]
          (if-not (:ok r)
            (:error r)
            (seq (:errors (breading/code-reading e (set (keys (:defns r))) spec-ns))))))))

(defn- law [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(defn- cash [] @@#'writ.spec-demo.drawer/cash)

(deftest each-step-is-read-for-what-it-does-to-the-vars
  (let [fx (bvars/step-effects (get @spec/registry 'writ.spec-demo.drawer-spec))]
    (is (= {:reads #{} :updates {} :mode :pure} (get fx 'classify)))
    (testing "through the fns a step calls"
      (is (= {:reads '#{cash} :updates '{cash 1, sales 1} :mode :action} (get fx 'take-cash))))
    (is (= :action (:mode (get fx 'give-cash))))))

(deftest every-law-ranges-over-the-vars
  (let [before [(cash) @@#'writ.spec-demo.drawer/sales]
        r (spec/check 'writ.spec-demo.drawer-spec {:seed 42 :adequacy false})]
    (is (:ok r) (:message r))
    (testing "the shapes are kept, the relations and frames hold"
      (doseq [nm '[drawer:take-cash:vars drawer:give-cash:vars drawer:take-cash:paid:ensures
                   drawer:take-cash:paid:changes drawer:give-cash:refunded:changes
                   drawer:give-cash:short:changes drawer:give-cash:at]]
        (is (= :tested (:status (law r nm))) (str nm))))
    (testing "a law quantifies the vars and sets them for its run"
      (let [p (:prop (first (filter #(= 'drawer:give-cash:vars (:name %))
                                    (bh/behaviour-laws 'writ.spec-demo.drawer-spec
                                                       (get @spec/registry 'writ.spec-demo.drawer-spec)))))]
        (is (= '[in {:kind Keyword, :amount Int} v__cash Nat v__sales Nat] (second p)))
        (is (= 'writ.spec.vars/with-vars (first (nth p 2))))))
    (testing "and puts the program's state back as it was"
      (is (= before [(cash) @@#'writ.spec-demo.drawer/sales])))))

(deftest a-step-that-breaks-the-vars-fails
  (let [r (spec/check 'writ.spec-demo.drawer-spec {:seed 42 :adequacy false :target 'writ.spec-demo.drawer-loose})]
    (is (not (:ok r)))
    (testing "a refund past what the drawer holds leaves its cash out of its shape"
      (is (= :failed (:status (law r 'drawer-loose:give-cash:vars)))))
    (testing "a sale that counts itself twice breaks the ensures over sales"
      (is (= :failed (:status (law r 'drawer-loose:take-cash:paid:ensures))))
      (is (re-find #"v__sales" (:message r))))))

(deftest the-declarations-are-checked
  (is (re-find #"`vars`: `nope` is no var of writ.spec-demo.drawer"
               (str (static-error (apply load-spec (conj drawer-forms '(vars {cash Int, sales Nat, nope Int})))))))
  (is (re-find #"`vars`: `classify` holds no atom, ref or volatile"
               (str (static-error (apply load-spec (conj drawer-forms '(vars {cash Int, sales Nat, classify Int})))))))
  (is (re-find #"`vars`: `cash` holds \d+, which is not of its shape String"
               (str (static-error (apply load-spec (conj drawer-forms '(vars {cash String, sales Nat})))))))
  (is (re-find #"`sales` of writ.spec-demo.drawer holds an atom the spec's `vars` do not declare"
               (str (static-error (apply load-spec (conj drawer-forms '(vars {cash Int})))))))
  (is (re-find #"`vars` declares the state a behaviour spec's steps share"
               (try (load-spec '(spec writ.spec-demo.drawer) '(vars {cash Int})) nil
                    (catch Throwable t (ex-message (or (ex-cause t) t)))))))

(deftest a-frame-names-every-var-its-step-updates
  (is (re-find #"`changes take-cash` does not let it update `sales`, but its code does"
               (str (static-error (apply load-spec (concat drawer-forms
                                                           '[(vars {cash Nat, sales Nat})
                                                             (changes take-cash {:paid [:drawer cash]})]))))))
  (testing "a frame per outcome: a var some outcome lets change is left to the law"
    (is (nil? (static-error (apply load-spec (concat drawer-forms
                                                     '[(vars {cash Nat, sales Nat})
                                                       (changes give-cash {:refunded [:drawer cash] :short []})])))))))

(def ^:private desk-forms
  '[(spec writ.spec-demo.ticket-desk
      {:in {:seat Int, :paid Int} :out {:booked Any, :refused Any} :entry sell})
    (graph
      reserve {:held pay, :taken :refused}
      pay     {:paid issue, :short :refused}
      issue   {:issued :booked})
    (writ.spec/outcomes pay {:paid (fn [r] (contains? r :receipt)), :short (fn [r] (contains? r :owed))})])

(deftest relations-over-vars-need-vars
  (is (re-find #"`at pay` takes \(fn \[s v\] ...\), the vars as well, but the spec declares no `vars`"
               (str (static-error (apply load-spec (conj desk-forms '(at pay (fn [s v] (map? v)))))))))
  (is (re-find #"`ensures issue` takes \(fn \[s s' v v'\] ...\)"
               (str (static-error (apply load-spec (conj desk-forms '(ensures issue (fn [s s' v v'] true)))))))))

(defn- pair [edge]
  (apply load-spec
         ['(spec writ.spec-demo.drawer-pair {:in {:amount Int} :out {:done Any, :bad Any}})
          (list 'graph
                'start {:ok edge, :bad :bad}
                (cons 'join (rest edge)) {:ok 'total}
                'total {:ok :done})
          '(vars {cash Int})]))

(deftest steps-at-once-may-share-a-var-only-to-read-it
  (testing "two branches that update one var interfere: the order they run in is not erased"
    (is (re-find #"the branches `\(all ring-a ring-b\)` starts at `ring-a` and `ring-b` both touch `cash`, and one updates it"
                 (str (static-error (pair '(all ring-a ring-b)))))))
  (testing "a branch that reads what another updates interferes too"
    (is (re-find #"both touch `cash`" (str (static-error (pair '(all ring-a look-b)))))))
  (testing "two that only read do not"
    (is (nil? (static-error (pair '(all look-a look-b)))))))

(deftest a-raced-step-may-not-update-a-var
  (let [s (load-spec '(spec writ.spec-demo.drawer-pair {:in {:amount Int} :out {:done Any, :bad Any}})
                     '(graph start {:ok (any refund-a refund-b), :bad :bad}
                             refund-a {:ok :done}
                             refund-b {:ok :done})
                     '(vars {cash Int}))]
    (is (re-find #"races `refund-a`, which updates `cash`; the steps that lose the race run on"
                 (str (static-error s))))))

(deftest a-loop-that-passes-its-input-on-may-still-change-the-vars
  ;; a loop that passes on its input brings the steps on it nothing new, but only when it
  ;; updates no var: here each round takes a try, so poll's laws must range over every round
  (let [r (spec/check 'writ.spec-demo.drawer-retry-spec {:seed 42 :adequacy false})]
    (is (= :failed (:status (law r 'drawer-retry:poll:at))) (:message r))
    (is (not-any? #(= 'drawer-retry:poll:again#same (:law %)) (:laws r)))))

(defn- runs-checked [runs]
  (recorded/check-runs (assoc (get @spec/registry 'writ.spec-demo.drawer-spec) :writ.spec/ns 'writ.spec-demo.drawer-spec)
                       runs))

(deftest a-run-records-the-vars-and-replays-the-steps-that-update-them
  (let [tr (run/trace-of (run/run 'writ.spec-demo.drawer nil {:kind :sale :amount 7}))
        [entered paid] (filter #(= 'take-cash (:step %)) (:states tr))
        has? (fn [r s] (some #(.contains ^String % s) (:errors r)))]
    (testing "the trace names the vars, and each step's states carry them as it was entered and as it gave its outcome"
      (is (= '[cash sales] (:vars tr)))
      (is (empty? (trace/problems tr)) (trace/problems tr))
      (is (= [(- ('cash paid) 7) (dec ('sales paid))] [('cash entered) ('sales entered)])))
    (testing "a step that only updates declared vars is replayed, not skipped as effect code"
      (let [[r] (runs-checked [tr])]
        (is (= :ok (:status r)) (:errors r))
        (is (empty? (:unchecked r)) (:unchecked r))))
    (testing "vars recorded otherwise than the code leaves them fail the replay and the ensures"
      (let [[r] (runs-checked [(update-in tr [:states 3 'sales] inc)])]
        (is (= :failed (:status r)))
        (is (has? r "but the code now leaves the vars at"))
        (is (has? r "breaks `drawer:take-cash:paid:ensures`"))))
    (testing "vars recorded otherwise as it was entered make it give another value"
      (let [[r] (runs-checked [(assoc-in tr [:states 2 'cash] 50)])]
        (is (has? r (str "but the code now gives :paid with " (pr-str {:kind :sale :amount 7 :drawer 57}))))))
    (testing "a run that kept no vars leaves the laws over them and the replay unchecked"
      (let [[r] (runs-checked [(-> tr (assoc :vars []) (update :states (fn [ss] (mapv #(dissoc % 'cash 'sales) ss))))])]
        (is (= :ok (:status r)))
        (is (= 3 (count (:unchecked r))) (:unchecked r))
        (is (every? #(re-find #"vars" %) (:unchecked r)))))))
