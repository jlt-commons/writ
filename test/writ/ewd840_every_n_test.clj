(ns writ.ewd840-every-n-test
  "quint's lean/Tests/TemporalProofs.lean (Apache-2.0, Copyright 2022 Informal Systems):
  ewd840's `liveness` for every ring size N (writ-c7d.36), as Quint proves it, where
  writ.spec-demo.ewd840-proof-spec proves it at N=3.  The ring's size is the length of the
  state's vectors, so each obligation ranges over rings of every size: writ's prover proves
  each over vectors of unknown length and ranges of symbolic size, and the kernel checks
  the composition, which is the same for every N."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.walk :as walk]
            [writ.lean.clj-model.laws :as laws]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.fit :as fit]
            [writ.spec.liveness :as lv]
            [writ.spec.liveness-rank :as rank]
            [writ.spec.prop :as prop]
            writ.spec-demo.ewd840-n-proof-spec))

(use-fixtures :once core-support/isolated-session)

(def ^:private s 'writ.spec-demo.ewd840-n-proof-spec)

(defn- clj-of
  "A law's body as Clojure: writ's (=> a b) as (or (not a) b)."
  [body]
  (walk/postwalk #(if (and (seq? %) (= '=> (first %))) (list 'or (list 'not (second %)) (nth % 2)) %) body))

(defn- tuples [vs k] (if (zero? k) [[]] (for [t (tuples vs (dec k)) v vs] (conj t v))))

(defn- rings
  "Every state of Typed with N nodes."
  [n]
  (for [a (tuples [true false] n) c (tuples [:white :black] n) t (range n) tc [:white :black]]
    {:active a :color c :tpos t :tcolor tc}))

(deftest the-obligations-hold-of-small-rings
  (let [e (get @spec/registry s)
        pl (rank/plan (assoc (bh/law-ctx e) :spec-ns s) (first (lv/properties e)))]
    (is (= [] (:unstated pl)))
    (doseq [l (:laws pl)
            :let [[_ [_ t] body] (:prop l)
                  f (binding [*ns* (find-ns s)] (eval (list 'fn ['in] (clj-of body))))]
            :when (not= 'Any t)
            n [1 2 3 4]]
      (is (every? #(boolean (f %)) (rings n)) (str (:name l) " at N=" n)))))

(deftest liveness-for-every-ring-size
  ;; The laws' trials draw rings of up to the default 50 nodes, each state of a ring of N
  ;; nodes with N*N moves.  A law's searches stop at their heartbeat budget, and the runs it
  ;; samples instead stop at theirs (writ.spec.state-search, writ-c7d.99): such a law is
  ;; inconclusive, never passed.  The proofs range over every N whatever the draws.  Every one
  ;; of the 14 obligations now kernel-checks in the default 10 million heartbeat budget (issue
  ;; #222), though checking all 14 together takes several minutes; a tenth of that still checks
  ;; the composition here, while keep:deactivate, rank:deactivate, rank:pass-token and
  ;; fair:pass-token are each checked in the default budget in this namespace.
  (let [checked (atom nil)
        check-laws laws/check-laws
        r (with-redefs [laws/check-laws (fn [sn rs tenv o] (reset! checked [rs tenv]) (check-laws sn rs tenv o))]
            (spec/check s {:seed 42 :adequacy false :cache false :kernel {:max-heartbeats 1000000}}))
        p (first (:temporals r))]
    (testing "writ's prover proves every obligation over rings of every size"
      (is (= 14 (count (:obligations p))))
      (is (every? #(= :proved (:status %)) (:obligations p)) (str (:obligations p))))
    (testing "in the default budget the kernel checks keep:deactivate, as clj_model_total proves its model answers without splitting every if (writ-c7d.131)"
      (let [[rs tenv] @checked
            l (first (filter #(re-find #"keep:system:deactivate$" (str (:law %))) rs))]
        (is (some? l))
        (laws/ensure-session!)
        (is (= :checked (:kernel (laws/check-law s (:law l) (:prop l) tenv {}))))))
    (testing "in the default budget the kernel checks rank:deactivate, its branches refuted from the not-any? fact at the node they read (writ-c7d.156); rank:send-msg checks too, but peaks near 5GB, so is not checked here"
      (let [[rs tenv] @checked
            l (first (filter #(re-find #"rank:system:deactivate$" (str (:law %))) rs))]
        (is (some? l))
        (is (= :checked (:kernel (laws/check-law s (:law l) (:prop l) tenv {}))))))
    (testing "the kernel checks the composition: the obligations give liveness"
      (is (= :kernel-checked (get-in p [:kernel :status])) (str (:kernel p)))
      (is (= :proved (:verdict p)) (str (:reasons p))))))

(defn- kernel [law prop]
  (laws/ensure-session!)
  (let [tenv (fit/type-env-of (get @spec/registry s) s)]
    ;; Raise the wall-clock safety stop from 600s to 1200s (leaving :max-heartbeats at the
    ;; default 10M budget) so slow CI runners (EPYC 7763, 4 concurrent tasks) reach the
    ;; deterministic heartbeat budget without tripping the machine-dependent wall-clock stop
    ;; (matching behaviour_env_test.clj).
    (laws/check-law s law prop tenv {:timeout-ms 1200000})))

(defn- assert-refused!
  "Assert that the kernel refuses `law` with an unsolved-goal proof failure (and not a
  resource or recursion limit such as maxRecDepth, budget, or timeout)."
  [law prop]
  (let [r (kernel law prop)
        detail (str (:detail r))]
    (is (= :not-checked (:kernel r)) (pr-str r))
    (is (= :script-failed (:reason r)) (pr-str r))
    (is (= "Proof incomplete" detail) (pr-str r))
    (is (not (re-find #"(?i)maxRecDepth|recursion|budget|timeout" detail)) (pr-str r))))

(defn- planned-law [re]
  (let [e (get @spec/registry s)
        pl (rank/plan (assoc (bh/law-ctx e) :spec-ns s) (first (lv/properties e)))]
    (first (filter #(re-find re (str (:name %))) (:laws pl)))))

(deftest pass-token-rank-is-kernel-checked-in-the-default-budget
  ;; issue #222: rank:pass-token kernel-checks at the default 10M budget on Lean's standard axioms
  (let [l (planned-law #"rank:system:pass-token$")
        r (kernel (:name l) (prop/desugar (:prop l)))]
    (is (some? l))
    (is (= :checked (:kernel r)) (pr-str r))
    (is (some? (:axioms r)) (pr-str r))
    (is (every? laws/allowed-axioms (:axioms r)) (pr-str (:axioms r)))))

(deftest pass-token-fair-is-kernel-checked-in-the-default-budget
  ;; issue #222: fair:pass-token kernel-checks at the default 10M budget on Lean's standard axioms
  (let [l (planned-law #"fair:system:pass-token$")
        r (kernel (:name l) (prop/desugar (:prop l)))]
    (is (some? l))
    (is (= :checked (:kernel r)) (pr-str r))
    (is (some? (:axioms r)) (pr-str r))
    (is (every? laws/allowed-axioms (:axioms r)) (pr-str (:axioms r)))))

(deftest an-obligation-is-kernel-checked-for-every-n-below-2-to-the-31
  ;; writ-c7d.90: Typed bounds N by 2147483647, as no Jolt vector is longer and the model
  ;; claims a range of at most that many elements.  keep:finish, keep:initiate-probe and rank:finish
  ;; check in the default budget, and liveness-for-every-ring-size checks keep:deactivate in it
  (let [e (get @spec/registry s)
        pl (rank/plan (assoc (bh/law-ctx e) :spec-ns s) (first (lv/properties e)))
        law (fn [re] (first (filter #(re-find re (str (:name %))) (:laws pl))))
        finish (law #"keep:system:finish$")
        rank-finish (law #"rank:system:finish$")
        probe (law #"keep:system:initiate-probe$")]
    (is (some? finish) (pr-str (map :name (:laws pl))))
    (is (= :checked (:kernel (kernel (:name finish) (:prop finish)))))
    (testing "rank:finish: finish is enabled only once termination is detected (not-any? read at node 0)"
      (is (some? rank-finish))
      (is (= :checked (:kernel (kernel (:name rank-finish) (:prop rank-finish))))))
    (testing "keep:initiate-probe: the branch of an empty ring is refuted once the list is substituted"
      (is (some? probe))
      (is (= :checked (:kernel (kernel (:name probe) (:prop probe)))))))
  (testing "moving the token to the last node keeps Typed; one past it does not, and the kernel refuses it"
    (let [keeps (fn [tpos] (list 'forall '[in Typed]
                                 (list 'let ['s (list 'assoc 'in :tpos tpos)]
                                       '(< (:tpos s) (count (:active s))))))]
      (is (= :checked (:kernel (kernel 'to-last (keeps '(dec (count (:active in))))))))
      (is (= :not-checked (:kernel (kernel 'past-last (keeps '(count (:active in))))))))))

(deftest a-count-bound-costs-the-same-at-any-bound
  ;; writ-c7d.132: comparing a law with its own body evaluated `Int.lt` of a symbolic count,
  ;; peeling the bound one Nat.succ at a time (4.6M heartbeats at 50000, past 10M at 2^31)
  (laws/ensure-session!)
  (let [tenv (fit/type-env-of (get @spec/registry s) s)
        at (fn [k] (laws/check-law s (symbol (str "count-below-" k))
                                   (list 'forall '[v (Vec Bool)] (list '=> (list '< '(count v) k) true))
                                   tenv {:max-heartbeats 100000}))]
    (doseq [k [50000 2147483648]]
      (is (= :checked (:kernel (at k))) (str k)))))

(deftest a-read-an-every-fact-rules-out-is-refuted-and-its-false-twin-is-not
  ;; clj_model_total refutes a branch whose condition reads an element by index when a
  ;; not-any? or every? of the list rules that element out; the same law with a fact that
  ;; allows it throws on that branch, and the kernel refuses it
  (let [law (fn [fact] (list 'forall '[v (Vec Bool) i Nat]
                             (list '=> (list 'and fact '(< i (count v)) '(<= (count v) 1000) '(nth v i))
                                   '(nth v (count v)))))]
    (is (= :checked (:kernel (kernel 'no-active-read (law '(not-any? true? v))))))
    (is (= :not-checked (:kernel (kernel 'some-active-read (law '(some true? v))))))))

(deftest an-op-on-a-cond-is-computed-in-each-branch-and-its-false-twins-are-refused
  ;; rank's (* n (cond ...)): the op is computed in each of the cond's branches; a branch giving
  ;; nil makes the op throw, and one giving 0 makes it not pos?, and the kernel refuses both
  (let [law (fn [other] (list 'forall '[v (Vec Bool) n Nat]
                              (list '=> '(< n 1000)
                                    (list 'pos? (list '* '(inc n) (list 'cond '(every? true? v) 1 '(some true? v) 2 :else other))))))]
    (is (= :checked (:kernel (kernel 'rank-like (law 3)))))
    (is (= :not-checked (:kernel (kernel 'rank-like-nil (law nil)))))
    (is (= :not-checked (:kernel (kernel 'rank-like-zero (law 0)))))))

(deftest a-branch-the-colours-of-node-0-rule-out-is-refuted-and-its-false-twin-is-not
  ;; writ-c7d.155: node 0's colour is :white or :black, so a branch where it is neither is
  ;; refuted by the cases of the list and of its head (refute-by-head); with only :white
  ;; ruled in, a ring whose node 0 is :black reads past the end, and the kernel refuses it
  (let [law (fn [also] (list 'forall '[c (Vec (Or :white :black))]
                             (list '=> '(and (pos? (count c)) (<= (count c) 1000))
                                   (concat ['or '(= :white (nth c 0))] also ['(nth c (count c))]))))]
    (is (= :checked (:kernel (kernel 'colour-head (law ['(= :black (nth c 0))])))))
    (is (= :not-checked (:kernel (kernel 'colour-head-false (law []))))))
  ;; issue #222: the same contradiction at a symbolic index i (refute-by-enum-idx)
  (testing "symbolic index"
    (let [law (fn [also] (list 'forall '[c (Vec (Or :white :black)) i Nat]
                               (list '=> '(and (< i (count c)) (<= (count c) 1000))
                                     (concat ['or '(= :white (nth c i))] also ['(nth c (count c))]))))]
      (is (= :checked (:kernel (kernel 'colour-idx (law ['(= :black (nth c i))])))))
      (assert-refused! 'colour-idx-false (law [])))))
