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

(def ^:private obligation-prefix "ewd840-n#temporal:liveness:")

(def ^:private obligation-groups
  "All 14 liveness obligations of ewd840-n-proof-spec, grouped across this namespace's
  four shards so every obligation is kernel-checked at the default 10M heartbeat budget
  on Lean's standard axioms within CI shard time and 4g heap limits."
  {:pass-token-fair ["fair:system:pass-token"]
   :pass-token-rank ["rank:system:pass-token"]
   :keep-send-msg ["keep:system:send-msg"]
   :enabled-and-steps ["fair:system:initiate-probe"
                       "enabled:system"
                       "enabled::done"
                       "rank:system:send-msg"
                       "keep:system:pass-token"]
   :keep-and-rank ["keep:system:finish"
                   "rank:system:finish"
                   "keep:system:initiate-probe"
                   "keep:system:deactivate"
                   "rank:system:deactivate"
                   "rank:system:initiate-probe"]})

(defn- planned-laws []
  (let [e (get @spec/registry s)]
    (:laws (rank/plan (assoc (bh/law-ctx e) :spec-ns s) (first (lv/properties e))))))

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

(defn- assert-obligation-checked!
  "Assert that the planned obligation `id` is kernel-checked at the default 10M heartbeat
  budget on Lean's standard axioms only."
  [by-name id]
  (let [l (get by-name (str obligation-prefix id))]
    (is (some? l) (str "missing obligation " id))
    (when l
      (let [r (kernel (:name l) (prop/desugar (:prop l)))]
        (is (= :checked (:kernel r)) (str id ": " (pr-str r)))
        (is (some? (:axioms r)) (str id ": " (pr-str r)))
        (is (every? laws/allowed-axioms (:axioms r)) (str id ": " (pr-str (:axioms r))))))))

(defn- check-obligation-group! [group-key]
  (let [ids (get obligation-groups group-key)]
    (when-not (seq ids)
      (throw (ex-info (str "unknown or empty obligation group: " (pr-str group-key))
                      {:group-key group-key :known (vec (sort (keys obligation-groups)))})))
    (let [by-name (into {} (map (juxt (comp str :name) identity) (planned-laws)))]
      (doseq [id ids]
        (testing id
          (assert-obligation-checked! by-name id))))))

(deftest the-obligations-hold-of-small-rings
  (let [e (get @spec/registry s)
        pl (rank/plan (assoc (bh/law-ctx e) :spec-ns s) (first (lv/properties e)))
        group-vars (->> (vals (ns-interns (the-ns 'writ.ewd840-every-n-test)))
                        (filter #(and (:test (meta %)) (contains? (meta %) ::obligation-group))))
        group-keys (mapv #(::obligation-group (meta %)) group-vars)
        covered (mapcat #(get obligation-groups %) group-keys)]
    (is (= [] (:unstated pl)))
    (testing "registered group deftests cover all 14 distinct planned obligations"
      (is (= (set (keys obligation-groups)) (set group-keys)))
      (is (= (count group-keys) (count (distinct group-keys))))
      (is (= 14 (count covered)))
      (is (= (count covered) (count (distinct covered))))
      (is (= (set (map #(str obligation-prefix %) covered))
             (set (map (comp str :name) (:laws pl)))))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"unknown or empty obligation group"
                            (check-obligation-group! :no-such-group))))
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
  ;; inconclusive, never passed.  The proofs range over every N whatever the draws.  All 14
  ;; obligations kernel-check in the default 10M heartbeat budget on Lean's standard axioms
  ;; (issue #225; running all 14 sequentially in one `spec/check` with `:kernel true` takes
  ;; ~23 min / ~4.4 GB RSS, so the 14 per-obligation checks are spread across this namespace's
  ;; four shards while this test checks all 14 proofs and the kernel-checked composition).
  (let [r (spec/check s {:seed 42 :adequacy false :cache false})
        p (first (:temporals r))]
    (testing "writ's prover proves every obligation over rings of every size"
      (is (= 14 (count (:obligations p))))
      (is (every? #(= :proved (:status %)) (:obligations p)) (str (:obligations p))))
    (testing "the kernel checks the composition on Lean's standard axioms: the obligations give liveness"
      (is (= :kernel-checked (get-in p [:kernel :status])) (str (:kernel p)))
      (is (some? (get-in p [:kernel :axioms])) (str (:kernel p)))
      (is (every? laws/allowed-axioms (get-in p [:kernel :axioms])) (str (:kernel p)))
      (is (= :proved (:verdict p)) (str (:reasons p))))))

(deftest ^{::obligation-group :keep-send-msg}
  keep-send-msg-is-kernel-checked-in-the-default-budget
  ;; issue #225: keep:send-msg kernel-checks at the default 10M budget on Lean's standard axioms
  (check-obligation-group! (::obligation-group (meta #'keep-send-msg-is-kernel-checked-in-the-default-budget))))

(deftest ^{::obligation-group :enabled-and-steps}
  liveness-enabled-and-step-obligations-are-kernel-checked-in-the-default-budget
  ;; issue #225: fair:initiate-probe, enabled:system, enabled::done, rank:send-msg and
  ;; keep:pass-token kernel-check at the default 10M budget on Lean's standard axioms
  (check-obligation-group! (::obligation-group (meta #'liveness-enabled-and-step-obligations-are-kernel-checked-in-the-default-budget))))

(deftest ^{::obligation-group :pass-token-rank}
  pass-token-rank-is-kernel-checked-in-the-default-budget
  ;; issue #222 / #225: rank:pass-token kernel-checks at the default 10M budget on Lean's standard axioms
  (check-obligation-group! (::obligation-group (meta #'pass-token-rank-is-kernel-checked-in-the-default-budget))))

(deftest ^{::obligation-group :pass-token-fair}
  pass-token-fair-is-kernel-checked-in-the-default-budget
  ;; issue #222 / #225: fair:pass-token kernel-checks at the default 10M budget on Lean's standard axioms
  (check-obligation-group! (::obligation-group (meta #'pass-token-fair-is-kernel-checked-in-the-default-budget))))

(deftest ^{::obligation-group :keep-and-rank}
  an-obligation-is-kernel-checked-for-every-n-below-2-to-the-31
  ;; writ-c7d.90 / issue #225: Typed bounds N by 2147483647, as no Jolt vector is longer and
  ;; the model claims a range of at most that many elements. Checks keep:finish, rank:finish,
  ;; keep:initiate-probe, keep:deactivate, rank:deactivate and rank:initiate-probe in the
  ;; default 10M budget on Lean's standard axioms.
  (check-obligation-group! (::obligation-group (meta #'an-obligation-is-kernel-checked-for-every-n-below-2-to-the-31)))
  (testing "moving the token to the last node keeps Typed; one past it does not, and the kernel refuses it"
    (let [keeps (fn [tpos] (list 'forall '[in Typed]
                                 (list 'let ['s (list 'assoc 'in :tpos tpos)]
                                       '(< (:tpos s) (count (:active s))))))]
      (is (= :checked (:kernel (kernel 'to-last (keeps '(dec (count (:active in))))))))
      (assert-refused! 'past-last (keeps '(count (:active in)))))))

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
    (assert-refused! 'some-active-read (law '(some true? v)))))

(deftest an-op-on-a-cond-is-computed-in-each-branch-and-its-false-twins-are-refused
  ;; rank's (* n (cond ...)): the op is computed in each of the cond's branches; a branch giving
  ;; nil makes the op throw, and one giving 0 makes it not pos?, and the kernel refuses both
  (let [law (fn [other] (list 'forall '[v (Vec Bool) n Nat]
                              (list '=> '(< n 1000)
                                    (list 'pos? (list '* '(inc n) (list 'cond '(every? true? v) 1 '(some true? v) 2 :else other))))))]
    (is (= :checked (:kernel (kernel 'rank-like (law 3)))))
    (assert-refused! 'rank-like-nil (law nil))
    (assert-refused! 'rank-like-zero (law 0))))

(deftest a-branch-the-colours-of-node-0-rule-out-is-refuted-and-its-false-twin-is-not
  ;; writ-c7d.155: node 0's colour is :white or :black, so a branch where it is neither is
  ;; refuted by the cases of the list and of its head (refute-by-head); with only :white
  ;; ruled in, a ring whose node 0 is :black reads past the end, and the kernel refuses it
  (let [law (fn [also] (list 'forall '[c (Vec (Or :white :black))]
                             (list '=> '(and (pos? (count c)) (<= (count c) 1000))
                                   (concat ['or '(= :white (nth c 0))] also ['(nth c (count c))]))))]
    (is (= :checked (:kernel (kernel 'colour-head (law ['(= :black (nth c 0))])))))
    (assert-refused! 'colour-head-false (law [])))
  ;; issue #222: the same contradiction at a symbolic index i (refute-by-enum-idx)
  (testing "symbolic index"
    (let [law (fn [also] (list 'forall '[c (Vec (Or :white :black)) i Nat]
                               (list '=> '(and (< i (count c)) (<= (count c) 1000))
                                     (concat ['or '(= :white (nth c i))] also ['(nth c (count c))]))))]
      (is (= :checked (:kernel (kernel 'colour-idx (law ['(= :black (nth c i))])))))
      (assert-refused! 'colour-idx-false (law [])))))
