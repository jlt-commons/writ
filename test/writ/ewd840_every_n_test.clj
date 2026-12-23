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
            [writ.lean.temporal :as tl]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.fit :as fit]
            [writ.spec.liveness :as lv]
            [writ.spec.liveness-rank :as rank]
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
  ;; inconclusive, never passed.  The proofs range over every N whatever the draws.  Most of
  ;; the kernel's attempts at the obligations do not check in any budget yet (writ-c7d.90), and
  ;; at the default 10 million heartbeats each spent minutes, over half an hour in all; a
  ;; tenth of that still checks the composition.  keep:finish, pass-token, deactivate and
  ;; send-msg do check in the default budget; deactivate, the cheapest after finish, is
  ;; checked again in it here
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
    (testing "the kernel checks the composition: the obligations give liveness"
      (is (= :kernel-checked (get-in p [:kernel :status])) (str (:kernel p)))
      (is (= :proved (:verdict p)) (str (:reasons p))))))

(defn- kernel [law prop]
  (laws/ensure-session!)
  (let [tenv (fit/type-env-of (get @spec/registry s) s)]
    (laws/check-law s law prop tenv {})))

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
