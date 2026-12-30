(ns writ.quint-tendermint-validity-kernel-test
  "quint-tendermint-validity-spec's obligations at the kernel (writ-c7d.173, issue #224):
  with its actions called directly, its maps over processes closed records of string keys
  and Init a constant, none is refused before the kernel. Deep models (AST depth > 250)
  skip upfront monolithic `simp` (which overflowed maxRecDepth = 512 on every Validity
  transition at ~2M heartbeats) and walk lazily in `clj_model_total`: Init,
  decides-v0:start:init (on its obligation from behaviour-induction; `spec/check` marks it
  :vacuous because it calls no target fn), and `on-timeout-propose` are kernel-checked on
  Lean's standard axioms only.  The other nine transitions are not shown to check
  here, so Validity itself stays tested, and is not claimed proved."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.lean.clj-model.laws :as laws]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-induction :as bi]
            [writ.spec-demo.quint-tendermint-validity-spec]))

(def ^:private s 'writ.spec-demo.quint-tendermint-validity-spec)

(def ^:private std-axioms #{"propext" "Quot.sound" "Classical.choice"})

(def ^:private seen
  (delay (let [seen (atom nil)]
           (with-redefs [laws/check-laws (fn [_ rs tenv _] (reset! seen [rs tenv]) {:laws []})]
             (spec/check s {:seed 1 :adequacy false :cache false :more-trials false
                            :search {:max-heartbeats 20000} :kernel true}))
           @seen)))

(defn- kernel
  ([re hb] (kernel re hb 600000))
  ([re hb timeout-ms]
   (let [[rs tenv] @seen
         l (some #(when (re-find re (str (:law %))) %) rs)]
     (laws/ensure-session!)
     (laws/check-law s (:law l) (:prop l) tenv {:max-heartbeats hb :timeout-ms timeout-ms}))))

(deftest every-obligation-reaches-the-kernel
  (doseq [l (first @seen)
          :let [n (str (:law l))]
          :when (re-find #"#invariant:validity:system:" n)]
    (testing n
      ;; refused before the kernel would be :unsupported-type or :unsupported-form, at 0 heartbeats
      (is (contains? #{:budget :script-failed} (:reason (kernel (re-pattern (str (java.util.regex.Pattern/quote n) "$")) 2000)))))))

(deftest init-is-kernel-checked
  (testing "Init, a constant of type State, meets Validity, as the kernel checks"
    (let [r (kernel #"#invariant:validity:start:init$" 3000000)]
      (is (= :checked (:kernel r)))
      (is (some? (:axioms r)))
      (is (every? std-axioms (:axioms r))))))

(deftest decides-v0-init-is-kernel-checked
  (testing "decides-v0:start:init is :vacuous in spec/check (no target fn call), and its obligation kernel-checks"
    (let [[rs tenv] @seen
          vac (some #(when (re-find #"#invariant:decides-v0:start:init$" (str (:law %))) %) rs)
          e (get @spec/registry s)
          ctx (assoc (bh/law-ctx e) :spec-ns s)
          dv0 (some #(when (= 'decides-v0 (:name %)) %) (bi/invariants e))
          init-tr (some #(when (= "start:init" (get-in % [:tr :id])) (:law %))
                        (:transitions (bi/obligations ctx dv0)))]
      (is (= :vacuous (:status vac)))
      (is (some? init-tr))
      (laws/ensure-session!)
      (let [r (laws/check-law s (:name init-tr) (:prop init-tr) tenv {:max-heartbeats 3000000 :timeout-ms 600000})]
        (is (= :checked (:kernel r)))
        (is (some? (:axioms r)))
        (is (every? std-axioms (:axioms r)))))))

(deftest on-timeout-propose-is-kernel-checked
  (testing "OnTimeoutPropose preserves Validity in the kernel without hitting simp maxRecDepth"
    (let [r (kernel #"#invariant:validity:system:on-timeout-propose$" 8000000 900000)]
      (is (= :checked (:kernel r)) (pr-str (select-keys r [:kernel :reason :detail :heartbeats :ms])))
      (is (some? (:axioms r)))
      (is (every? std-axioms (:axioms r))))))
