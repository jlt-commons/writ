(ns writ.total-test
  "Totality: every signed fn returns, without throwing, on every input its
  ann admits, as proving a law in Lynx proves the code returns."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.prove.symbolic :as sym]
            [writ.spec :as spec]))

(defn- law-result [report nm]
  (first (filter #(= nm (:law %)) (:laws report))))

(def ^:private report
  (delay (spec/check 'writ.spec-demo.totality-spec {:seed 42 :adequacy false})))

(deftest a-law-proved-for-every-input-does-not-hide-a-throw
  (let [r @report]
    (testing "the law about the result is still proved: it is about inputs that return"
      (is (= :proved (:status (law-result r 'a-pair-has-at-most-two)))))
    (testing "but pair-at reads one past the end of a long vector, and its totality fails"
      (let [t (law-result r 'pair-at:total)]
        (is (= :failed (:status t)) (pr-str t))
        (is (< 64 (count (get-in t [:counterexample 'v]))) (pr-str (:counterexample t)))))
    (is (not (:ok r)))
    (is (str/includes? (:message r) "pair-at:total") (:message r))))

(deftest a-fn-no-law-mentions-is-still-run-for-throws
  (let [t (law-result @report 'ratio:total)]
    (is (= :failed (:status t)) (pr-str t))
    (is (= 0 (get-in t [:counterexample 'b])))))

(deftest a-guarded-fn-is-proved-total
  (is (= :proved (:status (law-result @report 'safe-pair-at:total)))))

(deftest a-recursive-fn-is-proved-total-by-induction
  (testing "the recursive call is taken at the fn's own totality, on a smaller Nat"
    (is (= :proved (:status (law-result @report 'sum-to:total))))))

(deftest totality-is-an-obligation
  (let [ids (set (map :id (spec/obligations 'writ.spec-demo.totality-spec)))]
    (is (contains? ids "total.pair-at"))
    (is (contains? ids "total.sum-to"))))

(deftest a-fn-a-law-says-throws-is-partial-by-design
  (let [r (spec/check 'writ.spec-demo.ref-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (nil? (law-result r 'at:total)))))

(deftest a-recursive-call-outside-the-fns-domain-is-not-taken-at-its-totality
  (let [t (law-result @report 'countdown:total)]
    (is (= :failed (:status t)) (pr-str t))
    (is (not (:prover-bug t)))))

(deftest a-call-of-a-fn-proved-total-is-taken-at-its-totality
  (is (= :proved (:status (law-result @report 'sum-pairs:total)))))

(deftest a-totality-law-adds-no-notes-about-its-own-clause
  (is (not (re-find #":total`: .* was never false" (:message @report))) (:message @report)))

(deftest the-prover-alone-does-not-take-a-call-past-its-requires-at-its-totality
  (testing "with no trials to find the throw, countdown is still not proved total"
    (let [r (spec/check 'writ.spec-demo.totality-spec {:seed 42 :adequacy false :trials 0 :cache false})
          t (law-result r 'countdown:total)]
      (is (not= :proved (:status t)) (pr-str t))
      (is (not (:prover-bug t))))))

(deftest a-proved-spec-asks-only-that-totality-is-tested
  (let [r (spec/check 'writ.spec-demo.total-walk-spec {:seed 42 :adequacy false})]
    (is (:ok r) (:message r))
    (is (= :tested (:status (law-result r 'total-of:total))))
    (is (= :proved (:status (law-result r 'twice:total))))))

(deftest a-total-spec-asks-that-totality-is-proved
  (let [r (spec/check 'writ.spec-demo.total-walk-spec {:seed 42 :adequacy false :require :total})]
    (is (not (:ok r)))
    (is (= :unproved (:status (law-result r 'total-of:total))))
    (is (= :proved (:status (law-result r 'twice:total))))
    (is (str/includes? (:message r) "of totality too") (:message r))
    (testing "its advice is one a spec can take: a totality law is no law of the spec's to relax"
      (is (not (str/includes? (:message r) "(law total-of:total {:require :tested")) (:message r))
      (is (str/includes? (:message r) "{:kernel true}") (:message r)))))

(deftest weakening-total-to-proved-is-a-weaker-spec
  (let [strong (spec/check 'writ.spec-demo.total-walk-spec {:seed 42 :adequacy false :require :total})
        weak (spec/check 'writ.spec-demo.total-walk-spec {:seed 42 :adequacy false})
        a (spec/attest (:writ.spec/record strong) (:writ.spec/record weak))]
    (is (some #(= {:law 'total-of:total :what :require-lowered} (select-keys % [:law :what]))
              (:weakened a))
        (pr-str a))))

(deftest a-fn-of-several-anns-is-total-on-the-inputs-one-of-them-admits
  (testing "award takes [Fresh Pos] or [Active Nat]: a fresh member and 0 fit neither"
    (let [r (spec/check 'writ.spec-demo.member-frame-spec {:seed 42 :adequacy false})
          t (law-result r 'award:total)]
      (is (not= :failed (:status t)) (pr-str (select-keys t [:status :counterexample :detail])))
      (is (= :proved (:status t))))))

(defn- vec-term [xs]
  [:sq (reduce (fn [e x] [:econs x e]) [:enil] (reverse xs)) :vector])

(deftest into-map-rejects-throwing-entries-under-totality
  (let [opts {:types {} :defs {} :tenv {} :total true}]
    (testing "invalid entry shapes are never proved total and match Jolt throws"
      (doseq [bad [(vec-term [])
                   (vec-term [[:lit 1]])
                   (vec-term [[:lit 1] [:lit 2] [:lit 3]])
                   [:lit 1]
                   [:lit :k]
                   [:lit false]]]
        (let [expr [:call 'into [:call 'array-map] (vec-term [bad])]]
          (is (nil? (sym/prove opts [] [:call 'map? expr])) (pr-str bad))
          (is (true? (sym/throws-agree? {:types {} :defs {} :tenv {}} expr {})) (pr-str bad)))))
    (testing "non-seqable source throws under totality"
      (let [expr [:call 'into [:call 'array-map] [:lit 1]]]
        (is (nil? (sym/prove opts [] [:call 'map? expr])))
        (is (true? (sym/throws-agree? {:types {} :defs {} :tenv {}} expr {})))))
    (testing "invalid entry produced over an unordered literal set is never proved total"
      (let [s [:call 'hash-set [:lit 1] [:lit 2]]
            bad-set [:call 'into [:call 'array-map] [:call 'map [:fn '[a] (vec-term ['a])] s]]
            cond-set [:call 'into [:call 'array-map]
                      [:call 'map [:fn '[a] [:if [:call '= 'a 'x] (vec-term ['a]) (vec-term ['a [:lit 1]])]] s]]
            x-opts {:types '{x Int} :defs {} :tenv {} :total true}]
        (is (nil? (sym/prove opts [] [:call 'map? bad-set])))
        (is (nil? (sym/prove x-opts [] [:call 'map? cond-set])))
        (is (sym/prove x-opts [[:call 'not= 'x [:lit 1]] [:call 'not= 'x [:lit 2]]] [:call 'map? cond-set]))
        (doseq [xv [1 2 3]]
          (is (true? (sym/throws-agree? {:types '{x Int} :defs {} :tenv {}} cond-set {'x xv})) (str xv)))))
    (testing "nil entries and filtered-out invalid entries remain total"
      (let [with-nil [:call 'into [:call 'array-map] (vec-term [[:nil] (vec-term [[:lit :a] [:lit 1]])])]
            dead-bad [:call 'into [:call 'array-map]
                      [:call 'map [:fn '[a] [:if [:call '= 'a [:lit 2]] (vec-term ['a]) (vec-term ['a [:lit 10]])]]
                       [:call 'filter [:fn '[a] [:call '= 'a [:lit 1]]]
                        [:call 'hash-set [:lit 1] [:lit 2]]]]]]
        (is (sym/prove opts [] [:call 'map? with-nil]))
        (is (sym/prove opts [] [:call '= [:lit 10] [:call 'get dead-bad [:lit 1]]]))))))

(deftest into-map-duplicate-keys-and-opaque-entries-are-not-proved-total
  (let [s [:call 'hash-set [:lit 1] [:lit 2]]
        dup [:call 'into [:call 'array-map] [:call 'map [:fn '[a] (vec-term [[:lit :k] 'a])] s]]
        opaque [:call 'into [:call 'array-map] (vec-term ['x])]]
    (is (nil? (sym/prove {:types {} :defs {} :tenv {} :total true} [] [:call 'map? dup])))
    (is (nil? (sym/prove {:types {} :defs {} :tenv {}} [] [:call '= [:lit 1] [:call 'get dup [:lit :k]]])))
    (is (nil? (sym/prove {:types {} :defs {} :tenv {}} [] [:call '= [:lit 2] [:call 'get dup [:lit :k]]])))
    (is (nil? (sym/prove {:types '{x Any} :defs {} :tenv {} :total true} [] [:call 'map? opaque])))))
