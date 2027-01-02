(ns writ.total-test
  "Totality: every signed fn returns, without throwing, on every input its
  ann admits, as proving a law in Lynx proves the code returns."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.prove :as prover]
            [writ.prove.check :as check]
            [writ.prove.scheme :as sc]
            [writ.prove.translate :as tr]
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

(deftest forged-rewriting-trace-cannot-prove-totality
  (let [[defs own] (prover/definitions [['writ.spec-demo.totality
                                         '[(ns writ.spec-demo.totality)
                                           (defn ratio [a b] (quot a b))]]])
        opts {:defs defs :tenv {} :types '{a Nat b Nat} :total true}
        g (sc/goal (tr/context own) '[a b] '(or (writ.spec-demo.totality/ratio a b) true))]
    (testing "a forged rewriting trace is rejected for a :total obligation"
      (let [res (check/check-proof opts g {:by :cases :proofs [{:by :rewriting}]})]
        (is (not (:ok res)))
        (is (re-find #"totality" (str (:reason res))))))
    (testing "a forged induction trace is rejected for a :total obligation"
      (let [res (check/check-proof opts g {:by :induction :on 'a :ty 'Nat
                                           :cases [{:case "a = 0" :proof [{:by :rewriting}]}
                                                   {:case "a = a-p + 1" :proof [{:by :rewriting}]}]})]
        (is (not (:ok res)))
        (is (re-find #"totality" (str (:reason res))))))))

(deftest case-split-avoids-variable-capture
  (let [tenv '{Box {:arity 0 :params [] :ctors {Box {:fields [Int]}}}}
        opts {:defs {} :tenv tenv :types '{x Box x-box1 Int}}
        throw-body '(if (not= (second x) x-box1) (nth [] 0) true)
        throw-prop (list 'forall '[x Box] (list 'forall '[x-box1 Int] throw-body))
        false-body '(= (second x) x-box1)
        false-prop (list 'forall '[x Box] (list 'forall '[x-box1 Int] false-body))
        valid-body '(if (= (second x) x-box1) true true)
        valid-prop (list 'forall '[x Box] (list 'forall '[x-box1 Int] valid-body))]
    (testing "deterministic fresh-name avoidance on colliding taken sets"
      (let [[[v1 t1]] (sc/data-cases opts 'x '#{x x-box1})
            [[v2 t2]] (sc/data-cases opts 'x '#{x x-box1 x-box1-1})]
        (is (= '{x-box1-1 Int} t1))
        (is (= '[:sq [:econs [:lit :Box] [:econs x-box1-1 [:enil]]]] v1))
        (is (= '{x-box1-2 Int} t2))
        (is (= '[:sq [:econs [:lit :Box] [:econs x-box1-2 [:enil]]]] v2))))
    (testing "throwing branch with colliding binder x-box1 is not proved total, nor is a false equality proved true"
      (is (not (:proved (prover/prove-law {:prop throw-prop :defs {} :own {} :tenv tenv
                                           :target 'none :allow-vacuous true :total true}))))
      (is (not (:proved (prover/prove-law {:prop false-prop :defs {} :own {} :tenv tenv
                                           :target 'none :allow-vacuous true :total false}))))
      (let [g-throw (sc/goal (tr/context {}) '[x x-box1] throw-body)
            g-false (sc/goal (tr/context {}) '[x x-box1] false-body)
            forged {:by :cases :proofs [{:by :data-cases :on 'x :cases [{:by :rewriting}]}]}]
        (is (not (:ok (check/check-proof (assoc opts :total true) g-throw forged))))
        (is (not (:ok (check/check-proof opts g-false forged))))))
    (testing "valid law with colliding binder x-box1 proves and replays cleanly"
      (doseq [total? [false true]]
        (let [res (prover/prove-law {:prop valid-prop :defs {} :own {} :tenv tenv
                                     :target 'none :allow-vacuous true :total total?})
              g (sc/goal (tr/context {}) '[x x-box1] valid-body)
              replay (check/check-proof (assoc opts :total total?) g (:trace res))]
          (is (:proved res) (str "total?=" total?))
          (is (:ok replay) (pr-str replay)))))))

(deftest scalar-fold-over-list-totality
  (let [[defs own]
        (prover/definitions
         [['writ.total-test.folds
           '[(ns writ.total-test.folds)
             (defn sum-list [xs] (reduce + 0 xs))
             (defn throw-before-sum [xs] (let [_ (nth [] 0)] (reduce + 0 xs)))
             (defn throw-on-elem [xs] (reduce (fn [a x] (if (= x 3) (nth [] 0) (+ a x))) 0 xs))
             (defn bad-acc-type [xs] (reduce (fn [a x] (if (= x 3) "oops" (+ a x))) 0 xs))
             (defn throw-on-neg-acc [xs] (reduce (fn [a x] (if (neg? a) (nth [] 0) (+ a x))) 0 xs))]]])
        check-total (fn [fname]
                      (let [q (symbol "writ.total-test.folds" (name fname))
                            prop (list 'forall '[xs (List Nat)] (list 'or (list q 'xs) true))
                            res (prover/prove-law {:prop prop :defs defs :own own :tenv {}
                                                   :target 'writ.total-test.folds :total true})
                            g (sc/goal (tr/context own) '[xs] (list 'or (list q 'xs) true))]
                        [res g]))]
    (testing "total scalar fold over (List Nat) is proved symbolically, replays, and hints accumulator"
      (let [[res g] (check-total 'sum-list)
            replay (check/check-proof {:defs defs :tenv {} :types '{xs (List Nat)} :total true}
                                      g (:trace res))]
        (is (:proved res) (pr-str res))
        (is (:ok replay) (pr-str replay))
        (is (str/includes? (:summary res) "generalising the accumulator") (:summary res))))
    (testing "folds that throw before, throw on an element, break accumulator kind, or depend on acc invariant are not proved total"
      (doseq [fname '[throw-before-sum throw-on-elem bad-acc-type throw-on-neg-acc]]
        (let [[res] (check-total fname)]
          (is (not (:proved res)) (str fname ": " (pr-str res))))))))

(deftest scalar-fold-wrong-arity-and-get-default-regressions
  (let [[defs own]
        (prover/definitions
         [['writ.total-test.round5
           '[(ns writ.total-test.round5)
             (defn unary-step [a] a)
             (defn binary-step [a x] (+ a x))
             (defn fold-unary-fn [xs] (reduce (fn [a] a) 0 xs))
             (defn fold-inc [xs] (reduce inc 0 xs))
             (defn fold-unary-dfn [xs] (reduce unary-step 0 xs))
             (defn fold-binary-dfn [xs] (reduce binary-step 0 xs))
             (defn fold-get-default [xs]
               (reduce (fn [a s] (if (= (get s 0 0) (get s 0 1)) a (nth [] 0))) 0 xs))
             (defn direct-get-default [s]
               (if (= (get s 0 0) (get s 0 1)) true (nth [] 0)))
             (defn fold-merged-lists [c xs ys]
               (reduce + 0 (if c xs ys)))
             (defn fold-false-list-ok [xs]
               (reduce (fn [a x] (if x (nth [] 0) a)) 0 xs))
             (defn fold-false-list-throws [xs]
               (reduce (fn [a x] (if (false? x) (nth [] 0) a)) 0 xs))]]])
        prove-fn (fn [fname types]
                   (let [q (symbol "writ.total-test.round5" (name fname))
                         args (vec (keys types))
                         body (list 'or (apply list q args) true)
                         prop (reduce (fn [acc [v ty]] (list 'forall [v ty] acc))
                                      body
                                      (reverse (seq types)))
                         res (prover/prove-law {:prop prop :defs defs :own own :tenv {}
                                                :target 'writ.total-test.round5 :total true})
                         g (sc/goal (tr/context own) args body)]
                     [res g]))]
    (let [[res-valid g-valid] (prove-fn 'fold-binary-dfn {'xs '(List Nat)})
          cert (get-in (:trace res-valid) [:proofs 0 :certificate])]
      (testing "valid 2-arg defn fold callback still proves total and replays"
        (let [replay (check/check-proof {:defs defs :tenv {} :types {'xs '(List Nat)} :total true}
                                        g-valid (:trace res-valid))]
          (is (:proved res-valid) (pr-str res-valid))
          (is (some? cert) (pr-str (:trace res-valid)))
          (is (:ok replay) (pr-str replay))))
      (testing "wrong-arity fold callbacks are rejected for totality and forged symbolic replay"
        (let [forged {:by :cases :proofs [{:by :symbolic :certificate cert}]}]
          (doseq [fname '[fold-unary-fn fold-inc fold-unary-dfn]]
            (let [[res g] (prove-fn fname {'xs '(List Nat)})]
              (is (not (:proved res)) (str fname ": " (pr-str res)))
              (is (not (:ok (check/check-proof {:defs defs :tenv {} :types {'xs '(List Nat)} :total true}
                                               g forged)))
                  (str fname " forged replay must fail")))))))
    (testing "unknown get cache key includes default argument (fold and direct)"
      (let [[res-fold] (prove-fn 'fold-get-default {'xs '(List String)})
            [res-direct] (prove-fn 'direct-get-default {'s 'String})]
        (is (not (:proved res-fold)) (pr-str res-fold))
        (is (not (:proved res-direct)) (pr-str res-direct))))
    (testing "merged (if c xs ys) of two (List Nat)s preserves :elem-ty and folds totally"
      (let [types {'c 'Bool 'xs '(List Nat) 'ys '(List Nat)}
            [res g] (prove-fn 'fold-merged-lists types)
            replay (check/check-proof {:defs defs :tenv {} :types types :total true}
                                      g (:trace res))]
        (is (:proved res) (pr-str res))
        (is (:ok replay) (pr-str replay))))
    (testing "(List false) folds with contains? check on :elem-ty"
      (let [types {'xs '(List false)}
            [res-ok g-ok] (prove-fn 'fold-false-list-ok types)
            replay-ok (check/check-proof {:defs defs :tenv {} :types types :total true}
                                         g-ok (:trace res-ok))
            [res-bad] (prove-fn 'fold-false-list-throws types)]
        (is (:proved res-ok) (pr-str res-ok))
        (is (:ok replay-ok) (pr-str replay-ok))
        (is (not (:proved res-bad)) (pr-str res-bad))))))

(deftest round6-strictly-entry-and-zero-arg-comp-regressions
  (let [tenv '{Box {:arity 0 :params [] :ctors {Box {:fields [Int]}}}}
        [defs own]
        (prover/definitions
         [['writ.total-test.round6
           '[(ns writ.total-test.round6)
             (defn fold-ok-int [xs] (reduce (fn [a _] a) 0 xs))
             (defn fold-unused-count [xs] (reduce (fn [a x] (let [_ (count x)] a)) 0 xs))
             (defn filterv-key-box [xs] (filterv key xs))
             (defn filterv-pos-val-map [m] (filterv (comp pos? val) m))
             (defn every-key-val-map [m] (every? (fn [e] (and (keyword? (key e)) (integer? (val e)))) m))
             (defn map-key-sorted-map [m] (mapv key (sort-by val m)))
             (defn fold-comp-zero [xs] (reduce (comp) 0 xs))
             (defn fold-nested-comp-zero [xs] (reduce (fn [a x] (reduce (comp) a [x])) 0 xs))]]])
        prove-fn (fn [fname types]
                   (let [q (symbol "writ.total-test.round6" (name fname))
                         args (vec (keys types))
                         body (list 'or (apply list q args) true)
                         prop (reduce (fn [acc [v ty]] (list 'forall [v ty] acc))
                                      body
                                      (reverse (seq types)))
                         res (prover/prove-law {:prop prop :defs defs :own own :tenv tenv
                                                :target 'writ.total-test.round6 :total true})
                         g (sc/goal (tr/context own) args body)]
                     [res g]))]
    (testing "unused throwing taking-apart call in let is not discarded by strictly"
      (let [types {'xs '(List Int)}
            [res-ok] (prove-fn 'fold-ok-int types)
            cert (get-in (:trace res-ok) [:proofs 0 :certificate])
            [res-bad g-bad] (prove-fn 'fold-unused-count types)
            forged {:by :cases :proofs [{:by :symbolic :certificate cert}]}]
        (is (:proved res-ok) (pr-str res-ok))
        (is (some? cert) (pr-str (:trace res-ok)))
        (is (not (:proved res-bad)) (pr-str res-bad))
        (is (not (:ok (check/check-proof {:defs defs :tenv tenv :types types :total true}
                                         g-bad forged)))
            "forged replay with genuine certificate must reject unused throwing count")))
    (testing "key/val reject 2-element data vectors while accepting genuine map entries"
      (let [[res-box] (prove-fn 'filterv-key-box {'xs '(Vec Box)})
            map-types {'m '(Map Keyword Int)}
            [res-filt g-filt] (prove-fn 'filterv-pos-val-map map-types)
            [res-every g-every] (prove-fn 'every-key-val-map map-types)
            [res-sort g-sort] (prove-fn 'map-key-sorted-map map-types)]
        (is (not (:proved res-box)) (pr-str res-box))
        (is (:proved res-filt) (pr-str res-filt))
        (is (:ok (check/check-proof {:defs defs :tenv tenv :types map-types :total true}
                                    g-filt (:trace res-filt))))
        (is (:proved res-every) (pr-str res-every))
        (is (:ok (check/check-proof {:defs defs :tenv tenv :types map-types :total true}
                                    g-every (:trace res-every))))
        (is (:proved res-sort) (pr-str res-sort))
        (is (:ok (check/check-proof {:defs defs :tenv tenv :types map-types :total true}
                                    g-sort (:trace res-sort))))))
    (testing "0-arg (comp) enforces 1-arg identity arity in direct and nested folds"
      (doseq [fname '[fold-comp-zero fold-nested-comp-zero]]
        (let [[res] (prove-fn fname {'xs '(List Nat)})]
          (is (not (:proved res)) (str fname ": " (pr-str res))))))))
