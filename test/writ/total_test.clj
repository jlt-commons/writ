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

(defn- prove-total-fn
  "Build and prove a :total law for fn `fname` in `target`, returning
  `[prove-result goal]`."
  [{:keys [defs own tenv target]} fname types]
  (let [q (symbol (name target) (name fname))
        args (vec (keys types))
        body (list 'or (apply list q args) true)
        prop (reduce (fn [acc [v ty]] (list 'forall [v ty] acc))
                     body
                     (reverse (seq types)))
        res (prover/prove-law {:prop prop :defs defs :own own :tenv (or tenv {})
                               :target target :total true})
        g (sc/goal (tr/context own) args body)]
    [res g]))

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
        env {:defs defs :own own :tenv {} :target 'writ.total-test.folds}]
    (testing "total scalar fold over (List Nat) is proved symbolically, replays, and hints accumulator"
      (let [[res g] (prove-total-fn env 'sum-list {'xs '(List Nat)})
            replay (check/check-proof {:defs defs :tenv {} :types '{xs (List Nat)} :total true}
                                      g (:trace res))]
        (is (:proved res) (pr-str res))
        (is (:ok replay) (pr-str replay))
        (is (str/includes? (:summary res) "generalising the accumulator") (:summary res))))
    (testing "folds that throw before, throw on an element, break accumulator kind, or depend on acc invariant are not proved total"
      (doseq [fname '[throw-before-sum throw-on-elem bad-acc-type throw-on-neg-acc]]
        (let [[res] (prove-total-fn env fname {'xs '(List Nat)})]
          (is (not (:proved res)) (str fname ": " (pr-str res))))))))

(deftest scalar-fold-wrong-arity-and-get-default-regressions
  (let [[defs own]
        (prover/definitions
         [['writ.total-test.arity-and-get
           '[(ns writ.total-test.arity-and-get)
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
        env {:defs defs :own own :tenv {} :target 'writ.total-test.arity-and-get}]
    (let [[res-valid g-valid] (prove-total-fn env 'fold-binary-dfn {'xs '(List Nat)})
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
            (let [[res g] (prove-total-fn env fname {'xs '(List Nat)})]
              (is (not (:proved res)) (str fname ": " (pr-str res)))
              (is (not (:ok (check/check-proof {:defs defs :tenv {} :types {'xs '(List Nat)} :total true}
                                               g forged)))
                  (str fname " forged replay must fail")))))))
    (testing "unknown get cache key includes default argument (fold and direct)"
      (let [[res-fold] (prove-total-fn env 'fold-get-default {'xs '(List String)})
            [res-direct] (prove-total-fn env 'direct-get-default {'s 'String})]
        (is (not (:proved res-fold)) (pr-str res-fold))
        (is (not (:proved res-direct)) (pr-str res-direct))))
    (testing "merged (if c xs ys) of two (List Nat)s preserves :elem-ty and folds totally"
      (let [types {'c 'Bool 'xs '(List Nat) 'ys '(List Nat)}
            [res g] (prove-total-fn env 'fold-merged-lists types)
            replay (check/check-proof {:defs defs :tenv {} :types types :total true}
                                      g (:trace res))]
        (is (:proved res) (pr-str res))
        (is (:ok replay) (pr-str replay))))
    (testing "(List false) folds with contains? check on :elem-ty"
      (let [types {'xs '(List false)}
            [res-ok g-ok] (prove-total-fn env 'fold-false-list-ok types)
            replay-ok (check/check-proof {:defs defs :tenv {} :types types :total true}
                                         g-ok (:trace res-ok))
            [res-bad] (prove-total-fn env 'fold-false-list-throws types)]
        (is (:proved res-ok) (pr-str res-ok))
        (is (:ok replay-ok) (pr-str replay-ok))
        (is (not (:proved res-bad)) (pr-str res-bad))))))

(deftest unused-and-shadowed-let-bindings-preserve-throws
  (let [[defs own]
        (prover/definitions
         [['writ.total-test.strict-let
           '[(ns writ.total-test.strict-let)
             (defn fold-ok-int [xs] (reduce (fn [a _] a) 0 xs))
             (defn fold-unused-count [xs] (reduce (fn [a x] (let [_ (count x)] a)) 0 xs))
             (defn fold-shadowed-count [xs] (reduce (fn [a x] (let [y (count x) y a] y)) 0 xs))
             (defn fold-shadowed-count-gap [xs] (reduce (fn [a x] (let [y (count x) z 1 y a] y)) 0 xs))
             (defn direct-shadowed-count [x a] (let [y (count x) y a] y))
             (defn fold-read-before-shadow [xs] (reduce (fn [a x] (let [y (+ a x) y (+ y 1)] y)) 0 xs))]]])
        env {:defs defs :own own :tenv {} :target 'writ.total-test.strict-let}
        list-types {'xs '(List Int)}
        [res-ok] (prove-total-fn env 'fold-ok-int list-types)
        cert (get-in (:trace res-ok) [:proofs 0 :certificate])
        forged {:by :cases :proofs [{:by :symbolic :certificate cert}]}]
    (is (:proved res-ok) (pr-str res-ok))
    (is (some? cert) (pr-str (:trace res-ok)))
    (testing "unused and shadowed throwing calls in let are rejected for totality and forged replay"
      (doseq [fname '[fold-unused-count fold-shadowed-count fold-shadowed-count-gap]]
        (let [[res-bad g-bad] (prove-total-fn env fname list-types)]
          (is (not (:proved res-bad)) (str fname ": " (pr-str res-bad)))
          (is (not (:ok (check/check-proof {:defs defs :tenv {} :types list-types :total true}
                                           g-bad forged)))
              (str fname " forged replay must reject throwing let binding")))))
    (testing "direct shadowed throwing let binding is rejected for totality and forged replay"
      (let [types {'x 'Int 'a 'Int}
            [res-bad g-bad] (prove-total-fn env 'direct-shadowed-count types)]
        (is (not (:proved res-bad)) (pr-str res-bad))
        (is (not (:ok (check/check-proof {:defs defs :tenv {} :types types :total true}
                                         g-bad {:by :cases :proofs [{:by :symbolic}]}))))))
    (testing "binding read by its own shadowing init still proves total and replays"
      (let [[res g] (prove-total-fn env 'fold-read-before-shadow list-types)]
        (is (:proved res) (pr-str res))
        (is (:ok (check/check-proof {:defs defs :tenv {} :types list-types :total true}
                                    g (:trace res))))))))

(deftest map-entry-provenance-for-key-and-val
  (let [tenv '{Box {:arity 0 :params [] :ctors {Box {:fields [Int]}}}}
        [defs own]
        (prover/definitions
         [['writ.total-test.map-entry
           '[(ns writ.total-test.map-entry)
             (defn filterv-key-box [xs] (filterv key xs))
             (defn filterv-pos-val-map [m] (filterv (comp pos? val) m))
             (defn every-key-val-map [m] (every? (fn [e] (and (keyword? (key e)) (integer? (val e)))) m))
             (defn map-key-sorted-map [m] (mapv key (sort-by val m)))
             (defn set-invoke-plain-vec-entry [_]
               (every? (fn [e] (let [s (hash-set [:a 1])] (if (s e) (key (s e)) true))) {:a 1}))
             (defn set-get-plain-vec-entry [_]
               (every? (fn [e] (let [s (hash-set [:a 1])] (if (get s e) (key (get s e)) true))) {:a 1}))
             (defn set-mixed-plain-and-entry [_]
               (every? (fn [e] (let [s (set [e [:a 1]])] (if (s e) (key (s e)) true))) {:a 1}))
             (defn set-opaque-invoke-entry [s]
               (every? (fn [e] (if (s e) (key (s e)) true)) {:a 1}))
             (defn set-opaque-get-entry [s]
               (every? (fn [e] (if (get s e) (key (get s e)) true)) {:a 1}))
             (defn set-invoke-genuine-entry [_]
               (every? (fn [e] (let [s (hash-set e)] (if (s e) (key (s e)) true))) {:a 1}))
             (defn set-get-genuine-entry [_]
               (every? (fn [e] (let [s (hash-set e)] (if (get s e) (key (get s e)) true))) {:a 1}))]]])
        env {:defs defs :own own :tenv tenv :target 'writ.total-test.map-entry}]
    (testing "key/val reject 2-element data vectors while accepting genuine map entries"
      (let [[res-box] (prove-total-fn env 'filterv-key-box {'xs '(Vec Box)})
            map-types {'m '(Map Keyword Int)}
            [res-filt g-filt] (prove-total-fn env 'filterv-pos-val-map map-types)
            [res-every g-every] (prove-total-fn env 'every-key-val-map map-types)
            [res-sort g-sort] (prove-total-fn env 'map-key-sorted-map map-types)]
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
    (testing "set lookup and get never leak :entry from lookup arg onto stored plain vectors or opaque sets"
      (doseq [fname '[set-invoke-plain-vec-entry set-get-plain-vec-entry set-mixed-plain-and-entry]]
        (let [[res] (prove-total-fn env fname {'_ 'Int})]
          (is (not (:proved res)) (str fname ": " (pr-str res)))))
      (doseq [fname '[set-opaque-invoke-entry set-opaque-get-entry]]
        (let [[res] (prove-total-fn env fname {'s '(Set (Tuple Keyword Int))})]
          (is (not (:proved res)) (str fname ": " (pr-str res))))))
    (testing "set lookup and get preserve :entry when stored element is a genuine map entry"
      (doseq [fname '[set-invoke-genuine-entry set-get-genuine-entry]]
        (let [types {'_ 'Int}
              [res g] (prove-total-fn env fname types)]
          (is (:proved res) (str fname ": " (pr-str res)))
          (is (:ok (check/check-proof {:defs defs :tenv tenv :types types :total true}
                                      g (:trace res)))
              (str fname " replay")))))))

(deftest zero-arg-comp-enforces-unary-arity
  (let [[defs own]
        (prover/definitions
         [['writ.total-test.zero-comp
           '[(ns writ.total-test.zero-comp)
             (defn fold-comp-zero [xs] (reduce (comp) 0 xs))
             (defn fold-nested-comp-zero [xs] (reduce (fn [a x] (reduce (comp) a [x])) 0 xs))]]])
        env {:defs defs :own own :tenv {} :target 'writ.total-test.zero-comp}]
    (doseq [fname '[fold-comp-zero fold-nested-comp-zero]]
      (let [[res] (prove-total-fn env fname {'xs '(List Nat)})]
        (is (not (:proved res)) (str fname ": " (pr-str res)))))))

(deftest set-lookup-preserves-stored-kind-and-duplicate-elements
  (let [[defs own]
        (prover/definitions
         [['writ.total-test.set-kind
           '[(ns writ.total-test.set-kind)
             (defn opaque-get-list-assumes-non-vector [s]
               (if (vector? (get s (list 1 2))) (nth [] 0) true))
             (defn opaque-invoke-list-assumes-non-vector [s]
               (if (vector? (s (list 1 2))) (nth [] 0) true))
             (defn opaque-get-equals-arg [s]
               (if (contains? s (list 1 2))
                 (if (= (get s (list 1 2)) (list 1 2)) true (nth [] 0))
                 true))
             (defn dup-nested-kind-get [_]
               (let [s (conj (hash-set [[1]]) [(list 1)])]
                 (if (vector? (first (get s [[1]]))) (nth [] 0) true)))
             (defn dup-nested-kind-invoke [_]
               (let [s (conj (hash-set [[1]]) [(list 1)])]
                 (if (vector? (first (s [[1]]))) (nth [] 0) true)))
             (defn dup-paired-kind-get [_]
               (let [s (conj (hash-set [[1] (list 1)]) [(list 1) [1]])
                     r (get s [[1] [1]])]
                 (if (not= (vector? (first r)) (vector? (second r))) (nth [] 0) true)))
             (defn dup-paired-kind-invoke [_]
               (let [s (conj (hash-set [[1] (list 1)]) [(list 1) [1]])
                     r (s [[1] [1]])]
                 (if (not= (vector? (first r)) (vector? (second r))) (nth [] 0) true)))
             (defn seqv-set-get-nested-kind [s xs]
               (let [r (get (conj s [(list 1)]) xs)]
                 (if (and r (seq r) (not (vector? (first r)))) (nth [] 0) true)))
             (defn seqv-set-invoke-nested-kind [s xs]
               (let [r ((conj s [(list 1)]) xs)]
                 (if (and r (seq r) (not (vector? (first r)))) (nth [] 0) true)))]]])
        env {:defs defs :own own :tenv {} :target 'writ.total-test.set-kind}
        set-types {'s '(Set (Tuple Int Int))}
        seqv-set-types {'s '(Set (Vec (Tuple Int))) 'xs '(Vec (Tuple Int))}
        [res-eq g-eq] (prove-total-fn env 'opaque-get-equals-arg set-types)
        cert (get-in (:trace res-eq) [:proofs 0 :certificate])
        forged {:by :cases :proofs [{:by :symbolic :certificate cert}]}]
    (testing "unknown-set lookup still preserves Clojure value equality with the lookup key"
      (is (:proved res-eq) (pr-str res-eq))
      (is (some? cert) (pr-str (:trace res-eq)))
      (is (:ok (check/check-proof {:defs defs :tenv {} :types set-types :total true}
                                  g-eq (:trace res-eq)))))
    (testing "unknown-set lookup of a list does not assume the stored element is not a vector"
      (doseq [fname '[opaque-get-list-assumes-non-vector opaque-invoke-list-assumes-non-vector]]
        (let [[res g] (prove-total-fn env fname set-types)]
          (is (not (:proved res)) (str fname ": " (pr-str res)))
          (is (not (:ok (check/check-proof {:defs defs :tenv {} :types set-types :total true}
                                           g forged)))
              (str fname " forged replay must fail")))))
    (testing "duplicate equal elements differing in nested :kind keep all representatives reachable"
      (doseq [fname '[dup-nested-kind-get dup-nested-kind-invoke]]
        (let [[res] (prove-total-fn env fname {'_ 'Int})]
          (is (not (:proved res)) (str fname ": " (pr-str res))))))
    (testing "merging equal-length vector and seq arms preserves guarded unions instead of correlating vector?"
      (doseq [fname '[dup-paired-kind-get dup-paired-kind-invoke]]
        (let [[res g] (prove-total-fn env fname {'_ 'Int})]
          (is (not (:proved res)) (str fname ": " (pr-str res)))
          (is (not (:ok (check/check-proof {:defs defs :tenv {} :types {'_ 'Int} :total true}
                                           g forged)))
              (str fname " forged replay must fail")))))
    (testing "unknown-set lookup of unbounded :seqv does not reconstruct original nested element kinds"
      (doseq [fname '[seqv-set-get-nested-kind seqv-set-invoke-nested-kind]]
        (let [[res g] (prove-total-fn env fname seqv-set-types)]
          (is (not (:proved res)) (str fname ": " (pr-str res)))
          (is (not (:ok (check/check-proof {:defs defs :tenv {} :types seqv-set-types :total true}
                                           g forged)))
              (str fname " forged replay must fail")))))))

(deftest unknown-set-membership-and-opaque-lookup-reject-unsound-assumptions
  (let [[defs own]
        (prover/definitions
         [['writ.total-test.opaque-set
           '[(ns writ.total-test.opaque-set)
             (defn get-list-in-tuple-set [s x]
               (if (get s x) (nth [] 0) true))
             (defn invoke-list-in-tuple-set [s x]
               (if (s x) (nth [] 0) true))
             (defn contains-list-in-tuple-set [s x]
               (if (contains? s x) (nth [] 0) true))
             (defn get-nested-list-in-tuple-set [s x]
               (if (get s [x]) (nth [] 0) true))
             (defn invoke-nested-list-in-tuple-set [s x]
               (if (s [x]) (nth [] 0) true))
             (defn get-vec-in-tuple-set [s xs]
               (if (get s xs) (nth [] 0) true))
             (defn invoke-vec-in-tuple-set [s xs]
               (if (s xs) (nth [] 0) true))
             (defn get-int-in-keyword-set [s n]
               (if (get s n) (nth [] 0) true))
             (defn get-conj-any-correlates-vector [s x y]
               (let [r (get (conj s y) x)]
                 (if (and r (vector? x) (not (vector? r))) (nth [] 0) true)))
             (defn invoke-conj-any-correlates-vector [s x y]
               (let [r ((conj s y) x)]
                 (if (and r (vector? x) (not (vector? r))) (nth [] 0) true)))]]])
        env {:defs defs
             :own own
             :tenv {}
             :target 'writ.total-test.opaque-set}
        mismatch-types {'s '(Set Keyword) 'n 'Int}
        [res-ok g-ok] (prove-total-fn env 'get-int-in-keyword-set mismatch-types)
        cert (get-in (:trace res-ok) [:proofs 0 :certificate])
        forged {:by :cases :proofs [{:by :symbolic :certificate cert}]}]
    (testing "definite scalar type mismatch in unknown set still proves absent and replays"
      (is (:proved res-ok) (pr-str res-ok))
      (is (some? cert) (pr-str (:trace res-ok)))
      (is (:ok (check/check-proof {:defs defs :tenv {} :types mismatch-types :total true}
                                  g-ok (:trace res-ok)))))
    (testing "opaque list lookup in unknown tuple set is rejected for totality and forged replay"
      (let [types {'s '(Set (Tuple Int)) 'x '(List Int)}]
        (doseq [fname '[get-list-in-tuple-set invoke-list-in-tuple-set contains-list-in-tuple-set]]
          (let [[res g] (prove-total-fn env fname types)]
            (is (not (:proved res)) (str fname ": " (pr-str res)))
            (is (not (:ok (check/check-proof {:defs defs :tenv {} :types types :total true}
                                             g forged)))
                (str fname " forged replay must fail"))))))
    (testing "nested opaque list in tuple lookup against unknown set is rejected"
      (let [types {'s '(Set (Tuple (Tuple Int))) 'x '(List Int)}]
        (doseq [fname '[get-nested-list-in-tuple-set invoke-nested-list-in-tuple-set]]
          (let [[res g] (prove-total-fn env fname types)]
            (is (not (:proved res)) (str fname ": " (pr-str res)))
            (is (not (:ok (check/check-proof {:defs defs :tenv {} :types types :total true}
                                             g forged)))
                (str fname " forged replay must fail"))))))
    (testing "unbounded Vec lookup against unknown tuple set is rejected"
      (let [types {'s '(Set (Tuple Int)) 'xs '(Vec Int)}]
        (doseq [fname '[get-vec-in-tuple-set invoke-vec-in-tuple-set]]
          (let [[res g] (prove-total-fn env fname types)]
            (is (not (:proved res)) (str fname ": " (pr-str res)))
            (is (not (:ok (check/check-proof {:defs defs :tenv {} :types types :total true}
                                             g forged)))
                (str fname " forged replay must fail"))))))
    (testing "opaque Any hit from (conj s y) does not correlate vector? between x and hit"
      (let [types {'s '(Set Int) 'x 'Any 'y 'Any}]
        (doseq [fname '[get-conj-any-correlates-vector invoke-conj-any-correlates-vector]]
          (let [[res g] (prove-total-fn env fname types)]
            (is (not (:proved res)) (str fname ": " (pr-str res)))
            (is (not (:ok (check/check-proof {:defs defs :tenv {} :types types :total true}
                                             g forged)))
                (str fname " forged replay must fail"))))))))
