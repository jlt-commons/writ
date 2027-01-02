(ns writ.symbolic-test
  "Symbolic evaluation agrees with running the code: for concrete inputs,
  the formula for (= (f x) out) holds exactly when f returns out."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.edn :as edn]
            [clojure.java.io]
            [writ.book]
            [writ.prove :as prover]
            [writ.prove.symbolic :as sym]
            [writ.prove.symbolic.state :as sym-state]
            [writ.prove.term :as term]
            [writ.spec :as spec]
            [writ.work :as work]
            [jolt.fs :as fs]
            [clojure.string :as str]))

(require 'writ.spec-demo.shapes 'writ.spec-demo.signal 'writ.spec-demo.court 'writ.spec-demo.ledger-off
         'writ.spec-demo.tpc-all-votes-spec)

(defn- defs-of [ns-sym file]
  (first (prover/definitions [[ns-sym (writ.book/read-forms (clojure.java.io/resource file))]])))

(def ^:private tenv
  {'Shape {:arity 0 :params [] :ctors {'Square {:fields ['Int]}
                                       'Rect {:fields ['Int 'Int]}
                                       'Dot {:fields []}}}
   'Key {:arity 0 :params [] :ctors {'Idle {:fields []} 'Up {:fields []} 'Down {:fields []}}}})

(defn- term-of
  "The term for a value: a literal, a list or a set of them."
  [v]
  (cond (sequential? v) [:sq (reduce (fn [e x] [:econs (term-of x) e]) [:enil] (reverse v))]
        (set? v) (into [:call 'hash-set] (map term-of v))
        :else [:lit v]))

(defn- check [defs types f args envs]
  (doseq [env envs]
    (let [opts {:types types :defs defs :tenv tenv}
          actual (try (apply (resolve f) (map env args)) (catch Throwable _ ::threw))
          call (into [:app f] args)]
      (when-not (= ::threw actual)
        (is (true? (sym/agrees? opts [:call '= call (term-of actual)] env))
            (str f " at " env " is " (pr-str actual))))
      (is (true? (sym/agrees? opts [:call '= call [:lit :not-a-result]] env))
          (str f " at " env " is not :not-a-result")))))

(deftest data-with-fields-and-defaults
  (let [defs (defs-of 'writ.spec-demo.shapes "writ/spec_demo/shapes.clj")
        shapes (for [a [-3 0 2 7] b [-1 5]] [[:Square a] [:Rect a b] [:Dot]])]
    (check defs '{s Shape} 'writ.spec-demo.shapes/perimeter '[s]
           (for [s (distinct (apply concat shapes))] {'s s}))
    (check defs '{s Shape} 'writ.spec-demo.shapes/grow '[s]
           (for [s (distinct (apply concat shapes))] {'s s}))))

(deftest branches-and-division
  (let [defs (defs-of 'writ.spec-demo.shapes "writ/spec_demo/shapes.clj")]
    (check defs '{n Int} 'writ.spec-demo.shapes/bucket '[n]
           (for [n [-17 -1 0 1 5 9 10 11 99 -100]] {'n n}))))

(deftest nth-with-a-default-on-a-tuple
  (let [defs (defs-of 'writ.spec-demo.shapes "writ/spec_demo/shapes.clj")]
    (check defs '{xs (Tuple Int Keyword Int) i Int} 'writ.spec-demo.shapes/pick '[xs i]
           (for [i [-1 0 1 2 3 7]] {'xs [4 :k -2] 'i i}))))

(deftest the-demos-agree
  (let [defs (defs-of 'writ.spec-demo.signal "writ/spec_demo/signal.clj")]
    (check defs '{l (Tuple Keyword Nat)} 'writ.spec-demo.signal/tick '[l]
           (for [p [:Green :Yellow :Red :Blue] t [0 4 5 29 30 31]] {'l [p t]})))
  (let [defs (defs-of 'writ.spec-demo.court "writ/spec_demo/court.clj")]
    (check defs '{y Int k Key} 'writ.spec-demo.court/move '[y k]
           (for [y [-9 0 1 36 37 38 99] k [[:Up] [:Down] [:Idle]]] {'y y 'k k}))))

(deftest outside-is-said-not-guessed
  (testing "a product of two unknowns is not linear: it is some integer, the same for the
            same factors, so it is read, but not exactly"
    (let [defs (defs-of 'writ.spec-demo.shapes "writ/spec_demo/shapes.clj")
          r (sym/agrees? {:types '{s Shape} :defs defs :tenv tenv}
                         [:call '= [:app 'writ.spec-demo.shapes/area 's] [:lit 9]]
                         {'s [:Square 3]})]
      (is (not= :outside r))
      (is (not (true? r)) "nothing of multiplication is known of it")))
  (let [defs (defs-of 'writ.spec-demo.sort "writ/spec_demo/sort.clj")]
    (require 'writ.spec-demo.sort)
    (is (= :outside (sym/agrees? {:types '{xs (List Nat)} :defs defs :tenv {}}
                                 [:app 'writ.spec-demo.sort/isort 'xs] {'xs [3 1]})))))

(deftest sets-agree
  (require 'writ.spec-demo.cells)
  (let [defs (defs-of 'writ.spec-demo.cells "writ/spec_demo/cells.clj")
        worlds [#{} #{[0 0]} #{[0 1] [1 1] [2 1]} #{[0 0] [1 0] [0 1] [1 1]} #{[5 5] [-3 2]}]]
    (check defs '{c (Tuple Int Int)} 'writ.spec-demo.cells/neighbours '[c]
           (for [c [[0 0] [-4 9]]] {'c c}))
    (testing "membership in a stepped world of unknown size"
      (doseq [w worlds, cell [[0 0] [1 1] [1 0] [4 4]]]
        (let [opts {:types '{w (Set (Tuple Int Int)) cell (Tuple Int Int)} :defs defs :tenv {}}
              g [:call 'contains? [:app 'writ.spec-demo.cells/step 'w] 'cell]]
          ;; w is a predicate the solver may choose; pinning a finite set
          ;; to it is outside, so only the cell is pinned, and the check
          ;; is that the formula is not refuted at the real value
          (is (not= false (sym/agrees? opts g {'cell cell}))))))))

(deftest a-symmetric-rule-is-proved-for-every-world
  (let [r (spec/check 'writ.spec-demo.cells-spec {:seed 42})
        law (fn [nm] (first (filter #(= nm (:law %)) (:laws r))))]
    (is (:ok r) (:message r))
    (doseq [nm '[neighbours-are-the-eight-cells-around a-cell-lives-by-the-rule
                 the-plane-has-no-favoured-place]]
      (is (= :proved (:status (law nm))) (str nm)))
    (testing "a favoured place is refuted, and never proved"
      (let [r (spec/check 'writ.spec-demo.cells-spec {:seed 42 :target 'writ.spec-demo.cells-origin})]
        (is (not (:ok r)))
        (is (not= :proved (:status (first (filter #(= 'the-plane-has-no-favoured-place (:law %)) (:laws r))))))
        (is (not= :proved (:status (first (filter #(= 'a-cell-lives-by-the-rule (:law %)) (:laws r))))))
        (is (not-any? :prover-bug (:laws r)))))))

(deftest throws-agree
  (let [defs (defs-of 'writ.spec-demo.shapes "writ/spec_demo/shapes.clj")
        opts {:types '{xs (Tuple Int Keyword Int) i Int} :defs defs :tenv tenv}]
    (doseq [i [-1 0 2 3 9]]
      (is (true? (sym/throws-agree? opts [:call 'nth 'xs 'i] {'xs [4 :k -2] 'i i})) (str i)))
    (doseq [n [-3 0 12]]
      (is (true? (sym/throws-agree? {:types '{n Int} :defs defs :tenv tenv}
                                    [:app 'writ.spec-demo.shapes/bucket 'n] {'n n}))))))

(deftest values-of-any-shape-are-taken-apart
  (let [t0 (System/currentTimeMillis)
        r (spec/check 'writ.spec-demo.walk-spec {:seed 3 :cache false})
        status (into {} (map (juxt :law :status)) (:laws r))]
    (testing "seq, empty?, first and rest of a value of unknown shape agree"
      (is (= :proved (get status 'a-pair-binds-its-second)) (:message r))
      (is (= :proved (get status 'the-first-matching-clause-wins)) (:message r)))
    (testing "a recursion into a form of any depth: past the unrolling, the call is
              some Nat, as depth's signature says, which is all the law needs"
      (is (= :proved (get status 'a-depth-is-never-negative)) (:message r))
      (is (< (- (System/currentTimeMillis) t0) 120000)))))

(deftest some-over-a-seq-of-known-length-is-its-first-truthy-value
  (let [opts {:types '{a Int b Int} :defs {} :tenv {}}
        xs [:sq [:econs 'a [:econs 'b [:enil]]]]
        pos [:fn '[x] [:if [:call 'pos? 'x] 'x [:nil]]]]
    (is (sym/prove opts [] [:call '= [:call 'some pos xs] [:if [:call 'pos? 'a] 'a [:if [:call 'pos? 'b] 'b [:nil]]]]))
    (is (sym/prove opts [] [:call 'nil? [:call 'some pos [:sq [:enil]]]]))))

(deftest a-vector-of-unknown-length-is-a-vector
  (let [opts {:types '{as (Vec Int) k Keyword} :defs {} :tenv {}}
        proves? (fn [t] (try (boolean (sym/prove opts [] t)) (catch Throwable _ false)))]
    (is (proves? [:call 'vector? 'as]))
    (is (proves? [:call 'sequential? 'as]))
    (is (proves? [:call 'not [:call 'map? 'as]]))
    (is (proves? [:call 'not [:call 'nil? 'as]]))
    (is (proves? [:call '= [:call 'nth [:sq [:econs 'k [:econs 'as [:enil]]]] [:lit 1]] 'as]))
    (testing "what it holds stays unknown"
      (is (not (proves? [:call 'empty? 'as])))
      (is (not (proves? [:call 'not [:call 'empty? 'as]])))
      (is (not (proves? [:call '= 'as [:sq [:enil]]]))))))

(deftest the-rest-of-a-value-of-unknown-shape-is-never-a-vector
  (let [opts {:types '{x Any} :defs {} :tenv {}}]
    (is (sym/prove opts [] [:call 'not [:call 'vector? [:call 'rest 'x]]]))))

(deftest a-filtered-seq-compares-as-a-seq
  (let [opts {:types '{a Int b Int} :defs {} :tenv {}}
        le5 [:fn '[x] [:call '<= 'x [:lit 5]]]
        one [:sq [:econs 'a [:enil]]]
        none [:sq [:enil]]
        proves? (fn [hyps g] (boolean (try (sym/prove opts hyps g) (catch Throwable _ false))))]
    (is (proves? [] [:call '= [:call 'filter le5 one] [:if [:call '<= 'a [:lit 5]] one none]]))
    (testing "and nothing false about it is proved"
      (is (not (proves? [[:call '<= 'a [:lit 5]]] [:call 'not [:call '= [:call 'filter le5 one] one]])))
      (is (not (proves? [[:call '> 'a [:lit 5]]] [:call 'not [:call '= [:call 'filter le5 one] none]]))))))

(deftest sort-by-is-a-stable-sort-on-integer-keys
  (let [opts {:types '{a Int b Int} :defs {} :tenv {}}
        id [:fn '[x] 'x]
        zero [:fn '[x] [:lit 0]]
        ab [:sq [:econs 'a [:econs 'b [:enil]]]]
        ba [:sq [:econs 'b [:econs 'a [:enil]]]]
        le5 [:fn '[x] [:call '<= 'x [:lit 5]]]]
    (is (sym/prove opts [] [:call '= [:call 'sort-by id ab] [:if [:call '<= 'a 'b] ab ba]]))
    (is (sym/prove opts [] [:call '= [:call 'sort-by zero ab] ab]) "equal keys keep their order")
    (is (sym/prove opts [] [:call '= [:call 'count [:call 'sort-by id [:call 'filter le5 ab]]]
                            [:call 'count [:call 'filter le5 ab]]]))
    (is (not (try (sym/prove opts [] [:call '= [:call 'sort-by id ab] ab]) (catch Throwable _ false))))))

(deftest a-throw-folded-on-literals-is-a-throw-not-a-crash
  (let [r (spec/check 'writ.spec-demo.pick-spec {:seed 42 :adequacy false :cache false})
        l (first (filter #(= 'true-picks-one (:law %)) (:laws r)))]
    (is (not (str/includes? (str (:unproved l)) "the prover failed")) (str (:unproved l)))
    (is (= :proved (:status l)) (str (:unproved l)))))

(deftest a-core-fn-folded-on-literals-sees-the-value-it-is-given
  (let [v12 [:call 'vector [:lit 1] [:lit 2]]
        proves? (fn [t] (try (boolean (sym/prove {} [] t)) (catch Throwable _ false)))]
    (is (not (proves? [:call '= [:call 'str v12] [:lit "(1 2)"]])) "(str [1 2]) is \"[1 2]\"")
    (is (proves? [:call '= [:call 'str v12] [:lit "[1 2]"]]))
    (is (proves? [:call '= [:call 'str [:call 'list [:lit 1] [:lit 2]]] [:lit "(1 2)"]]))))

(deftest a-throw-in-a-folded-call-is-a-throw-of-the-call
  (is (sym/prove {} [] [:call '= [:call 'str [:call 'nth [:call 'vector [:lit 1]] [:lit 5]]] [:lit "x"]])))

(deftest nth-of-nil-is-nil
  (is (sym/prove {} [] [:call 'nil? [:call 'nth [:nil] [:lit 3]]]))
  (is (sym/prove {} [] [:call '= [:lit :d] [:call 'nth [:nil] [:lit 0] [:lit :d]]])))

;; --- maps of any size -----------------------------------------------------------------

(deftest laws-over-maps-of-any-size-are-proved
  (let [r (spec/check 'writ.spec-demo.ledger-spec {:seed 1 :cache false})]
    (is (:ok r) (:message r))
    (doseq [l (:laws r) :when (not (str/includes? (str (:law l)) ":"))]
      (is (= :proved (:status l)) (str (:law l) ": " (:unproved l))))))

(deftest false-laws-over-maps-are-never-proved
  (let [r (spec/check 'writ.spec-demo.ledger-spec {:seed 1 :cache false :target 'writ.spec-demo.ledger-off})
        st (into {} (map (juxt :law :status)) (:laws r))]
    (is (not (:ok r)))
    (is (not-any? :prover-bug (:laws r)))
    (doseq [l '[a-deposit-to-no-account-changes-nothing a-closed-account-is-gone
                a-withdrawal-keeps-every-balance-whole an-overdraft-changes-nothing
                closing-takes-one-account-away]]
      (is (= :failed (get st l)) (str l)))
    (testing "the laws the wrong code still keeps are proved of it"
      (doseq [l '[a-deposit-adds-to-the-balance a-tag-reads-back closing-leaves-the-others]]
        (is (= :proved (get st l)) (str l))))))

(deftest a-counterexample-over-a-map-of-any-size-is-a-map
  (let [defs (defs-of 'writ.spec-demo.ledger-off "writ/spec_demo/ledger_off.clj")
        q (fn [f & args] (into [:app (symbol "writ.spec-demo.ledger-off" f)] args))
        types '{l {:accts (Index :id {:id Nat, :balance Int}), :tags (Map Keyword Nat)}, a Nat, n Int}
        ;; a deposit to no account changes nothing: false of the wrong code
        cex (sym/counterexample {:types types :defs defs :tenv {}}
                                [[:call 'not [:call 'contains? [:call 'get 'l [:lit :accts]] 'a]]]
                                [:call '= 'l (q "deposit" 'l 'a 'n)])]
    (is (map? (get cex 'l)) (pr-str cex))
    (is (map? (:accts (get cex 'l))) (pr-str cex))
    (is (not (contains? (:accts (get cex 'l)) (get cex 'a))) (pr-str cex))
    (is (not= (get cex 'l) (writ.spec-demo.ledger-off/deposit (get cex 'l) (get cex 'a) (get cex 'n))))))

;; --- sets in a counterexample (writ-c7d.108) --------------------------------------------

(deftest a-counterexample-spells-out-a-set-of-finitely-many-literals
  ;; each literal in it or not, a Boolean apiece: the model says which, so the record's
  ;; set is decoded, not left for a random value to fill
  (let [types '{s {:c (Or :w :x), :votes (Set (Or :p1 :p2 :p3)), :messages (Set (Or :p1 :abort))}}
        votes [:call 'get 's [:lit :votes]]
        hyp [:if [:call '= [:call 'get 's [:lit :c]] [:lit :w]]
             [:if [:call '= votes [:call 'hash-set [:lit :p1] [:lit :p2]]]
              [:call 'contains? [:call 'get 's [:lit :messages]] [:lit :p1]]
              [:lit false]]
             [:lit false]]
        cex (sym/counterexample {:types types :defs {} :tenv {}} [] [:call 'not hyp])
        s (get cex 's)]
    (is (= :w (:c s)) (pr-str cex))
    (is (= #{:p1 :p2} (:votes s)) (pr-str cex))
    (is (contains? (:messages s) :p1) (pr-str cex))))

(deftest a-set-the-solver-may-fill-equals-a-set-of-known-elements-in-its-counterexample
  ;; equal at one element the solver picks is not equal: the known elements are in it
  (let [cex (sym/counterexample {:types '{v (Set Keyword)} :defs {} :tenv {}} []
                                [:call 'not [:call '= 'v [:call 'hash-set [:lit :p1] [:lit :p2]]]])]
    (is (= #{:p1 :p2} (get cex 'v)) (pr-str cex))))

(deftest a-hypothesis-witness-fills-the-sets-the-hypothesis-reads
  ;; no trial meets Inv with every vote in; the solver's witness must, sets and all
  (let [r (spec/check 'writ.spec-demo.tpc-all-votes-spec {:seed 1 :cache false :adequacy false})
        l (first (filter #(= 'all-votes-in-lets-the-coordinator-commit (:law %)) (:laws r)))
        w (get (first (:hypothesis-witness l)) 's)]
    (is (= :proved (:status l)) (pr-str (dissoc l :prop)))
    (is (= #{:p1 :p2 :p3} (:votes w)) (pr-str w))
    (is (writ.spec-demo.tpc-all-votes-spec/inv w) (pr-str w))))

;; --- vectors of unknown length ---------------------------------------------------------

(deftest laws-over-vectors-of-unknown-length-are-proved
  (let [r (spec/check 'writ.spec-demo.waitlist-spec {:seed 1 :cache false})]
    (doseq [l (:laws r) :when (not (str/includes? (str (:law l)) ":"))]
      (is (= :proved (:status l)) (str (:law l) ": " (:unproved l))))))

(deftest false-laws-over-vectors-are-never-proved
  (let [r (spec/check 'writ.spec-demo.waitlist-spec {:seed 1 :cache false :target 'writ.spec-demo.waitlist-off})
        st (into {} (map (juxt :law :status)) (:laws r))]
    (is (not (:ok r)))
    (is (not-any? :prover-bug (:laws r)))
    (doseq [l '[joining-again-changes-nothing serving-takes-the-first-off cancelling-keeps-the-others-in-order]]
      (is (= :failed (get st l)) (str l)))
    (doseq [l '[the-first-in-line-is-next]]
      (is (= :proved (get st l)) (str l)))))

(deftest a-call-past-the-unrolling-is-some-value-of-its-type
  (let [defs (defs-of 'writ.spec-demo.walk "writ/spec_demo/walk.clj")
        q 'writ.spec-demo.walk/depth
        opts {:types '{f Any} :defs defs :tenv {} :rets {q 'Nat}}]
    (testing "proved from the signature's type"
      (is (some? (sym/prove opts [] [:call '<= [:lit 0] [:app q 'f]]))))
    (testing "but nothing more: the depth is not known to be small"
      (is (nil? (sym/prove opts [] [:call '<= [:app q 'f] [:lit 3]]))))
    (testing "with no signature, the evaluation gives up"
      (is (nil? (sym/formula (dissoc opts :rets) [] [:call '<= [:lit 0] [:app q 'f]]))))
    (testing "nor where a throw must be ruled out"
      (is (nil? (sym/formula (assoc opts :total true) [] [:call '<= [:lit 0] [:app q 'f]]))))))

(deftest the-rest-of-a-rest-stays-small
  ;; each rest names the length it leaves once, so forty of them make a term
  ;; forty steps long, not one that doubles at each: twice the rests cost about
  ;; twice the work, counted in writ.work's steps rather than timed
  (let [opts {:types '{as (Vec Int)} :defs {} :tenv {}}
        steps (fn [k]
                (let [rests (nth (iterate (fn [t] [:call 'rest t]) 'as) k)
                      l (work/allowance Long/MAX_VALUE)]
                  (binding [work/*left* l]
                    (is (sym/prove opts [] [:call '<= [:call 'count rests] [:call 'count 'as]])))
                  (- Long/MAX_VALUE @l)))
        s20 (steps 20)
        s40 (steps 40)]
    (is (pos? s20))
    (is (< s40 (* 3 s20)) (str "40 rests took " s40 " steps, 20 took " s20))))

(deftest an-evaluation-out-of-steps-gives-up
  ;; evaluation spends the law's allowance as rewriting and the solver do,
  ;; and gives up once it is gone: the same goal, wherever it is run
  (let [opts {:types '{as (Vec Int)} :defs {} :tenv {}}
        g [:call '<= [:call 'count [:call 'rest [:call 'rest 'as]]] [:call 'count 'as]]]
    (is (sym/prove opts [] g))
    (is (nil? (binding [work/*left* (work/allowance 20)] (sym/prove opts [] g))))
    (is (sym/prove opts [] g) "a later evaluation has its own allowance")))


;; --- quantifier profiling ---------------------------------------------------

(defn- profile-fixture []
  (let [reads (map (fn [i] [:call 'pos? [:call 'nth 'as [:lit i]]]) (range 4))
        goal (reduce (fn [a b] [:if a b [:lit false]])
                     [:call 'every? [:fn '[x] [:call 'every? [:fn '[y] [:call 'pos? 'y]] 'as]] 'as]
                     reads)
        opts {:types '{as (Vec Int)} :defs {} :tenv {}}]
    [opts goal]))

(deftest profiling-records-quantified-tests-without-changing-formulas
  (let [[opts goal] (profile-fixture)
        plain (sym/formula opts [] goal)
        profiled (sym/formula (assoc opts :profile true) [] goal)
        p (:profile profiled)]
    (is (= (select-keys plain [:formula :decls])
           (select-keys profiled [:formula :decls])))
    (is (nil? (:profile plain)))
    (is (map? p))
    (is (pos? (:total p)))
    (is (<= 1 (:rounds p)))
    (is (:saturated p))
    (is (seq (:quantifiers p)))
    (doseq [q (:quantifiers p)]
      (is (nat-int? (:count q)))
      (is (<= 0 (count (:examples q)) 3))
      (is (contains? q :view))
      (is (contains? q :fn)))
    (is (some #(= 1 (:generation %)) (:quantifiers p)))
    (is (not-any? :numeric-loop-warning (:quantifiers p)))))

(deftest profiling-saturation-requires-pending-work
  (let [[opts goal] (profile-fixture)
        p (with-redefs [sym/max-instances 2]
            (:profile (sym/formula (assoc opts :profile true) [] goal)))]
    (is (= 2 (:total p)))
    (is (:saturated p))))


(deftest check-exposes-quantifier-profile-only-on-request
  (let [plain (spec/check 'writ.spec-demo.ledger-spec {:seed 1 :cache false})
        profiled (spec/check 'writ.spec-demo.ledger-spec {:seed 1 :cache false :profile true})]
    (is (every? (comp nil? :profile) (:laws plain)))
    (is (some :profile (:laws profiled)))
    (is (not (str/includes? (:message plain) "instantiation profile")))
    (is (str/includes? (:message profiled) "instantiation profile"))
    (is (str/includes? (:message profiled) "instantiations"))))


(defn- instantiation-order-fixture []
  (let [f [:fn '[x]
           [:call 'pos?
            [:call 'nth 'as [:call 'inc 'x]]]]
        g [:fn '[x] [:call 'pos? 'x]]
        goal [:if [:call 'every? f 'as]
              [:if [:call 'every? g 'as]
                  [:call 'pos? [:call 'nth 'as [:lit 0]]]
                  [:lit false]]
              [:lit false]]
        opts {:types '{as (Vec Int)} :defs {} :tenv {}}]
    [opts goal]))

(deftest profiling-preserves-instantiation-order
  (let [[opts goal] (instantiation-order-fixture)
        plain (sym/formula opts [] goal)
        profiled (sym/formula (assoc opts :profile true) [] goal)
        counts (fn [result]
                 (let [st @(:st result)]
                   (mapv (fn [[i _]] (count (get-in st [:instanced i])))
                         (map-indexed vector (:quants st)))))]
    (is (= (select-keys plain [:formula :decls])
           (select-keys profiled [:formula :decls])))
    (is (= 41 (:instances @(:st plain))))
    (is (= [19 22] (counts plain)))
    (is (= 41 (get-in profiled [:profile :total])))
    (is (= [19 22] (counts profiled)))))

(deftest numeric-loop-warning-requires-a-cross-round-chain
  (is (true? (#'sym/successive-integers? [{:round 0 :key 0} {:round 1 :key 1}])))
  (is (false? (#'sym/successive-integers? [{:round 0 :key 0} {:round 0 :key 1}])))
  (is (false? (#'sym/successive-integers? [{:round 0 :key 0} {:round 2 :key 1}]))))

(deftest profiling-exact-instance-cap-is-not-saturated
  (let [opts {:types '{as (Vec Int)} :defs {} :tenv {}}
        goal [:call 'every? [:fn '[x] [:call 'pos? 'x]] 'as]
        profile (with-redefs [sym/max-instances 1]
                  (:profile (sym/formula (assoc opts :profile true) [] goal)))]
    (is (= 1 (:total profile)))
    (is (false? (:saturated profile)))))

(deftest cached-profiles-are-preserved-or-omitted-not-fabricated-empty
  (let [cache-dir ".writ-cache/test-quantifier-profiling"
        _ (when (fs/exists? cache-dir) (fs/delete-tree cache-dir))
        opts {:seed 1 :profile true :cache-dir cache-dir}
        first-report (spec/check 'writ.spec-demo.ledger-spec opts)
        second-report (spec/check 'writ.spec-demo.ledger-spec opts)]
    (is (some :profile (:laws first-report)))
    (doseq [law (:laws second-report)]
      (when (:profile law)
        (is (pos? (get-in law [:profile :total])))))))

(deftest profile-examples-are-bounded-in-text
  (let [large-key (apply str (repeat 10000 "x"))
        text (spec/quantifier-profile-text
               'law
               {:total 1 :rounds 1
                :quantifiers [{:count 1 :generation 0 :view [] :fn 'f :examples [large-key]}]})]
    (is (< (count text) 1000))))

(deftest profile-text-states-the-whole-matching-loop-warning
  (let [text (spec/quantifier-profile-text
               'law
               {:total 2 :rounds 2
                :quantifiers [{:count 2 :generation 0 :view [] :fn 'f :examples [0 1]
                               :numeric-loop-warning true}]})]
    (is (str/includes? text "successive integer keys"))
    (is (str/includes? text "a warning, not a verdict"))))

;; --- a term that shares its parts, and one written out --------------------------------

(defn- read-back
  "Term t as a proof bundle gives it back: equal, its shared parts apart."
  [t]
  (edn/read-string (pr-str t)))

(defn- nested-ands
  "An and of an and of ... n deep, over variable m, each test shared with
  the branch it is the value of, as a reading of the code makes them."
  [n leaf]
  (nth (iterate (fn [t] [:if t [:call 'empty? 'm] t]) leaf) n))

(deftest a-goal-read-back-from-a-bundle-has-the-same-formula
  (let [c (nested-ands 2 [:call 'sequential? 'm])
        goal [:call '= [:if c [:lit 1] [:lit 2]] [:if c [:lit 1] [:lit 2]]]
        opts {:types '{m Any} :defs {} :tenv {}}
        formula #(:formula (#'sym/formula opts [] %))]
    (is (= goal (read-back goal)))
    (is (some? (formula goal)))
    (is (= (formula goal) (formula (read-back goal))))
    (let [[certificate] (sym/prove opts [] goal)]
      (is (some? certificate))
      (is (sym/verify opts [] (read-back goal) certificate)))))

(deftest only-equal-terms-are-the-same-term
  (let [same? sym-state/same-term?
        c (nested-ands 3 [:call 'sequential? 'm])]
    (is (same? 'm 'm))
    (is (same? c (read-back c)))
    (is (same? [:lit ##NaN] (read-back [:lit ##NaN])))
    (testing "one leaf apart, at any depth"
      (is (not (same? 'm 'k)))
      (is (not (same? c (nested-ands 3 [:call 'sequential? 'k]))))
      (is (not (same? c (nested-ands 2 [:call 'sequential? 'm])))))
    (testing "numbers that are = or print alike, but are not one value"
      (is (not (same? [:lit 0.0] [:lit -0.0])))
      (is (not (same? [:lit 1] [:lit 1.0])))
      (is (not (same? [:lit 1] [:lit "1"]))))
    (testing "two large terms made apart, equal or not, are compared in no time"
      (let [leaf [:call 'sequential? 'm]
            t0 (System/currentTimeMillis)]
        (is (same? (nested-ands 200 leaf) (nested-ands 200 leaf)))
        (is (not (same? (nested-ands 200 leaf) (nested-ands 200 [:call 'sequential? 'k]))))
        (is (< (- (System/currentTimeMillis) t0) 5000))))))

(deftest shared-dag-of-ifs-does-not-unroll-exponentially
  (let [leaf [:if [:call '< 'x [:lit 1]] [:lit false] [:lit true]]
        ;; each level references the previous level twice (2^40 unrolled paths)
        dag (nth (iterate (fn [t] [:if t [:if t [:lit true] [:lit false]] [:lit false]]) leaf) 40)
        goal [:if [:call '< 'x [:lit 1]] [:lit true] dag]
        opts {:types '{x Int} :defs {} :tenv {}}
        t0 (System/currentTimeMillis)]
    (is (= #{'x} (term/vars dag)))
    (let [f (#'sym/formula opts [] goal)]
      (is (some? f))
      (is (< (count (:decls f)) 200))
      (let [[cert] (sym/prove opts [] goal)]
        (is (some? cert))
        (is (sym/verify opts [] goal cert))))
    (is (< (- (System/currentTimeMillis) t0) 5000))))

(deftest shared-if-keeps-totality-throws-and-path-fallback
  (testing "a shared if that throws only on an unreachable branch stays total, and a reachable throw is caught"
    (let [v [:sq [:econs [:lit 10] [:econs [:lit 20] [:enil]]] :vector]
          d [:if [:call '= 'x [:lit 0]] [:call 'nth v 'x] [:call 'nth v 'x]]
          in-bounds [:if [:call '<= [:lit 0] 'x] [:call '< 'x [:lit 2]] [:lit false]]
          safe [:if in-bounds [:call '= d d] [:lit true]]
          unsafe [:if [:call '<= [:lit 0] 'x] [:call '= d d] [:lit true]]
          opts {:types '{x Int} :defs {} :tenv {} :total true}
          [cert] (sym/prove opts [] safe)]
      (is (some? cert))
      (is (sym/verify opts [] (read-back safe) cert))
      (is (nil? (sym/prove opts [] unsafe)))))
  (testing "a shared if that gives up off-path falls back to the caller's path and replays identically"
    (let [e [:if [:call '= 'x [:lit 0]] [:call 'quot [:lit 10] 'x] [:lit 1]]
          goal [:if [:call '= 'x [:lit 1]] [:call '= e e] [:lit true]]
          opts {:types '{x Int} :defs {} :tenv {}}
          f (#'sym/formula opts [] goal)]
      (is (some? f))
      (is (seq (:no-off-path @(:st f))))
      (is (= (:formula f) (:formula (#'sym/formula opts [] (read-back goal)))))
      (let [[cert] (sym/prove opts [] goal)]
        (is (some? cert))
        (is (sym/verify opts [] (read-back goal) cert))))))

;; --- into {} over literal sets and finite sequences (#245) ----------------------------

(defn- vec-term [xs]
  [:sq (reduce (fn [e x] [:econs x e]) [:enil] (reverse xs)) :vector])

(deftest into-map-over-literal-set-builds-exact-map
  (testing "ERC20 balance-of pattern: into {} over (for [a addrs] [a (if (= a sender) supply 0)])"
    (let [addrs [:call 'hash-set [:lit "0"] [:lit "alice"] [:lit "bob"] [:lit "eve"]]
          body (vec-term ['a [:if [:call '= 'a 'sender] 'supply [:lit 0]]])
          m [:call 'into [:call 'array-map] [:call 'map [:fn '[a] body] addrs]]
          opts {:types '{sender (Or "alice" "bob" "eve") supply Nat} :defs {} :tenv {}}]
      (is (sym/prove opts [] [:call '= [:lit 0] [:call 'get m [:lit "0"]]]))
      (is (sym/prove opts [] [:call '= 'supply [:call 'get m 'sender]]))
      (is (sym/prove opts [] [:call 'contains? m [:lit "alice"]]))
      (is (sym/prove opts [] [:call 'not [:call 'contains? m [:lit "other"]]]))))
  (testing "nested into {} over literal sets (allowance matrix)"
    (let [addrs [:call 'hash-set [:lit "0"] [:lit "alice"] [:lit "bob"]]
          inner [:call 'into [:call 'array-map]
                 [:call 'map [:fn '[b] (vec-term ['b [:lit 0]])] addrs]]
          outer [:call 'into [:call 'array-map]
                 [:call 'map [:fn '[a] (vec-term ['a inner])] addrs]]
          opts {:types {} :defs {} :tenv {}}]
      (is (sym/prove opts [] [:call '= [:lit 0] [:call 'get-in outer (vec-term [[:lit "alice"] [:lit "bob"]])]]))
      (is (sym/prove opts [] [:call 'contains? [:call 'get outer [:lit "0"]] [:lit "alice"]]))))
  (testing "for with :when guard over literal set"
    (let [ks [:call 'hash-set [:lit :a] [:lit :b] [:lit :c]]
          filtered [:call 'filter [:fn '[a] [:call 'not= 'a 'k]] ks]
          m [:call 'into [:call 'array-map] [:call 'map [:fn '[a] (vec-term ['a [:lit 1]])] filtered]]
          opts {:types '{k Keyword} :defs {} :tenv {}}]
      (is (sym/prove opts [] [:call 'not [:call 'contains? m 'k]]))
      (is (sym/prove opts [[:call 'not= 'k [:lit :a]]] [:call '= [:lit 1] [:call 'get m [:lit :a]]]))
      (is (nil? (sym/prove opts [] [:call '= [:lit 1] [:call 'get m [:lit :a]]])))))
  (testing "non-empty target map, nil source, nil entries, and union of pair/nil"
    (let [base [:call 'array-map [:lit :x] [:lit 1] [:lit :y] [:lit 2]]
          ks [:call 'hash-set [:lit :y] [:lit :z]]
          overwritten [:call 'into base [:call 'map [:fn '[k] (vec-term ['k [:lit 9]])] ks]]
          from-nil [:call 'into base [:nil]]
          with-nil-entry [:call 'into base (vec-term [[:nil] (vec-term [[:lit :z] [:lit 3]])])]
          union-entries [:call 'into [:call 'array-map]
                         [:call 'map [:fn '[a] [:if [:call '= 'a [:lit :a]] (vec-term ['a [:lit 1]]) [:nil]]]
                          [:call 'hash-set [:lit :a] [:lit :b]]]]
          opts {:types {} :defs {} :tenv {}}]
      (is (sym/prove opts [] [:call '= [:lit 1] [:call 'get overwritten [:lit :x]]]))
      (is (sym/prove opts [] [:call '= [:lit 9] [:call 'get overwritten [:lit :y]]]))
      (is (sym/prove opts [] [:call '= [:lit 9] [:call 'get overwritten [:lit :z]]]))
      (is (sym/prove opts [] [:call '= base from-nil]))
      (is (sym/prove opts [] [:call '= [:lit 3] [:call 'get with-nil-entry [:lit :z]]]))
      (is (sym/prove opts [] [:call '= [:lit 1] [:call 'get union-entries [:lit :a]]]))
      (is (sym/prove opts [] [:call 'not [:call 'contains? union-entries [:lit :b]]]))))
  (testing "ordered sequences with duplicate keys take the last matching entry"
    (let [dup-vec [:call 'into [:call 'array-map]
                   (vec-term [(vec-term [[:lit :k] [:lit 1]]) (vec-term [[:lit :k] [:lit 2]])])]
          filt-vec [:call 'into [:call 'array-map]
                    [:call 'filter [:fn '[e] [:call 'pos? [:call 'nth 'e [:lit 1]]]]
                     (vec-term [(vec-term [[:lit :k] 'x]) (vec-term [[:lit :k] 'y])])]]
          opts {:types '{x Int y Int} :defs {} :tenv {}}]
      (is (sym/prove opts [] [:call '= [:lit 2] [:call 'get dup-vec [:lit :k]]]))
      (is (nil? (sym/prove opts [] [:call '= [:lit 1] [:call 'get dup-vec [:lit :k]]])))
      (is (sym/prove opts [[:call 'pos? 'x] [:call 'pos? 'y]] [:call '= 'y [:call 'get filt-vec [:lit :k]]]))
      (is (sym/prove opts [[:call 'pos? 'x] [:call '<= 'y [:lit 0]]] [:call '= 'x [:call 'get filt-vec [:lit :k]]])))))

(deftest into-map-over-unordered-set-refuses-duplicate-and-unknown-keys
  (testing "duplicate literal keys in an unordered set never prove a fixed winner"
    (let [s [:call 'hash-set [:lit 1] [:lit 2]]
          m [:call 'into [:call 'array-map] [:call 'map [:fn '[a] (vec-term [[:lit :k] 'a])] s]]
          opts {:types {} :defs {} :tenv {}}]
      (is (nil? (sym/formula opts [] [:call '= [:lit 1] [:call 'get m [:lit :k]]])))
      (is (nil? (sym/prove opts [] [:call '= [:lit 1] [:call 'get m [:lit :k]]])))
      (is (nil? (sym/prove opts [] [:call '= [:lit 2] [:call 'get m [:lit :k]]])))))
  (testing "equal vector/list keys in an unordered set are refused"
    (let [s [:call 'hash-set [:lit 1] [:lit 2]]
          k [:if [:call '= 'a [:lit 1]] (vec-term [[:lit 1]]) [:call 'list [:lit 1]]]
          m [:call 'into [:call 'array-map] [:call 'map [:fn '[a] (vec-term [k 'a])] s]]
          opts {:types {} :defs {} :tenv {}}]
      (is (nil? (sym/formula opts [] [:call 'contains? m (vec-term [[:lit 1]])])))))
  (testing "symbolic keys in an unordered set require provable distinctness"
    (let [s [:call 'hash-set (vec-term ['x [:lit 1]]) (vec-term ['y [:lit 2]])]
          m [:call 'into [:call 'array-map] s]
          opts {:types '{x Int y Int} :defs {} :tenv {}}]
      (is (nil? (sym/formula opts [] [:call '= [:lit 1] [:call 'get m 'x]])))
      (is (sym/prove opts [[:call 'not= 'x 'y]] [:call '= [:lit 1] [:call 'get m 'x]]))
      (is (sym/prove opts [[:call 'not= 'x 'y]] [:call '= [:lit 2] [:call 'get m 'y]]))))
  (testing "unbounded sets and opaque entries give up cleanly"
    (let [m-set [:call 'into [:call 'array-map] 's]
          m-any [:call 'into [:call 'array-map] (vec-term ['x])]]
      (is (nil? (sym/formula {:types '{s (Set (Tuple Keyword Int))} :defs {} :tenv {}}
                             [] [:call 'map? m-set])))
      (is (nil? (sym/formula {:types '{x Any} :defs {} :tenv {}}
                             [] [:call 'map? m-any]))))))

(deftest into-map-unblocks-quint-erc20-and-gradual-ponzi-init
  (let [erc-defs (defs-of 'writ.spec-demo.quint-erc20 "writ/spec_demo/quint_erc20.clj")
        gp-defs (defs-of 'writ.spec-demo.quint-gradual-ponzi "writ/spec_demo/quint_gradual_ponzi.clj")
        erc-call [:app 'writ.spec-demo.quint-erc20/new-erc20 'sender 'supply]
        gp-call [:app 'writ.spec-demo.quint-gradual-ponzi/start]]
    (testing "ERC20 new-erc20 balances and allowances evaluate symbolically"
      (let [opts {:types '{sender (Or "alice" "bob" "eve") supply Nat} :defs erc-defs :tenv {}}]
        (is (sym/prove opts [] [:call '= [:lit 0] [:call 'get-in erc-call (vec-term [[:lit :balance-of] [:lit "0"]])]]))
        (is (sym/prove opts [] [:call '= 'supply [:call 'get-in erc-call (vec-term [[:lit :balance-of] 'sender])]]))
        (is (sym/prove opts [] [:call '= [:lit 0] [:call 'get-in erc-call (vec-term [[:lit :allowance] [:lit "alice"] [:lit "bob"]])]]))))
    (testing "GradualPonzi start balances evaluate symbolically"
      (let [opts {:types {} :defs gp-defs :tenv {}}]
        (is (sym/prove opts [] [:call '= [:lit 100000000000000000]
                                [:call 'get-in gp-call (vec-term [[:lit :evm] [:lit :balances] [:lit "alice"]])]]))
        (is (sym/prove opts [] [:call '= [:lit 0]
                                [:call 'get-in gp-call (vec-term [[:lit :evm] [:lit :balances] [:lit "contract"]])]]))
        (is (sym/prove opts [] [:call 'every? [:fn '[v] [:call '<= [:lit 0] 'v]]
                                [:call 'vals [:call 'get-in gp-call (vec-term [[:lit :evm] [:lit :balances]])]]]))))))
