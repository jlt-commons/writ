(ns writ.check-test
  (:require [clojure.test :refer [deftest is testing]]
            [writ.book :as book]
            [writ.check :as ck]
            [writ.defn :as w]
            [writ.spec.returns :as returns]
            [writ.types]))

(w/defn inc-annotated [x :- Nat] (inc x))

(defn- check-err [form]
  (try (ck/check-defn form) nil
       (catch Exception ex (.getMessage ex))))

(deftest affine-used-once-passes
  (is (ck/check-defn '(defn id [x] x))))

(deftest affine-used-twice-is-rejected
  (testing "a plain parameter is affine and may not be duplicated"
    (let [m (check-err '(defn dup [x] (+ x x)))]
      (is (some? m))
      (is (re-find #"used more than once" m)))))

(deftest reusable-parameter-may-be-copied
  (is (ck/check-defn '(defn dup [^:many ^Nat x] (+ x x)))))

(deftest erased-parameter-must-be-dropped
  (testing "an erased parameter may not be used at runtime"
    (let [m (check-err '(defn f [^:zero x] (inc x)))]
      (is (some? m))
      (is (re-find #"used once but is declared erased" m)))))

(deftest branches-join
  (testing "a use in each arm of an if is one use per path"
    (is (ck/check-defn '(defn pick [c x] (if c x x))))))

(deftest sequential-uses-add
  (testing "using a name on both sides of a let is two uses"
    (let [m (check-err '(defn f [x] (let [y x] (+ x y))))]
      (is (some? m)))))

(deftest descent-accepted-when-structurally-smaller
  (is (ck/check-defn
        '(defn add {:writ/descend true} [^:many ^Nat a b]
           (if (zero? a) b (add (dec a) b))))))

(deftest descent-allows-unchanged-leading-argument
  (testing "a recursive call may pass an earlier argument through unchanged"
    (is (ck/check-defn
          '(defn walk {:writ/descend true} [^:many ^Nat x ^:many ^{:writ/type (List Nat)} xs]
             (if (seq xs) (let [t (rest xs)] (walk x t)) x))))))

(deftest non-descending-recursion-is-rejected
  (testing "a marked def must shrink on every recursive call"
    (let [m (check-err '(defn f {:writ/descend true} [a] (f a)))]
      (is (some? m))
      (is (re-find #"does not descend" m)))))

(deftest w-defn-macro-checks-and-expands
  (testing "the macro runs the checker at compile time and yields a real fn"
    (is (= 2 (inc-annotated 1)))))

(deftest w-defn-quantity-signature
  (testing ":- annotations feed the same checker"
    (is (w/check 'add '[^Nat a :- :omega b :- Nat]
                  '((if (zero? a) b (+ a b))))))
  (testing "a bad :- quantity is rejected"
    (let [m (try (w/check 'bad '[x :- :zero] '(inc x)) nil
                 (catch Exception ex (.getMessage ex)))]
      (is (some? m))
      (is (re-find #"erased" m)))))

(deftest w-defn-expands-to-plain-defn
  (let [form (w/build 'inc2 '[x :- Nat] '((inc x)))]
    (is (= 'clojure.core/defn (first form)))
    (is (= 'inc2 (second form)))))

(defn- check-msg [nm params body]
  (try (w/check nm params body) nil
       (catch Exception ex (.getMessage ex))))

(deftest reusable-binder-needs-data-kind
  (testing "a reusable binder over a ground type is fine"
    (is (w/check 'dup '[^:many x :- Nat] '((+ x x)))))
  (testing "a reusable binder over a function type is rejected"
    (let [m (check-msg 'twice '[^:many g :- (-> Nat Nat)] '((g (g 1))))]
      (is (some? m))
      (is (re-find #"is not Data" m)))))

(w/data NatBox (NatBox Nat))
(w/data FnBox (FnBox (-> Nat Nat)))

(deftest reusable-binder-kind-is-transitive
  (testing "a datatype of data fields may be reused"
    (is (w/check 'unbox '[^:many b :- NatBox] '(b))))
  (testing "a datatype with a function field has kind Type, so may not be reused"
    (let [m (check-msg 'hold '[^:many b :- FnBox] '(b))]
      (is (some? m))
      (is (re-find #"is not Data" m)))))

(deftest builtin-type-constructors
  (testing "List, Tuple and & are well-kinded at the right arity"
    (is (w/check 'f '[x :- (List Nat)] '(x)))
    (is (w/check 'g '[p :- (Tuple Nat Bool)] '(p)))
    (is (w/check 'h2 '[p :- (List (-> Nat Nat))] '(p))))
  (testing "a bare constructor needs its arguments"
    (let [m (check-msg 'f '[x :- List] '(x))]
      (is (some? m))
      (is (re-find #"type constructor" m))))
  (testing "the wrong number of arguments is rejected"
    (let [m (check-msg 'f '[x :- (List Nat Bool)] '(x))]
      (is (some? m))
      (is (re-find #"1 type argument" m)))))

(deftest multi-value-return-is-a-product
  (is (w/check 'split '[x :- Nat] '(:- (& Nat Nat) [x 0])))
  (testing "a reusable binder over a tuple of data is fine"
    (is (w/check 'dup-t '[^:many p :- (Tuple Nat Nat)] '((p p)))))
  (testing "a reusable binder over a tuple containing a function is not"
    (let [m (check-msg 'bad '[^:many p :- (Tuple Nat (-> Nat Nat))] '(p))]
      (is (some? m))
      (is (re-find #"is not Data" m)))))

(w/data FnLeaf (FnLeaf (-> Nat Nat)))
(w/data FnHolder (FnHolder FnLeaf))
(w/data DataLeaf (DataLeaf Nat))
(w/data DataHolder (DataHolder DataLeaf))

(deftest reusable-binder-kind-is-transitive-at-depth
  (testing "a datatype whose field is itself of kind Data stays reusable"
    (is (w/check 'deep-ok '[^:many b :- DataHolder] '(b))))
  (testing "a function field reaches :Type two levels down"
    (let [m (check-msg 'deep-bad '[^:many b :- FnHolder] '(b))]
      (is (some? m))
      (is (re-find #"is not Data" m)))))

(deftest multi-value-return-arity-edges
  (testing "& and Tuple take one or more type arguments"
    (is (w/check 'one '[x :- (& Nat)] '(x)))
    (is (w/check 'two '[p :- (Tuple Nat)] '(p))))
  (testing "a bare & is a type constructor, not a type"
    (let [m (check-msg 'bare '[x :- &] '(x))]
      (is (some? m))
      (is (re-find #"type constructor" m))))
  (testing "List needs exactly one argument"
    (let [m (check-msg 'none '[x :- (List)] '(x))]
      (is (some? m))
      (is (re-find #"takes 1 type argument" m)))))

(deftest empty-list-literal-is-a-value
  ;; `()` evaluates to the empty list; it is not a call with a nil head
  (is (= {:ok true} (ck/check-defn '(defn f [xs] ()))))
  (is (= {:ok true} (ck/check-defn '(defn f [] ()))))
  (is (= {:ok true} (ck/check-defn '(defn f [x] (if x 1 ()))))))

(deftest a-guard-inside-and-or-proves-descent
  (testing "each conjunct of an `and` holds in its then branch"
    (is (ck/check-defn
          '(defn digits {:writ/descend true} [^:many ^Nat fuel ^:many ^Nat n]
             (if (and (pos? fuel) (pos? n)) (digits (dec fuel) (quot n 10)) n)))))
  (testing "each disjunct of an `or` fails in its else branch"
    (is (ck/check-defn
          '(defn digits {:writ/descend true} [^:many ^Nat fuel ^:many ^Nat n]
             (if (or (zero? n) (not (pos? fuel))) n (digits (dec fuel) (quot n 10)))))))
  (testing "an `or` proves nothing in its then branch"
    (is (re-find #"does not descend"
                 (check-err '(defn f {:writ/descend true} [^:many ^Nat a ^:many ^Bool b]
                               (if (or (pos? a) b) (f (dec a) b) b)))))))

(deftest a-counter-climbing-to-a-bound-descends
  (testing "(inc i) under (< i n), n fixed and an integer: n - i shrinks"
    (is (ck/check-defn
          '(defn find-at {:writ/descend true} [^:many ^{:writ/type (Vec Nat)} xs ^:many ^Nat start]
             (let [n (count xs)]
               (loop [^:many i start]
                 (if (< i n)
                   (if (zero? (nth xs i)) i (recur (inc i)))
                   nil))))))
    (is (ck/check-defn
          '(defn up {:writ/descend true} [^:many ^Nat i ^:many ^Nat n]
             (if (>= i n) i (up (inc i) n)))))
    (is (ck/check-defn
          '(defn up-count {:writ/descend true} [^:many ^{:writ/type (Vec Nat)} xs ^:many ^Nat i]
             (if (< i (count xs)) (up-count xs (+ i 1)) i)))))
  (testing "a bound that moves with the counter does not"
    (is (re-find #"does not descend"
                 (check-err '(defn chase {:writ/descend true} [^:many ^Nat i ^:many ^Nat n]
                               (if (< i n) (chase (inc i) (inc n)) i))))))
  (testing "a bound that is not an integer does not: it may be ##Inf"
    (is (re-find #"does not descend"
                 (check-err '(defn to-x {:writ/descend true} [^:many ^Nat i ^:many x]
                               (if (< i x) (to-x (inc i) x) i))))))
  (testing "a counter that is not an integer does not"
    (is (re-find #"does not descend"
                 (check-err '(defn from-x {:writ/descend true} [^:many i ^:many ^Nat n]
                               (if (< i n) (from-x (inc i) n) i)))))))

(deftest a-loop-over-a-literal-collection-descends
  ;; a vector the code writes out is finite, and so is its rest, which a
  ;; destructured loop binding walks
  (binding [ck/*affine* false ck/*descend-all* true]
    (is (ck/check-defn
          '(defn steps [x]
             (loop [[at & later] [:a :b :c] x x]
               (case at
                 :a (recur later (inc x))
                 :b (recur later (* 2 x))
                 :c x)))))))

(deftest a-loop-over-a-sorted-view-of-a-records-map-descends
  ;; (vals (:lots s)) of a typed record is finite, and so is what sort-by
  ;; and filter make of it, bound by a let before the loop rebinds it
  (binding [ck/*affine* false ck/*descend-all* true]
    (is (ck/check-defn
          '(defn plan [^{:writ/type {:lots (Map Nat {:id Nat :qty Nat :expires Nat}) :next-id Nat}} s
                       ^Nat n]
             (let [lots (sort-by :expires (filter #(pos? (:qty %)) (vals (:lots s))))]
               (loop [lots lots need n out []]
                 (cond
                   (zero? need) out
                   (empty? lots) nil
                   :else (let [l (first lots) k (min need (:qty l))]
                           (recur (rest lots) (- need k) (conj out [(:id l) k]))))))))))
  (testing "an untyped one may be a lazy seq that never runs out"
    (binding [ck/*affine* false ck/*descend-all* true]
      (is (re-find #"must be a finite collection"
                   (check-err '(defn walk-on [xs]
                                 (let [ys (filter odd? xs)]
                                   (loop [ys ys] (if (empty? ys) nil (recur (rest ys))))))))))))

(deftest loop-bound-does-not-blow-up-on-growing-closed-forms
  ;; Regression for #206: map destructuring (and any shared local referenced
  ;; multiple times per iteration) multiplied closed forms exponentially across
  ;; unrolled rounds when a step counter prevented state revisits.
  (testing "breadth-first loop with map destructuring and a step counter refuses cleanly"
    (let [forms '[(defn one-step-longer [nexts path]
                    (map #(conj path %) (nexts (peek path))))
                  (defn without-repeats [nexts path]
                    (remove #(some #{(peek %)} path) (one-step-longer nexts path)))
                  (defn all-paths [nexts source target max-depth]
                    (loop [paths [[source]]
                           found (if (= source target) #{[source]} #{})
                           steps 0]
                      (if (or (empty? paths) (= source target) (>= steps max-depth))
                        found
                        (let [longer (mapcat #(without-repeats nexts %) paths)
                              {arrived true going false} (group-by #(= target (peek %)) longer)]
                          (recur going (into found arrived) (inc steps))))))]
          defns (returns/forms-defns 'writ.check-test forms)
          b (returns/loop-bound 'writ.check-test 'all-paths defns)]
      (is (nil? (:bounded b)))
      (is (re-find #"goes round more than 32 times" (str (:why b))) (pr-str b))
      (binding [ck/*affine* false
                ck/*descend-all* true
                ck/*loop-bound* (fn [nm] (returns/loop-bound 'writ.check-test nm defns))]
        (let [err (check-err (nth forms 2))]
          (is (re-find #"does not descend" (str err)) (pr-str err))
          (is (re-find #"goes round more than 32 times" (str err)) (pr-str err))))))
  (testing "a loop with map destructuring and no counter still detects its state revisit"
    (let [forms '[(defn bfs [nexts source target]
                    (loop [paths [[source]]
                           seen #{source}]
                      (if (empty? paths)
                        nil
                        (let [{arrived true going false} (group-by #(= target (peek %)) paths)]
                          (if (seq arrived)
                            (first arrived)
                            (recur going (into seen (map peek going))))))))]
          defns (returns/forms-defns 'writ.check-test forms)
          b (returns/loop-bound 'writ.check-test 'bfs defns)]
      (is (nil? (:bounded b)))
      (is (re-find #"comes back to a state it was in" (str (:why b))) (pr-str b))))
  (testing "a loop whose bindings double each round with a counter stays bounded in work"
    (let [forms '[(defn cross [f g x y n]
                    (loop [a x b y steps 0]
                      (if (>= steps n)
                        [a b]
                        (recur (f a b) (g a b) (inc steps)))))]
          defns (returns/forms-defns 'writ.check-test forms)
          b (returns/loop-bound 'writ.check-test 'cross defns)]
      (is (nil? (:bounded b)))
      (is (re-find #"goes round more than 32 times" (str (:why b))) (pr-str b))))
  (testing "a branching loop that stays below max-unrolled stops at the entry cap"
    (let [forms '[(defn branch-bfs [f g h x]
                    (loop [xs [x] steps 0]
                      (if (>= steps 15)
                        xs
                        (if (f xs)
                          (recur (g xs) (inc steps))
                          (recur (h xs) (inc steps))))))]
          defns (returns/forms-defns 'writ.check-test forms)
          b (returns/loop-bound 'writ.check-test 'branch-bfs defns)]
      (is (nil? (:bounded b)))
      (is (re-find #"iterations across its branches" (str (:why b))) (pr-str b))))
  (testing "an exponential non-loop let chain collapses past max-closed to opaque"
    (let [ps (returns/returns-of
               '(fn [f x]
                  (let [a (f x) b [a a] c [b b] d [c c] e [d d]
                        g [e e] h [g g] i [h h] j [i i] k [j j]]
                    k)))
          ps-deep (returns/returns-of
                    '(fn [f x]
                       (let [a (f x) b [a a] c [b b] d [c c] e [d d]
                             g [e e] h [g g] i [h h] j [i i] k [j j]
                             l [k k] m [l l] n [m m] o [n n] p [o o]
                             q [p p] r [q q] s [r r] t [s s] u [t t]]
                         u)))]
      (is (= 1 (count ps)))
      (is (= returns/opaque (:closed (first ps))))
      (is (= 1 (count ps-deep)))
      (is (some #{returns/opaque} (tree-seq coll? seq (:closed (first ps-deep))))))))

(deftest opaque-step-calls-do-not-narrow-each-other
  (let [forms '[(defn route-if [f x y]
                  (let [a0 (f x) a1 [a0 a0] a2 [a1 a1] a3 [a2 a2] a4 [a3 a3]
                        a5 [a4 a4] a6 [a5 a5] a7 [a6 a6] a8 [a7 a7] a9 [a8 a8]
                        b0 (f y) b1 [b0 b0] b2 [b1 b1] b3 [b2 b2] b4 [b3 b3]
                        b5 [b4 b4] b6 [b5 b5] b7 [b6 b6] b8 [b7 b7] b9 [b8 b8]
                        r1 (step a9)
                        r2 (step b9)]
                    (if (= (first r1) :ok)
                      (if (= (first r2) :err)
                        [:ok-then-err]
                        [:ok-then-ok])
                      [:first-err])))
                (defn route-case [f x y]
                  (let [a0 (f x) a1 [a0 a0] a2 [a1 a1] a3 [a2 a2] a4 [a3 a3]
                        a5 [a4 a4] a6 [a5 a5] a7 [a6 a6] a8 [a7 a7] a9 [a8 a8]
                        b0 (f y) b1 [b0 b0] b2 [b1 b1] b3 [b2 b2] b4 [b3 b3]
                        b5 [b4 b4] b6 [b5 b5] b7 [b6 b6] b8 [b7 b7] b9 [b8 b8]
                        r1 (step a9)
                        r2 (step b9)]
                    (case (first r1)
                      :ok (case (first r2)
                            :err [:ok-then-err]
                            :ok [:ok-then-ok])
                      :err [:first-err])))
                (defn route-pred [f x y]
                  (let [a0 (f x) a1 [a0 a0] a2 [a1 a1] a3 [a2 a2] a4 [a3 a3]
                        a5 [a4 a4] a6 [a5 a5] a7 [a6 a6] a8 [a7 a7] a9 [a8 a8]
                        b0 (f y) b1 [b0 b0] b2 [b1 b1] b3 [b2 b2] b4 [b3 b3]
                        b5 [b4 b4] b6 [b5 b5] b7 [b6 b6] b8 [b7 b7] b9 [b8 b8]
                        r1 (step a9)
                        r2 (step b9)]
                    (if (ok? r1)
                      (if (err? r2)
                        [:ok-then-err]
                        [:ok-then-ok])
                      [:first-err])))
                (defn route-exact [x]
                  (let [r (step x)]
                    (if (= (first r) :ok)
                      (if (= (first r) :err)
                        [:impossible]
                        [:ok])
                      [:err])))]
        defns (returns/forms-defns 'writ.check-test forms)
        opts {:steps '#{step} :outcomes {'step #{:ok :err}}}]
    (testing "if tag tests on independent oversized inputs do not narrow each other"
      (let [ps (returns/step-returns 'writ.check-test 'route-if defns opts)]
        (is (= #{:ok-then-err :ok-then-ok :first-err} (set (map :tag ps))))
        (is (every? #(empty? (:narrow %)) ps))))
    (testing "case tag tests on independent oversized inputs do not narrow each other"
      (let [ps (returns/step-returns 'writ.check-test 'route-case defns opts)]
        (is (= #{:ok-then-err :ok-then-ok :first-err} (set (map :tag ps))))
        (is (every? #(empty? (:narrow %)) ps))))
    (testing "predicate tests on independent oversized inputs do not narrow each other"
      (let [ps (returns/step-returns 'writ.check-test 'route-pred defns
                                     (assoc opts :preds {'step {:ok (fn [c] (list 'ok? c))
                                                                :err (fn [c] (list 'err? c))}}))]
        (is (= #{:ok-then-err :ok-then-ok :first-err} (set (map :tag ps))))
        (is (every? #(empty? (:narrow %)) ps))))
    (testing "exact non-opaque step calls still narrow normally"
      (let [ps (returns/step-returns 'writ.check-test 'route-exact defns opts)]
        (is (= #{:ok :err} (set (map :tag ps))))))))

(defn- book-err [forms]
  (try (book/check-book forms) nil
       (catch Exception ex (.getMessage ex))))

(deftest integers-do-not-widen-to-float-or-double
  (testing "returning Nat or Int where Double/Float/Double!/Float! is declared is rejected statically"
    (doseq [[ret body] [['Double '(1)]
                        ['Float '(1)]
                        ['Double! '(1)]
                        ['Float! '(1)]
                        ['Double '(-1)]
                        ['Float '(-1)]
                        ['Double! '(-1)]
                        ['Float! '(-1)]]]
      (let [m (check-msg 'bad-ret [] (list* ':- ret body))]
        (is (some? m) (str ret " " body))
        (is (re-find #"returns (Double!?|Float!?) but its body has type (Nat|Int)" m) m))))
  (testing "Float and Double still widen to each other and mixed arithmetic returns Double"
    (is (w/check 'ok-double '[x :- Float] '(:- Double x)))
    (is (w/check 'ok-float '[x :- Double] '(:- Float x)))
    (is (w/check 'ok-add '[n :- Int, x :- Double] '(:- Double (+ n x))))))

(deftest mixed-min-max-preserves-numeric-union
  (doseq [[body rejected-rets accepted-rets]
          [['((min 1 2.0)) '[Double Float Double! Bool Nat Int] '[(Or Nat Double) (Or Double Nat) (Or Int Double) (Or Nat Double!)]]
           ['((min 2.0 1)) '[Double Float Double! Bool Nat Int] '[(Or Nat Double) (Or Double Nat) (Or Int Double)]]
           ['((max 1 2.0)) '[Double Float Double! Bool Nat Int] '[(Or Nat Double) (Or Int Double)]]
           ['((max 2.0 1)) '[Double Float Double! Bool Nat Int] '[(Or Nat Double) (Or Int Double)]]
           ['((max -1 2.0)) '[Double Float Double! Bool Nat Int (Or Nat Double)] '[(Or Int Double) (Or Double Int) (Or Int Float) (Or Int Double!)]]
           ['((max 2.0 -1)) '[Double Float Double! Bool Nat Int (Or Nat Double)] '[(Or Int Double) (Or Double Int)]]
           ['((min -1 2.0)) '[Double Float Double! Bool Nat Int (Or Nat Double)] '[(Or Int Double) (Or Double Int)]]
           ['((min 2.0 -1)) '[Double Float Double! Bool Nat Int (Or Nat Double)] '[(Or Int Double) (Or Double Int)]]]]
    (doseq [ret rejected-rets]
      (let [m (check-msg 'bad-minmax [] (list* ':- ret body))]
        (is (some? m) (str ret " " body))
        (is (re-find #"has type \(Or (Nat|Int) Double\)" m) m)))
    (doseq [ret accepted-rets]
      (is (w/check 'ok-minmax [] (list* ':- ret body)) (str ret " " body)))))

(deftest nonfinite-float-widening-is-one-way
  (testing "nonfinite literals and Float!/Double! cannot widen to finite Float/Double"
    (doseq [[params ret body]
            [['[] 'Double '(##Inf)]
             ['[] 'Double '(##-Inf)]
             ['[] 'Double '(##NaN)]
             ['[] 'Float '(##Inf)]
             ['[] 'Float '(##NaN)]
             ['[x :- Double!] 'Double '(x)]
             ['[x :- Float!] 'Double '(x)]
             ['[x :- Double!] 'Float '(x)]
             ['[x :- Float!] 'Float '(x)]
             ['[x :- Double!] 'Double '((+ x 1.0))]
             ['[x :- Double!] 'Double '((min x 1.0))]
             ['[c :- Bool] 'Double '((if c 1.0 ##Inf))]]]
      (let [m (check-msg 'bad-bang params (list* ':- ret body))]
        (is (some? m) (str params " -> " ret " " body))
        (is (re-find #"returns (Double|Float) but its body has type (Double!|Float!)" m) m))))
  (testing "finite Float/Double widen to Float!/Double! and nonfinite literals fit Float!/Double!"
    (doseq [[params ret body]
            [['[] 'Double! '(##Inf)]
             ['[] 'Double! '(##-Inf)]
             ['[] 'Double! '(##NaN)]
             ['[] 'Float! '(##Inf)]
             ['[] 'Float! '(##NaN)]
             ['[x :- Double] 'Double! '(x)]
             ['[x :- Float] 'Double! '(x)]
             ['[x :- Double] 'Float! '(x)]
             ['[x :- Float] 'Float! '(x)]
             ['[x :- Double!] 'Float! '(x)]
             ['[x :- Float!] 'Double! '(x)]
             ['[x :- Double!] 'Double! '((+ x 1.0))]
             ['[c :- Bool] 'Double! '((if c 1.0 ##Inf))]]]
      (is (w/check 'ok-bang params (list* ':- ret body)) (str params " -> " ret " " body)))))

(deftest numeric-unions-with-integer-literals-preserve-unions
  (doseq [[params body expected-re rejected-rets accepted-rets]
          [['[x :- (Or 1 Double!)] '((min x 2.0)) #"has type \(Or Nat Double!\)"
            '[Bool Double Float Double! Nat Int (Or Nat Double)]
            '[(Or Nat Double!) (Or Double! Nat) (Or Int Double!) (Or Nat Float!)]]
           ['[x :- (Or 1 Double!)] '((min 2.0 x)) #"has type \(Or Nat Double!\)"
            '[Bool Double Float Double! Nat Int (Or Nat Double)]
            '[(Or Nat Double!) (Or Double! Nat) (Or Int Double!)]]
           ['[x :- (Or 1 Double!)] '((max x 2.0)) #"has type \(Or Nat Double!\)"
            '[Bool Double Float Double! Nat Int (Or Nat Double)]
            '[(Or Nat Double!) (Or Int Double!)]]
           ['[x :- (Or 1 Double!)] '((max 2.0 x)) #"has type \(Or Nat Double!\)"
            '[Bool Double Float Double! Nat Int (Or Nat Double)]
            '[(Or Nat Double!) (Or Int Double!)]]
           ['[x :- (Or -1 Double)] '((min x 2.0)) #"has type \(Or Int Double\)"
            '[Bool Double Float Double! Nat Int (Or Nat Double)]
            '[(Or Int Double) (Or Double Int) (Or Int Float) (Or Int Double!)]]
           ['[x :- (Or -1 Double)] '((min 2.0 x)) #"has type \(Or Int Double\)"
            '[Bool Double Float Double! Nat Int (Or Nat Double)]
            '[(Or Int Double) (Or Double Int)]]
           ['[x :- (Or -1 Double)] '((max x 2.0)) #"has type \(Or Int Double\)"
            '[Bool Double Float Double! Nat Int (Or Nat Double)]
            '[(Or Int Double) (Or Double Int)]]
           ['[x :- (Or -1 Double)] '((max 2.0 x)) #"has type \(Or Int Double\)"
            '[Bool Double Float Double! Nat Int (Or Nat Double)]
            '[(Or Int Double) (Or Double Int)]]
           ['[c :- Bool, x :- (Or 1 Double!)] '((if c x 2.0)) #"has type \(Or Nat Double!\)"
            '[Bool Double Float Double! Nat Int (Or Nat Double)]
            '[(Or Nat Double!) (Or Int Double!)]]]]
    (doseq [ret rejected-rets]
      (let [m (check-msg 'bad-lit-union params (list* ':- ret body))]
        (is (some? m) (str params " -> " ret " " body))
        (is (re-find expected-re m) m)))
    (doseq [ret accepted-rets]
      (is (w/check 'ok-lit-union params (list* ':- ret body)) (str params " -> " ret " " body)))))

(deftest integer-and-mixed-unions-in-arithmetic
  (doseq [[params body expected-re rejected-rets accepted-rets]
          [['[x :- (Or Nat Int)] '((+ x 1)) #"has type Int"
            '[Nat Double Float Bool] '[Int (Or Int Double)]]
           ['[x :- (Or Nat Int)] '((- x 1)) #"has type Int"
            '[Nat Double Float Bool] '[Int]]
           ['[x :- (Or Nat Int)] '((inc x)) #"has type Int"
            '[Nat Double Float Bool] '[Int]]
           ['[x :- (Or Nat Int)] '((abs x)) #"has type Nat"
            '[Double Float Bool] '[Nat Int]]
           ['[x :- (Or 1 2)] '((+ x 1)) #"has type Nat"
            '[Double Float Bool] '[Nat Int]]
           ['[x :- (Or 1 2)] '((* x 2)) #"has type Nat"
            '[Double Float Bool] '[Nat Int]]
           ['[x :- (Or 1 2)] '((- x 1)) #"has type Int"
            '[Nat Double Float Bool] '[Int]]
           ['[x :- (Or -1 2)] '((+ x 1)) #"has type Int"
            '[Nat Double Float Bool] '[Int]]
           ['[x :- (Or -1 2)] '((abs x)) #"has type Nat"
            '[Double Float Bool] '[Nat Int]]
           ['[x :- (Or 1 Double!)] '((+ x 1)) #"has type \(Or Nat Double!\)"
            '[Bool Double Float Double! Nat Int (Or Nat Double)]
            '[(Or Nat Double!) (Or Int Double!)]]
           ['[x :- (Or 1 Double)] '((+ x 1)) #"has type \(Or Nat Double\)"
            '[Bool Double Float Double! Nat Int]
            '[(Or Nat Double) (Or Int Double)]]]]
    (doseq [ret rejected-rets]
      (let [m (check-msg 'bad-int-union params (list* ':- ret body))]
        (is (some? m) (str params " -> " ret " " body))
        (is (re-find expected-re m) m)))
    (doseq [ret accepted-rets]
      (is (w/check 'ok-int-union params (list* ':- ret body)) (str params " -> " ret " " body)))))

(deftest constant-float-overflow-infers-double-bang
  (let [huge (reduce * 1N (repeat 400 10N))]
    (doseq [body ['((* 1.0e308 1.0e308))
                  '((+ 1.0e308 1.0e308))
                  '((- -1.0e308 1.0e308))
                  '((/ 1.0 0.0))
                  '((/ 0.0 0.0))
                  '((/ 0.0))
                  '((/ 1/2 0.0))
                  (list (list '/ huge 1.0))
                  (list (list '/ huge 1.0 huge))
                  '((+ (* 1.0e308 1.0e308) 1.0))
                  '((* (+ 1.0e308 0.0) 2.0))
                  '((/ 1.0 (- 1.0 1.0)))
                  '((/ 1.0 (- 1 1)))
                  '((* (max 1.0e308 0.0) 2.0))
                  '((* (min -1.0e308 0.0) 2.0))
                  '((* (abs -1.0e308) 2.0))
                  '((/ 1.0 (+ 1.0e308 1.0e308)))
                  '((/ 1 2 (- 1.0 1.0)))]]
      (doseq [ret '[Double Float]]
        (let [m (check-msg 'bad-const-ovf [] (list* ':- ret body))]
          (is (some? m) (str ret " " body))
          (is (re-find #"returns (Double|Float) but its body has type Double!" m) m)))
      (doseq [ret '[Double! Float!]]
        (is (w/check 'ok-const-ovf [] (list* ':- ret body)) (str ret " " body))))
    (testing "variadic exact intermediate division before a float stays finite Double and div-by-zero does not throw"
      (doseq [body [(list (list '/ huge huge 1.0))
                    '((/ 1/2 1/2 1.0))
                    '((/ 1 2 1.0))
                    '((/ 1 0 1.0))
                    '((/ 1 (- 1 1) 1.0))]]
        (doseq [ret '[Double Float Double! Float!]]
          (is (w/check 'ok-exact-div [] (list* ':- ret body)) (str ret " " body)))
        (doseq [ret '[Int Nat Bool]]
          (let [m (check-msg 'bad-exact-div [] (list* ':- ret body))]
            (is (some? m) (str ret " " body))
            (is (re-find #"has type Double" m) m)))))
    (testing "shadowed core ops are not constant-folded as clojure.core"
      (is (w/check 'ok-param-shadow-plus
                   '[+ :- (-> Double Double Double)]
                   '(:- Double (* (+ 1.0e308 0.0) 2.0))))
      (is (w/check 'ok-let-shadow-plus
                   '[]
                   '(:- Double
                        (let [+ (fn [a b] 0.0)]
                          (* (+ 1.0e308 0.0) 2.0)))))
      (is (nil? (book-err '[(writ.defn/defn + [a :- Double, b :- Double] :- Double 0.0)
                            (writ.defn/defn f [] :- Double (* (+ 1.0e308 0.0) 2.0))])))
      (let [m (check-msg 'bad-qualified-core-plus
                         '[+ :- (-> Double Double Double)]
                         '(:- Double (* (clojure.core/+ 1.0e308 0.0) 2.0)))]
        (is (some? m))
        (is (re-find #"returns Double but its body has type Double!" m) m))
      (is (w/check 'ok-qualified-core-plus
                   '[+ :- (-> Double Double Double)]
                   '(:- Double! (* (clojure.core/+ 1.0e308 0.0) 2.0))))
      (testing "const-num-val catches arity errors and exact div-by-zero cleanly"
        (is (nil? (#'writ.types/const-num-val {} {} {:op :invoke :fn {:op :ref :name '-} :args []})))
        (is (nil? (#'writ.types/const-num-val {} {} {:op :invoke :fn {:op :ref :name 'max} :args []})))
        (is (nil? (#'writ.types/const-num-val {} {}
                    {:op :invoke :fn {:op :ref :name '/}
                     :args [{:op :lit :val 1}
                            {:op :invoke :fn {:op :ref :name '-}
                             :args [{:op :lit :val 1} {:op :lit :val 1}]}]})))))))

(deftest division-tracks-float-and-nonfinite-types
  (doseq [[params body expected-re rejected-rets accepted-rets]
          [['[x :- Double] '((/ x 1.0)) #"has type Double"
            '[Int Nat Bool] '[Double Float Double! Float!]]
           ['[x :- Double] '((/ x 2)) #"has type Double"
            '[Int Nat Bool] '[Double Float Double! Float!]]
           ['[x :- Double] '((/ x)) #"has type Double"
            '[Int Nat Bool] '[Double Float Double! Float!]]
           ['[x :- Double!] '((/ x 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float!]]
           ['[x :- Double!] '((/ 1.0 x)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float!]]
           ['[x :- Double!] '((/ x 2)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float!]]
           ['[x :- Double!] '((/ x)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float!]]
           ['[x :- Float!] '((/ x 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float!]]
           ['[x :- Any!] '((/ x 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float!]]
           ['[x :- Any!] '((/ 1.0 x)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float!]]
           ['[x :- Any!] '((+ x 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float!]]
           ['[x :- Any!] '((+ (+ x 1) 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float!]]
           ['[x :- Any] '((+ x 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- Any] '((+ 1.0 x)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- Any] '((/ x 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- Any] '((/ 1.0 x)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- (Or Any Double)] '((+ x 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- (Or Any Double)] '((/ x 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- Any] '((+ (+ x 1) 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- Any] '((+ (/ x 2) 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- Any] '((+ (min x 1) 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[c :- Bool, x :- Any] '((+ (if c x "s") 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- (Opt Any)] '((+ x 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- (Opt Any)] '((/ x 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- (Opt Any)] '((+ (+ x 1) 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[c :- Bool, x :- (Opt Any)] '((+ (if c x "s") 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- (Or Nat (Opt Any))] '((+ x 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- (Or Nat (Opt Any))] '((/ x 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- (Or Nat (Opt Any))] '((+ (+ x 1) 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[c :- Bool, x :- (Or Nat (Opt Any))] '((+ (if c x "s") 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float! Any Any!]]
           ['[x :- (Or Int Double!)] '((/ x 2)) #"has type Any!"
            '[Double Float Double! Int Nat Bool (Or Int Double!)] '[Any! Any]]
           ['[x :- (Or Int Double!)] '((+ (/ x 2) 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float!]]]]
    (doseq [ret rejected-rets]
      (let [m (check-msg 'bad-div params (list* ':- ret body))]
        (is (some? m) (str params " -> " ret " " body))
        (is (re-find expected-re m) m)))
    (doseq [ret accepted-rets]
      (is (w/check 'ok-div params (list* ':- ret body)) (str params " -> " ret " " body))))
  (testing "unannotated operands in float arithmetic/division stay Double"
    (is (w/check 'ok-unann-add '[x] '(:- Double (+ x 1.0))))
    (is (w/check 'ok-unann-div '[x] '(:- Double (/ x 1.0)))))
  (testing "exact integer/ratio division without definite float operands stays data (no false Int/Double/Double! narrowing)"
    (is (= writ.types/data (#'writ.types/div-ret '[(Or Int Double) Nat])))
    (is (= writ.types/data (#'writ.types/div-ret '[Int Int])))
    (is (= 'Any! (#'writ.types/div-ret '[(Or Int Double!) Nat])))
    (is (w/check 'ok-int-div '[a :- Int, b :- Int] '(:- Any (/ a b))))
    (is (w/check 'ok-union-div '[x :- (Or Int Double)] '(:- Any (/ x 2))))))

(deftest nested-branches-preserve-any-bang
  (doseq [[params body expected-re rejected-rets accepted-rets]
          [['[c :- Bool, d :- Bool] '((+ (if c (if d 1 ##Inf) "s") 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float!]]
           ['[c :- Bool, d :- Bool] '((+ (if c (if d 1 ##NaN) "s") 1.0)) #"has type Double!"
            '[Double Float Int Nat Bool] '[Double! Float!]]
           ['[c :- Bool, d :- Bool] '((if c (if d 1 ##Inf) "s")) #"has type Any!"
            '[Double Float Double! Float! Int Nat Bool] '[Any! Any]]
           ['[c :- Bool, x :- Any] '((if c x ##NaN)) #"has type Any!"
            '[Double Float Double! Float! Int Nat Bool] '[Any! Any]]
           ['[c :- Bool, x :- Any] '((if c ##NaN x)) #"has type Any!"
            '[Double Float Double! Float! Int Nat Bool] '[Any! Any]]
           ['[c :- Bool, x :- (Opt Any)] '((if c x ##NaN)) #"has type Any!"
            '[Double Float Double! Float! Int Nat Bool] '[Any! Any]]
           ['[c :- Bool, x :- (Opt Any)] '((if c ##NaN x)) #"has type Any!"
            '[Double Float Double! Float! Int Nat Bool] '[Any! Any]]]]
    (doseq [ret rejected-rets]
      (let [m (check-msg 'bad-nested-nan params (list* ':- ret body))]
        (is (some? m) (str params " -> " ret " " body))
        (is (re-find expected-re m) m)))
    (doseq [ret accepted-rets]
      (is (w/check 'ok-nested-nan params (list* ':- ret body)) (str params " -> " ret " " body)))))

(deftest min-max-with-any-bang-stays-any-bang
  (doseq [body ['((min x 1.0))
                '((min 1.0 x))
                '((max x 1.0))
                '((max 1.0 x))]]
    (doseq [ret '[Double Float Double! Float!]]
      (let [m (check-msg 'bad-minmax-any-bang '[x :- Any!] (list* ':- ret body))]
        (is (some? m) (str ret " " body))
        (is (re-find #"has type Any!" m) m)))
    (doseq [ret '[Any! Any]]
      (is (w/check 'ok-minmax-any-bang '[x :- Any!] (list* ':- ret body)) (str ret " " body))))
  (is (some? (check-msg 'bad-minmax-dbl-bang '[x :- Double!] '(:- Double (min x 1.0)))))
  (is (w/check 'ok-minmax-dbl-bang '[x :- Double!] '(:- Double! (min x 1.0)))))

(deftest generic-instantiation-preserves-any-bang
  (let [id '(writ.defn/defn id {:writ/forall [T]} [x :- T] :- T x)
        pick '(writ.defn/defn pick {:writ/forall [T]} [x :- T, y :- T] :- T x)]
    (testing "[T -> T] applied to Any! binds T to Any! and rejects float return types"
      (doseq [ret '[Double Float Double! Float!]]
        (let [m (book-err [id (list 'writ.defn/defn 'f '[x :- Any!] ':- ret '(id x))])]
          (is (some? m) (str ret))
          (is (re-find #"has type Any!" m) m)))
      (doseq [ret '[Any! Any]]
        (is (nil? (book-err [id (list 'writ.defn/defn 'f '[x :- Any!] ':- ret '(id x))]))
            (str ret))))
    (testing "[T T -> T] unifies (Any!, Double) and (Double, Any!) to Any!"
      (doseq [call ['(pick x y) '(pick y x)]]
        (doseq [ret '[Double Float Double! Float!]]
          (let [m (book-err [pick (list 'writ.defn/defn 'f '[x :- Any!, y :- Double] ':- ret call)])]
            (is (some? m) (str ret " " call))
            (is (re-find #"has type Any!" m) m)))
        (doseq [ret '[Any! Any]]
          (is (nil? (book-err [pick (list 'writ.defn/defn 'f '[x :- Any!, y :- Double] ':- ret call)]))
              (str ret " " call)))))))

(deftest numeric-float-unions-check-both-positions
  (testing "(Or Double Float!) in actual position accepts Double!/Float! and rejects finite Double/Float"
    (doseq [ret '[Double Float Nat Int]]
      (let [m (check-msg 'bad-union-act '[x :- (Or Double Float!)] (list ':- ret 'x))]
        (is (some? m) (str ret))
        (is (re-find #"has type \(Or Double Float!\)" m) m)))
    (doseq [ret '[Double! Float! (Or Double Float!) Any! Any]]
      (is (w/check 'ok-union-act '[x :- (Or Double Float!)] (list ':- ret 'x)) (str ret))))
  (testing "(Or Double Float!) in expected position rejects integers/Any! and accepts finite and nonfinite floats"
    (doseq [[params body]
            [['[] '(1)]
             ['[] '(-1)]
             ['[x :- Nat] '(x)]
             ['[x :- Any!] '(x)]]]
      (let [m (check-msg 'bad-union-exp params (list* ':- '(Or Double Float!) body))]
        (is (some? m) (str params " " body))))
    (doseq [[params body]
            [['[] '(1.0)]
             ['[] '(##Inf)]
             ['[] '(##NaN)]
             ['[x :- Float] '(x)]
             ['[x :- Float!] '(x)]
             ['[x :- Double!] '(x)]]]
      (is (w/check 'ok-union-exp params (list* ':- '(Or Double Float!) body))
          (str params " " body))))
  (testing "calling a fn expecting (Or Double Float!) rejects 1 and accepts 1.0 and ##Inf"
    (let [take-u '(writ.defn/defn take-u [x :- (Or Double Float!)] :- Double! x)]
      (is (some? (book-err [take-u '(writ.defn/defn bad [] :- Double! (take-u 1))])))
      (is (nil? (book-err [take-u '(writ.defn/defn ok-d [] :- Double! (take-u 1.0))])))
      (is (nil? (book-err [take-u '(writ.defn/defn ok-inf [] :- Double! (take-u ##Inf))]))))))

(deftest tagged-constructor-type-var-widening
  (let [pair '(data Pair [a] (MkPair a a))
        tagged-err (fn [forms]
                     (binding [writ.types/*tagged* true]
                       (book-err forms)))]
    (testing "both [:MkPair 1.0 ##Inf] and [:MkPair ##Inf 1.0] pass (Pair Double!) and fail (Pair Double)"
      (doseq [expr ['[:MkPair 1.0 ##Inf] '[:MkPair ##Inf 1.0]]]
        (is (nil? (tagged-err [pair (list 'defn (with-meta 'ok {:tag '(Pair Double!)}) [] expr)]))
            (pr-str expr))
        (let [m (tagged-err [pair (list 'defn (with-meta 'bad {:tag '(Pair Double)}) [] expr)])]
          (is (some? m) (pr-str expr))
          (is (re-find #"has type \(Pair Double!\)" m) m))))
    (testing "widening with Any! and unknown types mirrors instantiate"
      (doseq [expr ['[:MkPair 1.0 x] '[:MkPair x 1.0]]]
        (is (nil? (tagged-err [pair (list 'defn (with-meta 'ok {:tag '(Pair Any!)})
                                          [(with-meta 'x {:writ/type 'Any!})] expr)]))
            (pr-str expr))
        (doseq [ret ['(Pair Double) '(Pair Double!)]]
          (let [m (tagged-err [pair (list 'defn (with-meta 'bad {:tag ret})
                                          [(with-meta 'x {:writ/type 'Any!})] expr)])]
            (is (some? m) (pr-str [ret expr]))
            (is (re-find #"has type \(Pair Any!\)" m) m))))
      (is (nil? (tagged-err [pair '(defn ^{:tag (Pair Double!)} ok [x] [:MkPair x ##Inf])])))
      (let [m (tagged-err [pair '(defn ^{:tag (Pair Double)} bad [x] [:MkPair x ##Inf])])]
        (is (some? m))
        (is (re-find #"has type \(Pair Double!\)" m) m))
      (is (nil? (tagged-err [pair '(defn ^{:tag (Pair Int)} ok [] [:MkPair 1 -1])])))
      (is (some? (tagged-err [pair '(defn ^{:tag (Pair Nat)} bad [] [:MkPair 1 -1])]))))))
