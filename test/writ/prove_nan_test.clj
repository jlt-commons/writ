(ns writ.prove-nan-test
  "writ-c7d.111: = is not reflexive on Jolt.  ##NaN is not = to itself, and a
  collection holding one is = to another only where = meets the same object
  first.  A NaN gets into a law's values under an open record's other keys,
  and as a value of a ! type (Double!, Float!, Any!), alone or as an element.
  Each law here is false on Jolt for the input shown, and the prover must not
  prove it; beside them, laws over values that hold no NaN, or that compare
  one object with itself, which it still proves."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.prove :as prover]
            [writ.prove.rewrite :as rw]
            [writ.prove.rewrite.known :as k]
            [writ.prove.scheme :as sc]
            [writ.prove.symbolic :as sym]
            [writ.spec :as spec]))

(defn- proved? [prop]
  (boolean (:proved (prover/prove-law {:prop prop :defs {} :tenv {} :target 'none :own {}
                                       :allow-vacuous true}))))

(def ^:private N ##NaN)

(defmacro ^:private false-on-jolt
  "The law is false on Jolt at the input (the body, run), and is not proved."
  [law run]
  `(do (is (false? (boolean ~run)) (str "true on Jolt: " '~run))
       (is (not (proved? '~law)) (str "proved: " '~law))))

(deftest an-open-record's-other-keys-may-hold-a-nan
  (let [m {:a 1 :z N}]
    (false-on-jolt (forall [m {:a Int}] (= (dissoc (assoc m :c 1) :c) (dissoc m :c)))
                   (= (dissoc (assoc m :c 1) :c) (dissoc m :c)))
    (false-on-jolt (forall [m {:a Int}] (= (dissoc m :a) (dissoc m :a)))
                   (= (dissoc m :a) (dissoc m :a)))
    (false-on-jolt (forall [m {:a Int}] (= (assoc m :b 1) (assoc m :b 1)))
                   (= (assoc m :b 1) (assoc m :b 1)))
    (false-on-jolt (forall [m {:a Int}] (= (assoc m :a 2) (assoc m :a 2)))
                   (= (assoc m :a 2) (assoc m :a 2)))
    (false-on-jolt (forall [m {:a Int}] (= (merge m {:b 1}) (merge m {:b 1})))
                   (= (merge m {:b 1}) (merge m {:b 1})))
    (false-on-jolt (forall [m {:a Int}] (= (update m :a inc) (update m :a inc)))
                   (= (update m :a inc) (update m :a inc)))
    (false-on-jolt (forall [m {:a Int}] (= (assoc m :a 1) (assoc (assoc m :a 2) :a 1)))
                   (= (assoc m :a 1) (assoc (assoc m :a 2) :a 1)))
    (testing "a record held in a record"
      (let [o {:a m}]
        (false-on-jolt (forall [o {:a {:b Int}}] (= (assoc (:a o) :c 1) (assoc (:a o) :c 1)))
                       (= (assoc (:a o) :c 1) (assoc (:a o) :c 1)))))
    (testing "a record rebuilt, inside a collection"
      (false-on-jolt (forall [m {:a Int}] (= [(assoc m :a 2)] [(assoc m :a 2)]))
                     (= [(assoc m :a 2)] [(assoc m :a 2)]))
      (false-on-jolt (forall [m {:a Int}] (= (list (assoc m :a 2)) (list (assoc m :a 2))))
                     (= (list (assoc m :a 2)) (list (assoc m :a 2))))
      (let [ms [m]]
        (false-on-jolt (forall [ms (Vec {:a Int})] (= (mapv (fn [r] (assoc r :b 1)) ms) (mapv (fn [r] (assoc r :b 1)) ms)))
                       (= (mapv (fn [r] (assoc r :b 1)) ms) (mapv (fn [r] (assoc r :b 1)) ms)))))
    (testing "as a set's member or a map's key"
      (false-on-jolt (forall [m {:a Int}] (contains? #{(assoc m :a 2)} (assoc m :a 2)))
                     (contains? #{(assoc m :a 2)} (assoc m :a 2)))
      (false-on-jolt (forall [m {:a Int}] (= 1 (get {(assoc m :a 2) 1} (assoc m :a 2))))
                     (= 1 (get {(assoc m :a 2) 1} (assoc m :a 2)))))))

(deftest a-value-of-a-bang-type-may-be-a-nan
  (false-on-jolt (forall [x Double!] (= x x)) (= N N))
  (false-on-jolt (forall [x Any!] (= x x)) (= N N))
  (false-on-jolt (forall [x Double!] (= [x] [x])) (= [N] [N]))
  (false-on-jolt (forall [x Any!] (contains? #{x} x)) (contains? #{N} N))
  (false-on-jolt (forall [x Double!] (= 1 (get {x 1} x))) (= 1 (get {N 1} N)))
  (testing "as an element of a collection"
    (false-on-jolt (forall [xs (List Double!)] (= (rest xs) (rest xs)))
                   (let [xs [1.0 N]] (= (rest xs) (rest xs))))
    (false-on-jolt (forall [xs (List Double!)] (= (seq xs) (seq xs)))
                   (let [xs [N]] (= (seq xs) (seq xs))))
    (false-on-jolt (forall [xs (List Any!)] (= (first xs) (first xs)))
                   (let [xs [N]] (= (first xs) (first xs))))
    (false-on-jolt (forall [xs (Vec Double!)] (= (conj xs 1) (conj xs 1)))
                   (let [xs [N]] (= (conj xs 1) (conj xs 1))))
    (false-on-jolt (forall [xs (Vec Double!)] (= (rest xs) (rest xs)))
                   (let [xs [1.0 N]] (= (rest xs) (rest xs))))
    (false-on-jolt (forall [xs (Vec Any!)] (= (first xs) (first xs)))
                   (let [xs [N]] (= (first xs) (first xs)))))
  (testing "as a value or a key of a map"
    (false-on-jolt (forall [m (Map Keyword Double!)] (= (assoc m :a 1) (assoc m :a 1)))
                   (let [m {:b N}] (= (assoc m :a 1) (assoc m :a 1))))
    (false-on-jolt (forall [m (Map Keyword Any!)] (= (dissoc m :a) (dissoc m :a)))
                   (let [m {:a 1 :b N}] (= (dissoc m :a) (dissoc m :a))))
    (false-on-jolt (forall [s (Set Double!)] (= (conj s 1.0) (conj s 1.0)))
                   (let [s #{N}] (= (conj s 1.0) (conj s 1.0))))))

(deftest one-object-is-=-to-itself
  (testing "on Jolt, = meets the same object first, whatever it holds"
    (let [m {:a 1 :z N}]
      (is (= m m))
      (is (= [m] [m]))
      (is (= (dissoc m :c) m))
      (is (= (assoc m :a (:a m)) m))
      (is (= (get {:k m} :k) m))))
  (testing "so the prover still proves it of a law's own values"
    (is (proved? '(forall [m {:a Int}] (= m m))))
    (is (proved? '(forall [m {:a Int}] (= [m] [m]))))
    (is (proved? '(forall [m {:a Int}] (= m (get {:k m} :k)))))
    (is (proved? '(forall [m {:a Int}] (= m (first [m])))))
    (is (proved? '(forall [m {:a Int}] (= m (:k (assoc m :k m))))))
    (is (proved? '(forall [m {:a Int}] (= m (if (= 1 (:a m)) m m)))))
    (is (proved? '(forall [ms (Vec {:a Int})] (= (conj ms {:a 1}) (conj ms {:a 1})))))
    (is (proved? '(forall [ms (List {:a Int})] (= (rest ms) (rest ms)))))
    (is (proved? '(forall [xs (Vec Double!)] (= xs xs))))))

(deftest =-laws-over-values-that-hold-no-nan
  (testing "Int, keyword, string, and records closed over them"
    (is (proved? '(forall [x Int] (= x x))))
    (is (proved? '(forall [x Int] (= [x] [x]))))
    (is (proved? '(forall [k Keyword] (= {k 1} {k 1}))))
    (is (proved? '(forall [s String] (contains? #{s} s))))
    (is (proved? '(forall [xs (Vec Int)] (= (conj xs 1) (conj xs 1)))))
    (is (proved? '(forall [xs (List Int)] (= (rest xs) (rest xs)))))
    (is (proved? '(forall [m (Map Keyword Int)] (= (assoc m :a 1) (assoc m :a 1)))))
    (is (proved? '(forall [m {:a Int}] (=> (writ.spec/closed? m #{:a}) (= (assoc m :a 2) (assoc m :a 2))))))
    (is (proved? '(forall [m {:a Int}] (=> (writ.spec/closed? m #{:a}) (= (dissoc (assoc m :c 1) :c) (dissoc m :c)))))))
  (testing "of Double and Any, whose values writ draws without NaN"
    (is (proved? '(forall [x Double] (= x x))))
    (is (proved? '(forall [xs (List Any)] (= (rest xs) (rest xs)))))))

(deftest same-is-reflexive
  (testing "writ.spec/same takes a NaN to be itself, so these hold on Jolt"
    (let [m {:a 1 :z N}]
      (is (spec/same (dissoc (assoc m :c 1) :c) (dissoc m :c)))
      (is (spec/same (assoc m :a 2) (assoc m :a 2))))
    (is (proved? '(forall [m {:a Int}] (writ.spec/same (dissoc (assoc m :c 1) :c) (dissoc m :c)))))
    (is (proved? '(forall [m {:a Int}] (writ.spec/same (assoc m :a 2) (assoc m :a 2)))))
    (is (proved? '(forall [m {:a Int}] (writ.spec/same (assoc m :b (:a m)) (assoc m :b (:a m)))))
    (testing "a frame, as writ.spec.graph/frame-test makes it"
      (let [m {:points 1 :email "e" :z N}]
        (is (false? (= (dissoc (assoc m :points 3) :points) (dissoc m :points))))
        (is (spec/same (dissoc (assoc m :points 3) :points) (dissoc m :points))))
      (is (not (proved? '(forall [m {:points Int :email String}]
                           (= (dissoc (assoc m :points (+ 2 (:points m))) :points) (dissoc m :points))))))
      (is (proved? '(forall [m {:points Int :email String}]
                      (writ.spec/same (dissoc (assoc m :points (+ 2 (:points m))) :points) (dissoc m :points)))))))))

(deftest same-is-reflexive-under-a-nan-key
  ;; writ-c7d.126: same looked a map's key up with contains?, and sets compared with =, so a
  ;; NaN key or element, which no lookup finds, made a copy of a map unlike itself, and the
  ;; lens laws, proved, false of {:name "a" ##NaN 1}
  (let [mk (fn [] {:name "a" N 1})]
    (is (spec/same (mk) (mk)))
    (is (spec/same (mk) (assoc (mk) :name "a")))
    (is (spec/same {[N] 1} {[N] 1}))
    (is (spec/same #{N} #{N}))
    (is (spec/same #{[N] 2} #{2 [N]}))
    (is (spec/same {:k {N 1}} {:k {N 1}}))
    (is (spec/same {0.0 1} {-0.0 1}) "Jolt's maps take 0.0 and -0.0 for one key"))
  (testing "and still tells apart what differs"
    (is (not (spec/same {N 1} {N 2})))
    (is (not (spec/same {N 1} {1.0 1})))
    (is (not (spec/same #{N} #{1.0})))
    (is (not (spec/same #{1 2} #{1 3})))
    (is (not (spec/same #{1.0} #{1})))
    (is (not (spec/same {:a 1} {:a 1.0})))
    (is (not (spec/same {:a 1} {:a 1 :b 2})))))

(deftest only-one-object-is-taken-to-be-one
  (testing "a law proved of a variable, which is one object, read at a term that is not"
    (let [tys '[(Vec {:a Int}) (Vec Int)]
          recs (sc/recognizers {} tys)
          ;; ?a twice on the left: the law was proved of one object at both places
          rule (fn [ty] {:name 'l :vars '#{?a} :types {'?a ty} :lhs [:app 'f '?a '?a] :rhs [:lit 1]})
          rw* (fn [ty types x] (rw/normalize (rw/context {:types types :lemmas [(rule ty)] :defs (:defs recs)
                                                          :recognizers recs})
                                             [:app 'f x x]))
          rebuilt [:call 'vector [:call 'assoc 'n [:lit :a] [:lit 2]]]]
      (is (= [:lit 1] (rw* '(Vec {:a Int}) '{v (Vec {:a Int})} 'v)))
      (is (= [:lit 1] (rw* '(Vec Int) '{k Int} [:call 'vector [:call '+ 'k [:lit 1]]])) "a value with no NaN")
      (is (not= [:lit 1] (rw* '(Vec {:a Int}) '{n {:a Int}} rebuilt))
          "a record rebuilt is a new object at each place")))
  (testing "a generalised goal's variable stands for a call at each place it is"
    (is (k/self-equal? (rw/context {:types '{m {:a Int}}}) 'm))
    (is (not (k/self-equal? (rw/context {:types '{m {:a Int}} :generalized? true}) 'm)))
    (is (sym/prove {:types '{m {:a Int}}} [] [:call '= 'm 'm]))
    (is (not (sym/prove {:types '{m {:a Int}} :generalized? true} [] [:call '= 'm 'm]))))
  (testing "two calls are two objects, equal in value"
    (is (not (sym/prove {:types '{x Int} :defs {} :trusted-rets {'g '{:a Int}}} [] [:call '= [:app 'g 'x] [:app 'g 'x]])))
    (is (sym/prove {:types '{x Int} :defs {} :trusted-rets {'g 'Int}} [] [:call '= [:app 'g 'x] [:app 'g 'x]]))))

(deftest a-term-that-only-arranges-whole-objects-is-=-to-itself
  ;; writ-c7d.122: = meets the same object first in each part, so two reads of a term that
  ;; only puts whole objects in place, or picks them out, are = whatever the objects hold
  (let [nz (fn [types x] (rw/normalize (rw/context {:types types}) x))
        same-twice (fn [types x] (nz types [:call '= x x]))
        m {:a 1 :z N}
        ms [m {:a 2 :z N}]
        mm {:k m}]
    (testing "on Jolt"
      (is (= (conj ms m) (conj ms m)))
      (is (= (get mm :k) (get mm :k)))
      (is (= (cons m ms) (cons m ms)))
      (is (= (assoc mm :j m) (assoc mm :j m)))
      (is (= (first ms) (first ms))))
    (testing "the rewriter takes them to be"
      (is (= [:lit true] (same-twice '{m {:a Int} ms (Vec {:a Int})} [:call 'conj 'ms 'm])))
      (is (= [:lit true] (same-twice '{mm (Map Keyword {:a Int})} [:call 'get 'mm [:lit :k]])))
      (is (= [:lit true] (same-twice '{m {:a Int} mm (Map Keyword {:a Int})} [:call 'assoc 'mm [:lit :j] 'm])))
      (is (= [:lit true] (same-twice '{o {:a {:b Int}}} [:call 'get 'o [:lit :a]]))))
    (testing "a law proved of one object, read at a part picked from one"
      (let [rule {:name 'l :vars '#{?a} :types {'?a '{:a Int}} :lhs [:app 'f '?a '?a] :rhs [:lit 1]}
            recs (sc/recognizers {} '[{:a Int}])
            rw* (fn [gen? x] (rw/normalize (rw/context {:types '{o {:k {:a Int}} ms (Vec {:a Int})} :lemmas [rule]
                                                         :defs (:defs recs) :recognizers recs :generalized? gen?})
                                            [:app 'f x x]))]
        (is (= [:lit 1] (rw* false [:call 'get 'o [:lit :k]])))
        (is (= [:lit 1] (rw* false [:call 'nth 'ms [:lit 0]])))
        (is (not= [:lit 1] (rw* true [:call 'get 'o [:lit :k]])) "a generalised goal's variable")))
    (testing "but not where a part is a NaN itself, or an object made anew"
      (let [xs [N 1.0] dm {:k N}]
        (false-on-jolt (forall [xs (Vec Double!) m {:a Int}] (= (conj xs m) (conj xs m)))
                       (= (conj xs m) (conj xs m)))
        (false-on-jolt (forall [dm (Map Keyword Double!)] (= (get dm :k) (get dm :k)))
                       (= (get dm :k) (get dm :k)))
        (false-on-jolt (forall [m {:a Int}] (= [(get m :z)] [(get m :z)]))
                       (= [(get m :z)] [(get m :z)]))
        (false-on-jolt (forall [m {:a Int} ms (Vec {:a Int})] (= (conj ms (assoc m :a 2)) (conj ms (assoc m :a 2))))
                       (= (conj ms (assoc m :a 2)) (conj ms (assoc m :a 2))))
        (false-on-jolt (forall [ms (Vec {:a Int})] (= (first (mapv (fn [r] (assoc r :b 1)) ms)) (first (mapv (fn [r] (assoc r :b 1)) ms))))
                       (= (first (mapv (fn [r] (assoc r :b 1)) ms)) (first (mapv (fn [r] (assoc r :b 1)) ms))))
        (false-on-jolt (forall [m {:a Int} o {:b Int}] (= (assoc m :b o) (assoc m :b o)))
                       (= (assoc m :b ms) (assoc m :b ms)))
        (is (not= [:lit true] (same-twice '{xs (Vec Double!) m {:a Int}} [:call 'conj 'xs 'm])))
        (is (not= [:lit true] (same-twice '{dm (Map Keyword Double!)} [:call 'get 'dm [:lit :k]])))
        (is (not= [:lit true] (same-twice '{m {:a Int}} [:call 'assoc 'm [:lit :b] [:lit 1]])))
        (is (not= [:lit true] (nz '{ms (Vec {:a Int})} [:call '= [:call 'conj 'ms 'n] [:call 'conj 'ms 'n]]))
            "a variable of no known type")
        (is (not= [:lit true] (rw/normalize (rw/context {:types '{ms (Vec {:a Int}) n {:a Int}} :generalized? true})
                                            [:call '= [:call 'conj 'ms 'n] [:call 'conj 'ms 'n]]))
            "a generalised goal's variables")))))

(deftest an-assoc-of-the-entry-itself-is-the-map-itself
  ;; writ-c7d.121: Jolt's assoc of the object a map already holds at a key returns the map,
  ;; so the lens law get-put holds with = whatever the record's other keys hold
  (let [p {:name (str "a" "b") :n 12345678901234567890N :z N}
        o {:in p}]
    (testing "on Jolt"
      (is (identical? p (assoc p :name (:name p))))
      (is (identical? p (assoc p :n (get p :n))))
      (is (identical? p (update p :name identity)))
      (is (= (assoc p :name (:name p)) p))
      (is (= (assoc (:in o) :n (:n (:in o))) (:in o))))
    (testing "proved"
      (is (proved? '(forall [p {:name String}] (= (assoc p :name (:name p)) p))))
      (is (proved? '(forall [p {:n Int}] (= p (assoc p :n (get p :n))))))
      (is (proved? '(forall [p {:name String}] (= p (update p :name identity)))))
      (is (proved? '(forall [p {:name String}] (let [n (:name p)] (= (assoc p :name n) p)))))
      (is (proved? '(forall [o {:in {:n Int}}] (= (assoc (:in o) :n (:n (:in o))) (:in o))))))
    (testing "but not of a value equal to the entry, made anew, nor of a key it may not hold"
      (let [q {:name "ab" :n 1}
            r {:z N}]
        (false-on-jolt (forall [p {:name String}] (= (assoc p :name (str "a" (subs (:name p) 1))) p))
                       (= (assoc p :name (str "a" (subs (:name p) 1))) p))
        (false-on-jolt (forall [p {:n Int}] (= (assoc p :n (+ 12345678901234567889N (- (:n p) 12345678901234567889N))) p))
                       (= (assoc p :n (+ 12345678901234567889N (- (:n p) 12345678901234567889N))) p))
        (false-on-jolt (forall [p {:name String} q {:name String}] (= (assoc p :name (:name q)) p))
                       (= (assoc p :name (:name q)) p))
        (false-on-jolt (forall [p {:name String}] (= (assoc (assoc p :name (:name p)) :b 1) (assoc p :b 1)))
                       (= (assoc (assoc p :name (:name p)) :b 1) (assoc p :b 1)))
        (false-on-jolt (forall [r {:name (Opt String)}] (= (assoc r :name (:name r)) r))
                       (= (assoc r :name (:name r)) r))
        (false-on-jolt (forall [r {:name String}] (= (assoc r :zz (:zz r)) r))
                       (= (assoc r :zz (:zz r)) r))
        (false-on-jolt (forall [p {:name String}] (= (dissoc (assoc p :name (:name p)) :name) (dissoc p :name)))
                       (= (dissoc (assoc p :name (:name p)) :name) (dissoc p :name)))
        (is (not (sym/prove {:types '{p {:name String}} :generalized? true} []
                            [:call '= [:call 'assoc 'p [:lit :name] [:call 'get 'p [:lit :name]]] 'p]))
            "a generalised goal's variable")))))

(deftest float-lemmas-do-not-instantiate-at-integer-terms
  (let [float-tys '[Float Double Float! Double!]
        recs (sc/recognizers {} float-tys)]
    (doseq [ty float-tys]
      (testing (str "recognizers and rewriter for " ty)
        (is (nil? (get-in recs [:checks ty])) (str ty " has no broad number? recognizer"))
        (let [rule {:name 'flt-rule :vars '#{?a} :types {'?a ty} :lhs [:app 'ext/f '?a] :rhs [:lit 1]}
              rw* (fn [types u]
                    (rw/normalize (rw/context {:types types :lemmas [rule]
                                               :defs (:defs recs) :recognizers recs})
                                  [:app 'ext/f u]))]
          (is (not= [:lit 1] (rw* {} [:lit 0])))
          (is (not= [:lit 1] (rw* {} [:lit 3])))
          (is (not= [:lit 1] (rw* {} [:lit -1])))
          (is (not= [:lit 1] (rw* '{n Nat} 'n)))
          (is (not= [:lit 1] (rw* '{i Int} 'i)))
          (is (not= [:lit 1] (rw* '{i Int} [:call '+ 'i [:lit 1]])))
          (is (= [:lit 1] (rw* {'x ty} 'x)) "a variable of the declared float type remains eligible")))
      (testing (str "prove-law lemma instantiation for " ty)
        (let [lemma {:name 'flt-lemma :prop (list 'forall ['x ty] '(= (str x) "flt"))}
              prove* (fn [prop]
                       (boolean (:proved (prover/prove-law {:prop prop :defs {} :tenv {} :target 'none :own {}
                                                            :lemmas [lemma] :allow-vacuous true}))))]
          (is (not (prove* '(= (str 1) "flt"))))
          (is (not (prove* '(forall [n Nat] (= (str n) "flt")))))
          (is (not (prove* '(forall [i Int] (= (str i) "flt")))))
          (is (not (prove* '(forall [i Int] (= (str (+ i 1)) "flt")))))
          (is (prove* (list 'forall ['y ty] '(= (str y) "flt")))))))))
