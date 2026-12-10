(ns writ.kernel.inductive-test
  "Inductive admission (writ.kernel.inductive): the declarations Lean
  admits, the ones it refuses, and exported recursors that must agree with
  the generated ones."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.env :as env]
            [writ.kernel.export :as export]
            [writ.kernel.expr :as e]
            [writ.kernel.inductive :as ind]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]
            [writ.kernel.reduce :as r]
            [writ.kernel.tc :as tc]))

(defn- nm [s] (n/from-string s))
(defn- c ([s] (e/const (nm s) [])) ([s lvls] (e/const (nm s) lvls)))
(defn- pi [x ty body] (e/pi x ty body :default))
(defn- ipi [x ty body] (e/pi x ty body :implicit))
(defn- lam [x ty body] (e/lam x ty body :default))
(defn- ap [f & xs] (e/mk-apps f xs))
(def ^:private b e/bvar)
(def ^:private u (l/param (nm "u")))
(def ^:private v (l/param (nm "v")))
(def ^:private one (l/succ l/zero))
(def ^:private type0 (e/sort one))
(def ^:private nat (c "Nat"))

(defn- decl
  "A declaration: types are [name type [[ctor-name ctor-type] ...]]."
  [lps np & types]
  {:lparams (mapv nm lps) :nparams np :unsafe? false
   :types (mapv (fn [[t ty ctors]] {:name (nm t) :type ty
                                    :ctors (mapv (fn [[cn ct]] {:name (nm cn) :type ct}) ctors)})
                types)})

(defn- group-of
  "The inductive group an export would give for d, recursors included,
  taken from what the kernel generates for d over env."
  [env d]
  (let [cs (ind/generated-constants (ind/add-declaration env d) d)]
    {:kind :inductive-group
     :types (filterv #(= :induct (:kind %)) cs)
     :ctors (filterv #(= :ctor (:kind %)) cs)
     :recs (filterv #(= :rec (:kind %)) cs)}))

(defn- admit [env d] (ind/add-inductive env (group-of env d)))

(defn- refusal [f]
  (try (f) :accepted (catch clojure.lang.ExceptionInfo ex (or (:kernel/error (ex-data ex)) ex))))

;; --- the declarations --------------------------------------------------------------------

(def ^:private nat-d (decl [] 0 ["Nat" type0 [["Nat.zero" nat] ["Nat.succ" (pi "n" nat nat)]]]))

;; List.{u} (α : Type u) : Type u
(def ^:private list-d
  (let [tu (e/sort (l/succ u)), lst (fn [a] (ap (c "List" [u]) a))]
    (decl ["u"] 1 ["List" (pi "α" tu tu)
                   [["List.nil" (ipi "α" tu (lst (b 0)))]
                    ["List.cons" (ipi "α" tu (pi "head" (b 0) (pi "tail" (lst (b 1)) (lst (b 2)))))]]])))

;; Eq.{u} {α : Sort u} (a : α) : α → Prop, an indexed family in Prop
(def ^:private eq-d
  (decl ["u"] 2 ["Eq" (ipi "α" (e/sort u) (pi "a" (b 0) (pi "b" (b 1) e/prop)))
                 [["Eq.refl" (ipi "α" (e/sort u) (pi "a" (b 0) (ap (c "Eq" [u]) (b 1) (b 0) (b 0))))]]]))

;; mutual Even Odd : Nat → Prop
(def ^:private even-odd-d
  (let [succ (fn [x] (ap (c "Nat.succ") x))]
    (decl [] 0
          ["Even" (pi "n" nat e/prop)
           [["Even.zero" (ap (c "Even") (c "Nat.zero"))]
            ["Even.succ" (pi "n" nat (pi "h" (ap (c "Odd") (b 0)) (ap (c "Even") (succ (b 1)))))]]]
          ["Odd" (pi "n" nat e/prop)
           [["Odd.succ" (pi "n" nat (pi "h" (ap (c "Even") (b 0)) (ap (c "Odd") (succ (b 1)))))]]])))

;; structure Prod.{u, v} (α : Type u) (β : Type v) where (fst : α) (snd : β)
(def ^:private prod-d
  (let [tu (e/sort (l/succ u)), tv (e/sort (l/succ v))]
    (decl ["u" "v"] 2
          ["Prod" (pi "α" tu (pi "β" tv (e/sort (l/max (l/succ u) (l/succ v)))))
           [["Prod.mk" (ipi "α" tu (ipi "β" tv (pi "fst" (b 1) (pi "snd" (b 1) (ap (c "Prod" [u v]) (b 3) (b 2))))))]]])))

;; inductive Tree | node : List Tree → Tree, nested through List
(def ^:private tree-d
  (decl [] 0 ["Tree" type0 [["Tree.node" (pi "children" (ap (c "List" [l/zero]) (c "Tree")) (c "Tree"))]]]))

(def ^:private env0 (-> env/empty-env (admit nat-d) (admit list-d)))

;; --- admitted -------------------------------------------------------------------------------

(deftest admits-nat-and-agrees-with-lean
  (let [rec (env/lookup env0 (nm "Nat.rec"))]
    (is (= :induct (:kind (env/lookup env0 (nm "Nat")))))
    (is (:rec? (env/lookup env0 (nm "Nat"))))
    (is (= [(nm "u")] (:level-params rec)) "Nat eliminates into any Sort")
    (is (= [0 1] (mapv :nfields (:rules rec))))
    (testing "the recursor Lean exports for Nat is the generated one"
      (let [motive-t (pi "t" nat (e/sort u))
            succ-t (pi "n" nat (pi "n_ih" (ap (b 2) (b 0)) (ap (b 3) (ap (c "Nat.succ") (b 1)))))]
        (is (r/expr-eq? (:type rec)
                        (ipi "motive" motive-t
                             (pi "zero" (ap (b 0) (c "Nat.zero"))
                                 (pi "succ" succ-t (pi "t" nat (ap (b 3) (b 0))))))))
        (is (r/expr-eq? (:rhs (second (:rules rec)))
                        (lam "motive" motive-t
                             (lam "zero" (ap (b 0) (c "Nat.zero"))
                                  (lam "succ" succ-t
                                       (lam "n" nat (ap (b 1) (b 0) (ap (c "Nat.rec" [u]) (b 3) (b 2) (b 1) (b 0)))))))))))
    (testing "the recursor computes"
      (let [t (tc/mk-tc env0)
            x (ap (c "Nat.rec" [one]) (lam "_" nat nat) (c "Nat.zero")
                  (lam "k" nat (lam "ih" nat (ap (c "Nat.succ") (b 0))))
                  (ap (c "Nat.succ") (c "Nat.zero")))]
        (is (tc/def-eq? t x (ap (c "Nat.succ") (c "Nat.zero"))))))))

(deftest admits-parameterised-indexed-mutual-and-structures
  (testing "List, parameterised"
    (let [rec (env/lookup env0 (nm "List.rec"))]
      (is (= 1 (:num-params rec)))
      (is (= [(nm "u_1") (nm "u")] (:level-params rec)) "a fresh elimination level next to u")))
  (testing "Eq, an indexed family in Prop: large elimination, K-like"
    (let [env1 (admit env0 eq-d), rec (env/lookup env1 (nm "Eq.rec"))]
      (is (= 1 (:num-indices (env/lookup env1 (nm "Eq")))))
      (is (:k? rec))
      (is (= 2 (count (:level-params rec))))))
  (testing "mutual Even/Odd: predicates that eliminate only into Prop"
    (let [env1 (admit env0 even-odd-d), rec (env/lookup env1 (nm "Even.rec"))]
      (is (= [] (:level-params rec)))
      (is (= 2 (:num-motives rec)))
      (is (= 3 (:num-minors rec)))
      (is (= [(nm "Even") (nm "Odd")] (:all (env/lookup env1 (nm "Odd")))))))
  (testing "Prod, a structure"
    (let [env1 (admit env0 prod-d), t (tc/mk-tc env1)
          p (ap (c "Prod.mk" [l/zero l/zero]) nat nat (c "Nat.zero") (ap (c "Nat.succ") (c "Nat.zero")))]
      (is (not (:rec? (env/lookup env1 (nm "Prod")))))
      (is (= 3 (count (:level-params (env/lookup env1 (nm "Prod.rec"))))))
      (is (= (c "Nat.zero") (tc/whnf t (e/proj (nm "Prod") 0 p))))))
  (testing "a Prop with two constructors eliminates only into Prop"
    (let [env1 (admit env0 (decl [] 0 ["Or'" e/prop [["Or'.a" (c "Or'")] ["Or'.b" (c "Or'")]]]))]
      (is (= [] (:level-params (env/lookup env1 (nm "Or'.rec"))))))))

(deftest admits-a-nested-inductive
  (let [env1 (admit env0 tree-d)
        tree (env/lookup env1 (nm "Tree"))
        rec (env/lookup env1 (nm "Tree.rec"))
        rec1 (env/lookup env1 (nm "Tree.rec_1"))]
    (is (= 1 (:num-nested tree)))
    (is (= [(nm "Tree")] (:all tree)))
    (is (= 2 (:num-motives rec)))
    (is (some? rec1) "the auxiliary recursor, over List Tree")
    (is (= [(nm "List.nil") (nm "List.cons")] (mapv :ctor (:rules rec1))))
    (is (not-any? #(n/anonymous? %) (map :ctor (:rules rec1))))
    (testing "no auxiliary name survives the translation back"
      (is (not (re-find #"_nested" (str (:type rec) (:type rec1) (mapv :rhs (:rules rec1))
                                        (:type (env/lookup env1 (nm "Tree.node")))))))
      (is (nil? (some #(re-find #"_nested" (str %)) (keys (:constants env1))))))
    (testing "the recursor reduces on a node"
      (let [t (tc/mk-tc env1)
            motive (lam "_" (c "Tree") nat)
            motive1 (lam "_" (ap (c "List" [l/zero]) (c "Tree")) nat)
            leaf (ap (c "Tree.node") (ap (c "List.nil" [l/zero]) (c "Tree")))
            ;; count nodes: node cs ih => succ ih ; nil => 0 ; cons h t ih1 ih2 => ih1 + ih2 (here: ih2)
            x (ap (c "Tree.rec" [one]) motive motive1
                  (lam "cs" (ap (c "List" [l/zero]) (c "Tree")) (lam "ih" nat (ap (c "Nat.succ") (b 0))))
                  (c "Nat.zero")
                  (lam "h" (c "Tree") (lam "t" (ap (c "List" [l/zero]) (c "Tree"))
                                           (lam "ih1" nat (lam "ih2" nat (b 0)))))
                  leaf)]
        (is (tc/def-eq? t x (ap (c "Nat.succ") (c "Nat.zero"))))))))

(deftest checks-the-nat-add-succ-export
  (let [ds (export/read-file "test/writ/kernel/fixtures/Nat.add_succ.ndjson")
        env1 (reduce ind/add-item env/empty-env ds)]
    (is (= :thm (:kind (env/lookup env1 (nm "Nat.add_succ")))))
    (is (= 6 (count (filter #(= :inductive-group (:kind %)) ds))))))

;; --- refused --------------------------------------------------------------------------------

(defn- refuses [env d] (refusal #(ind/add-declaration env d)))

(deftest refuses-ill-formed-declarations
  (testing "a non-positive occurrence: (T → Nat) → T"
    (is (= :non-positive (refuses env0 (decl [] 0 ["T" type0 [["T.mk" (pi "f" (pi "x" (c "T") nat) (c "T"))]]])))))
  (testing "a non-positive occurrence through a nested container"
    ;; Pred α := α → Prop, used at T
    (let [env1 (admit env0 (decl [] 1 ["Box" (pi "α" type0 type0)
                                       [["Box.mk" (ipi "α" type0 (pi "f" (pi "x" (b 0) nat) (ap (c "Box") (b 1))))]]]))]
      (is (= :non-positive (refuses env1 (decl [] 0 ["T" type0 [["T.mk" (pi "b" (ap (c "Box") (c "T")) (c "T"))]]]))))))
  (testing "a constructor returning the wrong type"
    (is (= :invalid-ctor-type (refuses env0 (decl [] 0 ["T" type0 [["T.mk" (pi "n" nat nat)]]])))))
  (testing "a constructor returning the type at other parameters"
    (is (= :invalid-occurrence
           (refuses env0 (decl [] 1 ["T" (pi "α" type0 type0) [["T.mk" (ipi "α" type0 (ap (c "T") nat))]]])))))
  (testing "mismatched parameters in a mutual block"
    (is (= :param-mismatch
           (refuses env0 (decl [] 1
                               ["A" (pi "α" type0 type0) [["A.mk" (ipi "α" type0 (ap (c "A") (b 0)))]]]
                               ["B" (pi "β" e/prop type0) [["B.mk" (ipi "β" e/prop (ap (c "B") (b 0)))]]])))))
  (testing "a constructor parameter of another type leaves its return type ill-typed"
    (is (= :app-type-mismatch
           (refuses env0 (decl [] 1 ["T" (pi "α" type0 type0) [["T.mk" (ipi "α" e/prop (ap (c "T") (b 0)))]]])))))
  (testing "a field in a universe too large for the type's sort"
    (is (= :universe-too-big (refuses env0 (decl [] 0 ["T" type0 [["T.mk" (pi "α" type0 (c "T"))]]]))))
    (is (= :accepted (refuses env0 (decl [] 0 ["T" e/prop [["T.mk" (pi "α" type0 (c "T"))]]])))
        "unless the type is a Prop"))
  (testing "a type that is no arity ending in a sort"
    (is (= :not-a-sort (refuses env0 (decl [] 0 ["T" nat []])))))
  (testing "mutual types in different universes"
    (is (= :universe-mismatch (refuses env0 (decl [] 0 ["A" type0 []] ["B" e/prop []])))))
  (testing "a name already declared"
    (is (= :already-declared (refuses env0 nat-d))))
  (testing "the reserved _nested prefix"
    (is (= :reserved-name (refuses env0 (decl [] 0 ["T" type0 [["T.mk" (pi "x" (c "_nested.X") (c "T"))]]]))))))

(deftest refuses-exported-records-that-differ
  (let [eq-group (group-of env0 eq-d)
        tamper (fn [g f] (update g :recs (fn [rs] (update rs 0 f))))
        add #(refusal (fn [] (ind/add-inductive env0 %)))]
    (is (= :accepted (add eq-group)))
    (testing "a rule's right-hand side"
      (is (= :export-mismatch
             (add (tamper eq-group #(assoc-in % [:rules 0 :rhs] (lam "motive" nat (c "Nat.zero"))))))))
    (testing "the recursor's type"
      (is (= :export-mismatch (add (tamper eq-group #(assoc % :type nat))))))
    (testing "K-likeness"
      (is (= :export-mismatch (add (tamper eq-group #(assoc % :k? false))))))
    (testing "the Nat recursor of the Lean export, with its successor rule's rhs swapped for the zero rule's"
      (let [ds (export/read-file "test/writ/kernel/fixtures/Nat.add_succ.ndjson")
            nat-g (first (filter #(= :inductive-group (:kind %)) ds))
            rules (:rules (first (:recs nat-g)))
            bad (assoc-in nat-g [:recs 0 :rules 1 :rhs] (:rhs (first rules)))]
        (is (= :accepted (refusal #(ind/add-inductive env/empty-env nat-g))))
        (is (= :export-mismatch (refusal #(ind/add-inductive env/empty-env bad))))))
    (testing "a missing or extra record"
      (is (= :invalid-inductive-block (add (assoc eq-group :recs []))))
      (is (= :invalid-inductive-block
             (add (update eq-group :recs conj (assoc (first (:recs eq-group)) :name (nm "Eq.rec2")))))))
    (testing "metadata of a type or constructor"
      (is (= :export-mismatch (add (update-in eq-group [:types 0] assoc :rec? true))))
      (is (= :export-mismatch (add (update-in eq-group [:ctors 0] assoc :num-fields 1)))))))
