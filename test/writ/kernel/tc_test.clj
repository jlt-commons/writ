(ns writ.kernel.tc-test
  "The ported kernel (writ.kernel.reduce, writ.kernel.tc) on small
  hand-built environments: Nat and its recursor shaped as Lean exports
  them (test-data/Nat.add_succ.ndjson in Ansatz), Eq, a structure, Unit,
  and the quotient package."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.budget :as kb]
            [writ.kernel.env :as env]
            [writ.kernel.export :as export]
            [writ.kernel.expr :as e]
            [writ.kernel.inductive :as ind]
            [writ.kernel.init-env :as init]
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
(def ^:private one (l/succ l/zero))
(def ^:private nat (c "Nat"))
(def ^:private type0 (e/sort one))
(defn- lit [k] (e/nat-lit k))

;; --- Nat, as lean4export gives it -------------------------------------------------

(def ^:private nat-rec-motive-t (pi "t" nat (e/sort u)))
;; (n : Nat) -> motive n -> motive (Nat.succ n), under [motive zero]
(def ^:private nat-rec-succ-t
  (pi "n" nat (pi "n_ih" (ap (b 2) (b 0)) (ap (b 3) (ap (c "Nat.succ") (b 1))))))

(def ^:private nat-decls
  [{:kind :induct :name (nm "Nat") :level-params [] :type type0 :num-params 0 :num-indices 0
    :all [(nm "Nat")] :ctors [(nm "Nat.zero") (nm "Nat.succ")] :num-nested 0 :rec? true
    :reflexive? false :unsafe? false}
   {:kind :ctor :name (nm "Nat.zero") :level-params [] :type nat :induct (nm "Nat") :cidx 0
    :num-params 0 :num-fields 0 :unsafe? false}
   {:kind :ctor :name (nm "Nat.succ") :level-params [] :type (pi "n" nat nat) :induct (nm "Nat") :cidx 1
    :num-params 0 :num-fields 1 :unsafe? false}
   {:kind :rec :name (nm "Nat.rec") :level-params [(nm "u")]
    :type (ipi "motive" nat-rec-motive-t
               (pi "zero" (ap (b 0) (c "Nat.zero"))
                   (pi "succ" nat-rec-succ-t
                       (pi "t" nat (ap (b 3) (b 0))))))
    :all [(nm "Nat")] :num-params 0 :num-indices 0 :num-motives 1 :num-minors 2 :k? false :unsafe? false
    :rules [{:ctor (nm "Nat.zero") :nfields 0
             :rhs (lam "motive" nat-rec-motive-t
                       (lam "zero" (ap (b 0) (c "Nat.zero")) (lam "succ" nat-rec-succ-t (b 1))))}
            {:ctor (nm "Nat.succ") :nfields 1
             :rhs (lam "motive" nat-rec-motive-t
                       (lam "zero" (ap (b 0) (c "Nat.zero"))
                            (lam "succ" nat-rec-succ-t
                                 (lam "n" nat (ap (b 1) (b 0) (ap (c "Nat.rec" [u]) (b 3) (b 2) (b 1) (b 0)))))))}]}])

;; Eq.{u} : {a : Sort u} -> a -> a -> Prop ; Eq.refl.{u} : {a : Sort u} -> (x : a) -> @Eq a x x
(def ^:private eq-decls
  [{:kind :induct :name (nm "Eq") :level-params [(nm "u")]
    :type (ipi "α" (e/sort u) (pi "a" (b 0) (pi "b" (b 1) e/prop)))
    :num-params 2 :num-indices 1 :all [(nm "Eq")] :ctors [(nm "Eq.refl")] :num-nested 0 :rec? false
    :reflexive? false :unsafe? false}
   {:kind :ctor :name (nm "Eq.refl") :level-params [(nm "u")]
    :type (ipi "α" (e/sort u) (pi "a" (b 0) (ap (c "Eq" [u]) (b 1) (b 0) (b 0))))
    :induct (nm "Eq") :cidx 0 :num-params 2 :num-fields 0 :unsafe? false}])

;; structure Pair where (fst snd : Nat), and structure Unit' where mk
(def ^:private struct-decls
  [{:kind :induct :name (nm "Pair") :level-params [] :type type0 :num-params 0 :num-indices 0
    :all [(nm "Pair")] :ctors [(nm "Pair.mk")] :num-nested 0 :rec? false :reflexive? false :unsafe? false}
   {:kind :ctor :name (nm "Pair.mk") :level-params [] :type (pi "fst" nat (pi "snd" nat (c "Pair")))
    :induct (nm "Pair") :cidx 0 :num-params 0 :num-fields 2 :unsafe? false}
   {:kind :induct :name (nm "Unit'") :level-params [] :type type0 :num-params 0 :num-indices 0
    :all [(nm "Unit'")] :ctors [(nm "Unit'.mk")] :num-nested 0 :rec? false :reflexive? false :unsafe? false}
   {:kind :ctor :name (nm "Unit'.mk") :level-params [] :type (c "Unit'")
    :induct (nm "Unit'") :cidx 0 :num-params 0 :num-fields 0 :unsafe? false}])

;; myadd n m := Nat.rec (fun _ => Nat) n (fun _ ih => Nat.succ ih) m, by the recursor
(def ^:private myadd-value
  (lam "n" nat
       (lam "m" nat
            (ap (c "Nat.rec" [one]) (lam "_" nat nat) (b 1)
                (lam "k" nat (lam "ih" nat (ap (c "Nat.succ") (b 0))))
                (b 0)))))

(def ^:private nat->nat->nat (pi "n" nat (pi "m" nat nat)))

(defn- defn* [s type value & {:as more}]
  (merge {:kind :def :name (nm s) :level-params [] :type type :value value :hints 1 :safety :safe
          :all [(nm s)]}
         more))

(defn- add-inductive
  "env with the inductive whose records are decls admitted: through the
  exported-group path (the recursors compared with the generated ones)
  when decls hold them, else by generating them from the declaration."
  [env decls]
  (let [group {:kind :inductive-group
               :types (filterv #(= :induct (:kind %)) decls)
               :ctors (filterv #(= :ctor (:kind %)) decls)
               :recs (filterv #(= :rec (:kind %)) decls)}]
    (if (seq (:recs group))
      (ind/add-inductive env group)
      (ind/add-declaration env (ind/declaration-of group)))))

(defn- base-env []
  (-> env/empty-env
      (add-inductive nat-decls)
      (add-inductive eq-decls)
      (add-inductive (subvec struct-decls 0 2))
      (add-inductive (subvec struct-decls 2 4))
      (tc/add-decl (defn* "Nat.add" nat->nat->nat myadd-value))
      (tc/add-decl (defn* "myadd" nat->nat->nat myadd-value))
      (tc/add-decl {:kind :axiom :name (nm "P") :level-params [] :type e/prop})
      (tc/add-decl {:kind :axiom :name (nm "p1") :level-params [] :type (c "P")})
      (tc/add-decl {:kind :axiom :name (nm "p2") :level-params [] :type (c "P")})))

(def ^:private env0 (base-env))

(defn- rejects [env decl]
  (try (tc/add-decl env decl) :accepted
       (catch clojure.lang.ExceptionInfo ex (:kernel/error (ex-data ex)))))

;; --- inference ------------------------------------------------------------------------

(deftest infers-types
  (let [t (tc/mk-tc env0)]
    (is (= type0 (tc/infer-type t nat)))
    (is (= (e/sort (l/succ u)) (tc/check t (e/sort u))))
    (is (= nat (tc/check t (lit 7))))
    (is (= nat (tc/check t (ap (c "Nat.succ") (lit 1)))))
    (is (r/expr-eq? (pi "x" nat nat) (tc/check t (lam "x" nat (b 0)))))
    (is (= type0 (tc/check t (pi "x" nat nat))) "imax 1 1 = 1")
    (is (= e/prop (tc/check t (pi "x" nat (c "P")))) "a Pi into Prop is a Prop")
    (is (= nat (tc/check t (e/let-expr "x" nat (lit 2) (ap (c "Nat.succ") (b 0))))))
    (is (= (c "P") (tc/check t (c "p1"))))
    (testing "a projection's type"
      (let [id (tc/fresh-fvar-id! t), p (tc/add-local! t id "p" (c "Pair"))]
        (is (= nat (tc/check t (e/proj (nm "Pair") 1 p))))))))

(deftest inference-rejects
  (let [t (tc/mk-tc env0)
        err (fn [x] (try (tc/check t x) :ok (catch clojure.lang.ExceptionInfo ex (:kernel/error (ex-data ex)))))]
    (is (= :app-type-mismatch (err (ap (c "Nat.succ") e/prop))))
    (is (= :not-a-function (err (ap (lit 1) (lit 2)))))
    (is (= :unknown-constant (err (c "Foo"))))
    (is (= :universe-arity (err (c "Nat" [l/zero]))))
    (is (= :loose-bvar (err (b 0))))
    (is (= :unknown-fvar (err (e/fvar 3))))))

;; --- whnf -------------------------------------------------------------------------------

(deftest reduces-to-whnf
  (let [t (tc/mk-tc env0)]
    (testing "beta and zeta"
      (is (= (c "Nat.zero") (tc/whnf t (ap (lam "x" nat (b 0)) (c "Nat.zero")))))
      (is (= (lit 2) (tc/whnf t (e/let-expr "x" nat (lit 2) (b 0))))))
    (testing "Nat literal extension"
      (is (= (lit 5) (tc/whnf t (ap (c "Nat.add") (lit 2) (lit 3)))))
      (is (= (lit 5) (tc/whnf t (ap (c "Nat.succ") (lit 4)))))
      (is (= (lit 0) (tc/whnf t (ap (c "Nat.sub") (lit 2) (lit 3)))))
      (is (= (lit 1267650600228229401496703205376N) (tc/whnf t (ap (c "Nat.pow") (lit 2) (lit 100)))))
      (is (= (lit 3) (tc/whnf t (ap (c "Nat.gcd") (lit 12) (lit 9)))))
      (is (= (lit 0) (tc/whnf t (ap (c "Nat.div") (lit 7) (lit 0)))))
      (is (= (lit 7) (tc/whnf t (ap (c "Nat.mod") (lit 7) (lit 0)))))
      (is (= (lit (+' 1267650600228229401496703205376N 5))
             (tc/whnf t (ap (c "Nat.lor") (lit 1267650600228229401496703205376N) (lit 5)))))
      (is (= (lit 4) (tc/whnf t (ap (c "Nat.land") (lit (+' 1267650600228229401496703205376N 6)) (lit 12)))))
      (is (= (lit 1267650600228229401496703205376N) (tc/whnf t (ap (c "Nat.shiftLeft") (lit 1) (lit 100)))))
      (is (= (lit 4) (tc/whnf t (ap (c "Nat.shiftRight") (lit 1267650600228229401496703205376N) (lit 98)))))
      (is (= (c "Bool.true") (tc/whnf t (ap (c "Nat.beq") (lit 2) (lit 2)))))
      (is (= (c "Bool.false") (tc/whnf t (ap (c "Nat.ble") (lit 3) (lit 2))))))
    (testing "delta and iota"
      (is (= (c "Nat.zero") (tc/whnf t (ap (c "myadd") (c "Nat.zero") (c "Nat.zero")))))
      (is (= (lit 3) (tc/whnf t (ap (c "myadd") (lit 2) (lit 1))))
          "iota on a literal major turned into a constructor, then Nat.succ on a literal")
      (let [x (tc/add-local! t (tc/fresh-fvar-id! t) "x" nat)
            w (tc/whnf t (ap (c "myadd") x (lit 1)))]
        (is (e/const-app? w (nm "Nat.succ")))
        (is (= x (tc/whnf t (e/app-arg w))))))
    (testing "projections"
      (is (= (lit 2) (tc/whnf t (e/proj (nm "Pair") 1 (ap (c "Pair.mk") (lit 1) (lit 2)))))))
    (testing "a let-bound free variable unfolds"
      (let [t (tc/mk-tc env0)
            id (#'tc/push-let! t "x" nat (lit 3))]
        (is (= (lit 4) (tc/whnf t (ap (c "Nat.succ") (e/fvar id)))))))
    (testing "string literals expand to String.ofList"
      (let [x (r/string-lit->constructor (e/str-lit "hé"))]
        (is (e/const-app? x (nm "String.ofList")))
        (is (= 2 (count (filter #(and (e/nat-lit? %)) (tree-seq e/app? (fn [y] [(e/app-fn y) (e/app-arg y)]) x)))))))))

(deftest fuel-runs-out
  (let [t (tc/mk-tc env0 {:fuel 3})]
    (is (= :out-of-fuel
           (try (tc/whnf t (ap (c "myadd") (lit 50) (lit 50))) :done
                (catch clojure.lang.ExceptionInfo ex (:kernel/error (ex-data ex))))))))

;; --- definitional equality --------------------------------------------------------------

(deftest definitional-equality
  (let [t (tc/mk-tc env0)]
    (is (tc/def-eq? t (ap (c "Nat.add") (lit 2) (lit 3)) (lit 5)))
    (is (tc/def-eq? t (ap (c "myadd") (lit 2) (lit 3)) (lit 5)) "by delta, iota and the offset rule")
    (is (not (tc/def-eq? t (ap (c "myadd") (lit 2) (lit 3)) (lit 6))))
    (is (tc/def-eq? t (lit 3) (ap (c "Nat.succ") (ap (c "Nat.succ") (ap (c "Nat.succ") (c "Nat.zero"))))))
    (is (not (tc/def-eq? t (c "Nat.zero") (ap (c "Nat.succ") (c "Nat.zero")))))
    (testing "eta"
      (is (tc/def-eq? t (lam "x" nat (ap (c "Nat.succ") (b 0))) (c "Nat.succ")))
      (is (tc/def-eq? t (c "Nat.succ") (lam "y" nat (ap (c "Nat.succ") (b 0))))))
    (testing "proof irrelevance"
      (is (tc/def-eq? t (c "p1") (c "p2"))))
    (testing "binders modulo names, with open bodies"
      (is (tc/def-eq? t (lam "a" nat (ap (c "myadd") (b 0) (lit 0))) (lam "b" nat (b 0)))))
    (testing "structure eta and unit-like types"
      (let [p (tc/add-local! t (tc/fresh-fvar-id! t) "p" (c "Pair"))
            u1 (tc/add-local! t (tc/fresh-fvar-id! t) "u1" (c "Unit'"))
            u2 (tc/add-local! t (tc/fresh-fvar-id! t) "u2" (c "Unit'"))]
        (is (tc/def-eq? t p (ap (c "Pair.mk") (e/proj (nm "Pair") 0 p) (e/proj (nm "Pair") 1 p))))
        (is (not (tc/def-eq? t p (ap (c "Pair.mk") (e/proj (nm "Pair") 1 p) (e/proj (nm "Pair") 0 p)))))
        (is (tc/def-eq? t u1 u2))))
    (testing "sorts up to level equivalence"
      (let [v (l/param (nm "v"))]
        (is (tc/def-eq? t (e/sort (l/max-raw u v)) (e/sort (l/max-raw v u))))
        (is (not (tc/def-eq? t (e/sort u) (e/sort v))))))))

;; --- declarations -----------------------------------------------------------------------

(defn- eq-nat [a b'] (ap (c "Eq" [one]) nat a b'))

(deftest accepts-correct-declarations
  (let [env1 (tc/add-decl env0 {:kind :thm :name (nm "two_add_three") :level-params []
                                :type (eq-nat (ap (c "Nat.add") (lit 2) (lit 3)) (lit 5))
                                :value (ap (c "Eq.refl" [one]) nat (lit 5)) :all [(nm "two_add_three")]})]
    (is (some? (env/lookup env1 (nm "two_add_three")))))
  (is (map? (tc/add-decl env0 {:kind :thm :name (nm "myadd_zero") :level-params []
                               :type (pi "n" nat (eq-nat (ap (c "myadd") (b 0) (lit 0)) (b 0)))
                               :value (lam "n" nat (ap (c "Eq.refl" [one]) nat (b 0)))
                               :all [(nm "myadd_zero")]})))
  (is (map? (tc/add-decl env0 {:kind :thm :name (nm "myadd_two_three") :level-params []
                               :type (eq-nat (ap (c "myadd") (lit 2) (lit 3)) (lit 5))
                               :value (ap (c "Eq.refl" [one]) nat (lit 5)) :all [(nm "myadd_two_three")]})))
  (is (map? (tc/add-decl env0 (defn* "id" (ipi "α" (e/sort u) (pi "x" (b 0) (b 1)))
                                     (lam "α" (e/sort u) (lam "x" (b 0) (b 0)))
                                     :level-params [(nm "u")]))))
  (is (map? (tc/add-decl env0 {:kind :opaque :name (nm "seven") :level-params [] :type nat :value (lit 7)
                               :all [(nm "seven")]}))))

(deftest rejects-bad-declarations
  (is (= :value-type-mismatch (rejects env0 (defn* "bad" (pi "x" nat nat) (c "Nat.zero")))))
  (is (= :value-type-mismatch
         (rejects env0 {:kind :thm :name (nm "bad_thm") :level-params []
                        :type (eq-nat (ap (c "myadd") (lit 2) (lit 3)) (lit 6))
                        :value (ap (c "Eq.refl" [one]) nat (lit 5)) :all []})))
  (is (= :app-type-mismatch (rejects env0 (defn* "bad" nat (ap (c "Nat.succ") e/prop)))))
  (is (= :already-declared (rejects env0 (defn* "myadd" nat->nat->nat myadd-value))))
  (is (= :unknown-constant (rejects env0 (defn* "bad" nat (c "Foo")))))
  (is (= :universe-arity (rejects env0 (defn* "bad" nat (ap (c "Nat.rec") (lam "_" nat nat) (lit 0)
                                                           (lam "k" nat (lam "ih" nat (b 0))) (lit 1))))))
  (is (= :universe-arity (rejects env0 (defn* "bad" (c "Nat" [one]) (lit 0)))))
  (is (= :theorem-not-prop (rejects env0 {:kind :thm :name (nm "bad") :level-params [] :type nat :value (lit 0)})))
  (is (= :duplicate-level-param (rejects env0 {:kind :axiom :name (nm "bad") :level-params [(nm "u") (nm "u")]
                                               :type (e/sort u)})))
  (is (= :undefined-level-param (rejects env0 {:kind :axiom :name (nm "bad") :level-params [] :type (e/sort u)})))
  (is (= :has-fvar (rejects env0 {:kind :axiom :name (nm "bad") :level-params [] :type (e/fvar 1)})))
  (is (= :not-a-sort (rejects env0 {:kind :axiom :name (nm "bad") :level-params [] :type (lit 1)})))
  (is (= :no-value (rejects env0 {:kind :def :name (nm "bad") :level-params [] :type nat :hints 1})))
  (is (= :not-supported (rejects env0 (first nat-decls))))
  (testing "unsafe constants only in unsafe declarations"
    (let [env1 (tc/add-decl env0 {:kind :axiom :name (nm "uax") :level-params [] :type nat :unsafe? true})]
      (is (= :unsafe-reference (rejects env1 (defn* "bad" nat (c "uax")))))
      (is (= :accepted (rejects env1 (defn* "ok" nat (c "uax") :safety :unsafe)))))))

;; --- quotients ----------------------------------------------------------------------------

(def ^:private expected-quot-type #'tc/expected-quot-type)

(defn- quot-decl [s kind lps]
  {:kind :quot :name (nm s) :level-params (mapv nm lps) :quot-kind kind
   :type (expected-quot-type (nm s) (mapv nm lps))})

(deftest quotient-package
  (let [qenv (reduce tc/add-decl env0 [(quot-decl "Quot" :type ["u"])
                                       (quot-decl "Quot.mk" :ctor ["u"])
                                       (quot-decl "Quot.lift" :lift ["u" "v"])
                                       (quot-decl "Quot.ind" :ind ["u"])])]
    (is (env/quot-enabled? qenv))
    (is (not (env/quot-enabled? (tc/add-decl env0 (quot-decl "Quot" :type ["u"])))))
    (testing "Quot.lift f h (Quot.mk r a) reduces to f a"
      (let [t (tc/mk-tc qenv)
            mk (ap (c "Quot.mk" [one]) nat (c "r") (lit 4))]
        (is (= (lit 5) (tc/whnf t (ap (c "Quot.lift" [one one]) nat (c "r") nat (c "Nat.succ") (c "h") mk))))
        (is (= (ap (c "f") (lit 4)) (tc/whnf t (ap (c "Quot.ind" [one]) nat (c "r") (c "β") (c "f") mk))))))
    (testing "no quotient reduction before the package is complete"
      (let [t (tc/mk-tc env0)
            x (ap (c "Quot.lift" [one one]) nat (c "r") nat (c "Nat.succ") (c "h")
                  (ap (c "Quot.mk" [one]) nat (c "r") (lit 4)))]
        (is (= x (tc/whnf t x)))))
    (testing "a quotient primitive of the wrong type is refused"
      (is (= :invalid-quot (rejects env0 (assoc (quot-decl "Quot" :type ["u"]) :type (e/sort u)))))
      (is (= :invalid-quot (rejects env0 (assoc (quot-decl "Quot.mk" :ctor ["u"]) :quot-kind :type)))))
    (testing "quot needs Eq"
      (is (= :invalid-quot (rejects (add-inductive env/empty-env nat-decls)
                                    (quot-decl "Quot" :type ["u"])))))))

;; --- a real Lean export ---------------------------------------------------------------------

(defn- admit [env d] (ind/add-item env d))

(deftest checks-nat-add-succ-from-a-lean-export
  (let [ds (export/read-file "test/writ/kernel/fixtures/Nat.add_succ.ndjson")
        by-name (into {} (map (juxt #(str (:name %)) identity)) ds)
        env (reduce admit env/empty-env ds)]
    (is (= :thm (:kind (env/lookup env (nm "Nat.add_succ")))))
    (testing "the theorem with a value of the wrong type is refused"
      (let [thm (by-name "Nat.add_succ")
            before (reduce admit env/empty-env (remove #(= thm %) ds))]
        (is (= :value-type-mismatch (rejects before (assoc thm :value (:value (by-name "Nat.add"))))))))))

;; --- arguments of the same definition (writ-c7d.160) ------------------------------------

(defn- bind-chains
  "Over Init with locals g : Nat -> Option Nat and n : Nat, [chain k x] where chain 0 x is
  `some x` and chain k x is `Option.bind (g x) (fun y => chain (k-1) y)`."
  [t]
  (let [o (fn [s] (e/const (nm s) [l/zero]))
        o2 (e/const (nm "Option.bind") [l/zero l/zero])
        onat (ap (o "Option") nat)
        g (tc/add-local! t (tc/fresh-fvar-id! t) "g" (pi "x" nat onat))
        n (tc/add-local! t (tc/fresh-fvar-id! t) "n" nat)
        chain (fn chain [k x] (if (zero? k)
                                (ap (o "Option.some") nat x)
                                (ap o2 nat nat (ap g x) (lam "y" nat (chain (dec k) (b 0))))))]
    {:chain chain :n n :bind-some (fn [x k] (ap o2 nat nat (ap (o "Option.some") nat x) k))}))

(defn- heartbeats-of [f]
  (let [hb (volatile! 100000000)]
    [(binding [kb/*heartbeats* hb] (f)) (- 100000000 @hb)]))

(deftest same-definition-arguments-compare-first-to-last
  (testing "`bind (some n) (fun x => chain k x)` against chain k n: both are Option.bind, so
            lazy delta compares their arguments before unfolding; the first, `some n` against
            `g n`, fails at once, where the last, the continuations, are misaligned all the
            way down (exponential in k when compared first)"
    (let [t (tc/mk-tc @init/env)
          {:keys [chain n bind-some]} (bind-chains t)
          at (fn [k] (heartbeats-of #(tc/def-eq? t (bind-some n (lam "x" nat (chain k (b 0)))) (chain k n))))
          [ok8 hb8] (at 8)
          [ok16 hb16] (at 16)]
      (is (true? ok8))
      (is (true? ok16))
      (is (< hb16 2000) (str "heartbeats at depth 16: " hb16 " (at 8: " hb8 ")"))))
  (testing "the same shape, not equal, is refused"
    (let [t (tc/mk-tc @init/env)
          {:keys [chain n bind-some]} (bind-chains t)
          zero (lit 0)]
      (is (false? (first (heartbeats-of #(tc/def-eq? t (bind-some zero (lam "x" nat (chain 12 (b 0)))) (chain 12 n))))))
      (is (false? (first (heartbeats-of #(tc/def-eq? t (bind-some n (lam "x" nat (chain 12 (b 0)))) (chain 11 n)))))))))
