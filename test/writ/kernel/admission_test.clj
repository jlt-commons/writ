(ns writ.kernel.admission-test
  "Ported from Ansatz's test/ansatz/kernel_inductive_admission_test.clj,
  test/ansatz/kernel/constructor_parent_test.clj and the admission cases
  of test/ansatz/kernel/typechecker_test.clj (Apache 2.0): inductive
  admission against Lean's environment::add_inductive.  An exported group
  is admitted only when every judgment derives from the declaration and
  each record equals the one generated; record metadata never decides.
  The findings are those of Ansatz's K4 kernel audit, the Lean outcomes
  observed with Lean v4.36.0.  Over Lean's Init (writ.kernel.init-env)."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.env :as env]
            [writ.kernel.expr :as e]
            [writ.kernel.inductive :as ind]
            [writ.kernel.init-env :as init]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]
            [writ.kernel.tc :as tc]))

(defn- nm [s] (n/from-string s))
(defn- c ([s] (e/const (nm s) [])) ([s lvls] (e/const (nm s) lvls)))
(defn- pi [x d body] (e/pi x d body :default))
(defn- ipi [x d body] (e/pi x d body :implicit))
(defn- lam [x d body] (e/lam x d body :default))
(defn- ap [f & xs] (e/mk-apps f xs))
(def ^:private b e/bvar)
(defn- P [s] (l/param (nm s)))
(def ^:private l0 l/zero)
(def ^:private l1 (l/succ l/zero))
(def ^:private prop e/prop)
(def ^:private type0 (e/sort l1))
(def ^:private nat (c "Nat"))

(defn- refusal
  "The :kernel/error f throws, or nil when it returns."
  [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo ex (or (:kernel/error (ex-data ex)) :error))))

(defn- decl
  "An inductive declaration: types are [name type [[ctor-name ctor-type] ...]]."
  [lps np & types]
  {:lparams (mapv nm lps) :nparams np :unsafe? false
   :types (mapv (fn [[t ty ctors]] {:name (nm t) :type ty
                                    :ctors (mapv (fn [[cn ct]] {:name (nm cn) :type ct}) ctors)})
                types)})

(defn- declare-rejection [env d] (refusal #(ind/add-declaration env d)))

(defn- generate
  "The records the kernel generates for d over env, in Lean's order."
  [env d]
  (vec (ind/generated-constants (ind/add-declaration env d) d)))

(defn- rejection
  "The :kernel/error admitting the exported records gives, nil if admitted."
  [env records]
  (refusal #(ind/add-inductive env {:kind :inductive-group
                                    :types (filterv (comp #{:induct} :kind) records)
                                    :ctors (filterv (comp #{:ctor} :kind) records)
                                    :recs (filterv (comp #{:rec} :kind) records)})))

(defn- by-name [records s] (first (filter #(= (nm s) (:name %)) records)))
(defn- replace-record [records s f] (mapv #(if (= (nm s) (:name %)) (f %) %) records))

(defn- induct [s type & {:as more}]
  (merge {:kind :induct :name (nm s) :level-params [] :type type :num-params 0 :num-indices 0
          :all [(nm s)] :ctors [] :num-nested 0 :rec? false :reflexive? false :unsafe? false}
         more))

(defn- ctor [s type ind & {:as more}]
  (merge {:kind :ctor :name (nm s) :level-params [] :type type :induct (nm ind) :cidx 0 :num-params 0
          :num-fields 0 :unsafe? false}
         more))

;; --- finding 2: constructor records are a bijection with the constructor list ----------

(deftest f2-constructor-membership-is-a-bijection
  (let [E @init/env
        honest (generate E (decl [] 0 ["KE" prop []]))
        unit (generate E (decl [] 0 ["KU" type0 [["KU.mk" (c "KU")]]]))]
    (testing "control: the empty proposition is admitted, its motive explicit"
      (is (nil? (rejection E honest)))
      (is (= :default (e/binder-info (:type (by-name honest "KE.rec"))))))
    (testing "a constructor record outside the inductive's list (KE.rec into every universe, then False)"
      (is (= :invalid-inductive-block (rejection E (conj honest (ctor "KE.intro" (c "KE") "KE"))))))
    (testing "a constructor listed but without a record"
      (is (= :invalid-inductive-block (rejection E (replace-record honest "KE" #(assoc % :ctors [(nm "KE.intro")]))))))
    (testing "duplicate constructor records"
      (is (= :invalid-inductive-block (rejection E (conj unit (by-name unit "KU.mk"))))))
    (testing "a family without its recursor record"
      (is (= :invalid-inductive-block (rejection E (filterv #(not= :rec (:kind %)) unit)))))))

;; --- finding 3: metadata is derived, never taken from the records ------------------------

(deftest f3-a-misleading-all-cannot-hide-a-negative-occurrence
  ;; mutual KA KB with KB.mk : (KB → Nat) → KB, and KB.all = [KA]
  (is (= :non-positive
         (rejection @init/env
                    [(induct "KA" type0 :all [(nm "KA") (nm "KB")] :ctors [(nm "KA.mk")] :rec? true)
                     (induct "KB" type0 :all [(nm "KA")] :ctors [(nm "KB.mk")] :rec? true)
                     (ctor "KA.mk" (pi "b" (c "KB") (c "KA")) "KA" :num-fields 1)
                     (ctor "KB.mk" (pi "f" (pi "x" (c "KB") nat) (c "KB")) "KB" :num-fields 1)]))))

(deftest f3-record-metadata-is-compared
  (let [E @init/env]
    (testing "a false rec? (which would allow structure eta on a recursive type)"
      (let [honest (generate E (decl [] 0 ["KR" type0 [["KR.mk" (pi "f" (pi "x" nat (c "KR")) (c "KR"))]]]))]
        (is (nil? (rejection E honest)))
        (is (= :export-mismatch (rejection E (replace-record honest "KR" #(assoc % :rec? false)))))))
    (testing "a wrong constructor num-params (where projections find the fields)"
      (let [honest (generate E (decl [] 1 ["KW" (pi "α" type0 type0)
                                           [["KW.mk" (ipi "α" type0 (pi "a" (b 0) (ap (c "KW") (b 1))))]]]))]
        (is (nil? (rejection E honest)))
        (is (= :export-mismatch (rejection E (replace-record honest "KW.mk" #(assoc % :num-params 0)))))))))

;; --- finding 4: nested positivity goes through the auxiliary block -----------------------

(deftest f4-a-contravariant-container-is-no-positive-nesting
  (let [env (ind/add-declaration @init/env (decl [] 1 ["KContra" (pi "α" type0 type0)
                                                       [["KContra.mk" (ipi "α" type0 (pi "f" (pi "x" (b 0) nat)
                                                                                         (ap (c "KContra") (b 1))))]]]))]
    (is (= :non-positive
           (declare-rejection env (decl [] 0 ["KBad" type0 [["KBad.mk" (pi "c" (ap (c "KContra") (c "KBad")) (c "KBad"))]]]))))))

(deftest nested-positivity
  (let [E @init/env
        list0 (fn [x] (ap (c "List" [l0]) x))
        one (fn [s field] (decl [] 0 [s type0 [[(str s ".mk") (pi "x" field (c s))]]]))]
    (is (= :non-positive (declare-rejection E (one "BadN" (list0 (pi "_" (c "BadN") (c "BadN"))))))
        "a negative occurrence nested inside List")
    (is (nil? (declare-rejection E (one "TreeN" (list0 (c "TreeN"))))))
    (is (nil? (declare-rejection E (one "RoseN" (list0 (list0 (c "RoseN")))))) "doubly nested")))

(deftest a-recursive-occurrence-must-be-at-the-parameters
  ;; BadP.mk : (α β : Prop) → BadP β → BadP α
  (is (= :invalid-occurrence
         (declare-rejection @init/env (decl [] 1 ["BadP" (pi "alpha" prop prop)
                                                  [["BadP.mk" (pi "alpha" prop (pi "beta" prop (pi "_" (ap (c "BadP") (b 0))
                                                                                                   (ap (c "BadP") (b 2)))))]]])))))

;; --- findings 5 and 6: rules compared structurally, in the record's universes -------------

(deftest f5-an-ill-typed-rule-rhs-is-refused
  ;; (fun (x : Nat) => mk) Prop beta-reduces to the generated mk, but is ill-typed
  (let [E @init/env
        honest (generate E (decl [] 0 ["KU5" type0 [["KU5.mk" (c "KU5")]]]))
        rhs (:rhs (first (:rules (by-name honest "KU5.rec"))))
        inner (e/binder-body rhs)
        bad (lam (e/binder-name rhs) (e/binder-type rhs)
                 (lam (e/binder-name inner) (e/binder-type inner) (ap (lam "x" nat (b 1)) prop)))]
    (is (nil? (rejection E honest)))
    (is (= :export-mismatch (rejection E (replace-record honest "KU5.rec" #(assoc-in % [:rules 0 :rhs] bad)))))))

(deftest f6-recursor-universe-renaming-applies-to-rules
  (let [E @init/env
        honest (generate E (decl [] 0 ["KU6" type0 [["KU6.mk" (c "KU6")]]]))
        u (first (:level-params (by-name honest "KU6.rec")))
        ren #(e/instantiate-lparams % {u (P "v")})]
    (is (= :export-mismatch
           (rejection E (replace-record honest "KU6.rec" #(assoc % :level-params [(nm "v")] :type (ren (:type %))))))
        "the type renamed, the rules still in the generator's universe")
    (is (nil? (rejection E (replace-record honest "KU6.rec"
                                           (fn [rec] (-> rec
                                                         (assoc :level-params [(nm "v")] :type (ren (:type rec)))
                                                         (update :rules (fn [rs] (mapv #(update % :rhs ren) rs))))))))
        "type and rules renamed together")))

;; --- finding 7: occurrences checked on the syntax, parameters manifest --------------------

(deftest f7-uniform-occurrences-and-manifest-parameters
  (let [E @init/env]
    (testing "a non-uniform occurrence under a beta redex"
      (let [redex (ap (lam "x" type0 (c "Unit")) (ap (c "KT7") nat))]
        (is (= :invalid-occurrence
               (declare-rejection E (decl [] 1 ["KT7" (pi "α" type0 type0)
                                                [["KT7.mk" (ipi "α" type0 (pi "a" redex (ap (c "KT7") (b 1))))]]]))))))
    (testing "get_params does not reduce: KI6 : KHA, KHA := Type → Type, with one parameter"
      (let [env (tc/add-decl E {:kind :def :name (nm "KHA") :level-params [] :type (e/sort (l/succ l1))
                                :value (pi "x" type0 type0) :hints 1 :safety :safe :all [(nm "KHA")]})]
        (is (= :num-params (declare-rejection env (decl [] 1 ["KI6" (c "KHA") []]))))))))

;; --- finding 10: closedness and the reserved prefix ---------------------------------------

(deftest f10-closedness-and-the-reserved-prefix
  (let [E @init/env]
    (is (= :has-fvar (declare-rejection E (decl [] 0 ["KI10b" type0 [["KI10b.mk" (pi "a" (e/fvar 1) (c "KI10b"))]]]))))
    (let [env (tc/add-decl E {:kind :axiom :name (nm "_nested.KX_1") :level-params [] :type type0})]
      (is (= :reserved-name
             (declare-rejection env (decl [] 0 ["KI10c" type0 [["KI10c.mk" (pi "a" (c "_nested.KX_1") (c "KI10c"))]]])))))))

;; --- finding 11: field universes by is_geq, mutual headers by is_equivalent ---------------

(def ^:private s11 (l/imax (P "a") (P "b")))
(defn- hdr11 [lv] (pi "P" (e/sort (P "a")) (pi "Q" (e/sort (P "b")) (e/sort lv))))
(defn- ctor11 [I field]
  (ipi "P" (e/sort (P "a")) (ipi "Q" (e/sort (P "b")) (pi "f" field (ap I (b 2) (b 1))))))
(def ^:private PQ (pi "x" (b 1) (b 1)))

(deftest f11-universe-comparisons
  (let [E @init/env]
    (is (= :universe-too-big
           (declare-rejection E (decl ["a" "b" "c"] 2 ["KI4" (hdr11 (l/imax (P "c") s11))
                                                       [["KI4.mk" (ctor11 (c "KI4" [(P "a") (P "b") (P "c")]) PQ)]]])))
        "a field of Sort (imax a b) does not fit Sort (imax c (imax a b))")
    (is (nil? (declare-rejection E (decl ["a" "b"] 2 ["KI5" (hdr11 s11)
                                                      [["KI5.mk" (ctor11 (c "KI5" [(P "a") (P "b")]) (pi "g" PQ (b 1)))]]])))
        "a field of Sort (imax s b) fits Sort s")
    (is (= :universe-mismatch
           (declare-rejection E (decl ["a" "b"] 2 ["KM1" (hdr11 s11) []] ["KM2" (hdr11 (l/max s11 (P "b"))) []])))
        "mutual headers Sort s and Sort (max s b) are not equivalent")
    (is (= :param-mismatch
           (declare-rejection E (decl ["a" "b"] 1 ["KD1" (pi "X" (e/sort s11) prop) []]
                                      ["KD2" (pi "X" (e/sort (l/max s11 (P "b"))) prop) []])))
        "parameter domains compared by is_def_eq, whose sort case is is_equivalent")))

;; --- nested occurrences and auxiliary recursors -------------------------------------------

(deftest nested-occurrences-are-identified-up-to-binder-names
  (let [env (ind/add-declaration @init/env (decl [] 2 ["KC" (pi "f" (pi "x" nat nat) (pi "α" type0 type0))
                                                       [["KC.mk" (ipi "f" (pi "x" nat nat)
                                                                      (ipi "α" type0 (pi "a" (b 0) (ap (c "KC") (b 2) (b 1)))))]]]))
        env (ind/add-declaration env (decl [] 0 ["KTn" type0
                                                 [["KTn.node" (pi "a" (ap (c "KC") (lam "x" nat (b 0)) (c "KTn"))
                                                                  (pi "b" (ap (c "KC") (lam "y" nat (b 0)) (c "KTn")) (c "KTn")))]]]))]
    (is (= 1 (:num-nested (env/lookup env (nm "KTn")))))
    (is (= 2 (:num-motives (env/lookup env (nm "KTn.rec")))))))

(deftest nested-auxiliary-recursors-carry-their-canonical-names
  (let [E @init/env
        honest (generate E (decl [] 0 ["KTree" type0 [["KTree.node" (pi "c" (ap (c "List" [l0]) (c "KTree")) (c "KTree"))]]]))]
    (is (= [(nm "List.nil") (nm "List.cons")] (mapv :ctor (:rules (by-name honest "KTree.rec_1")))))
    (is (nil? (rejection E honest)))
    (is (= :invalid-inductive-block (rejection E (replace-record honest "KTree.rec_1" #(assoc % :name (nm "List.nested_1.rec")))))
        "the auxiliary recursor under a temporary name")
    (is (= :invalid-inductive-block (rejection E (filterv #(not= (nm "KTree.rec_1") (:name %)) honest))))))

(deftest auxiliary-names-keep-macro-scopes
  (is (= (nm "x_1._@.M._hyg.3") (n/append-after (nm "x._@.M._hyg.3") 1)))
  (is (= (nm "x_ih._@.M._hyg.3") (n/append-after (nm "x._@.M._hyg.3") "_ih")))
  (testing "nesting through a container with a hygienic name restores its constructor names"
    (let [box "KBox._@.M._hyg.3"
          env (ind/add-declaration @init/env (decl [] 1 [box (pi "α" type0 type0)
                                                         [[(str box ".mk") (ipi "α" type0 (pi "a" (b 0) (ap (c box) (b 1))))]]]))
          recs (generate env (decl [] 0 ["KHT" type0 [["KHT.node" (pi "b" (ap (c box) (c "KHT")) (c "KHT"))]]]))]
      (is (= [(nm (str box ".mk"))] (mapv :ctor (:rules (by-name recs "KHT.rec_1"))))))))

(deftest rows-may-name-their-universe-parameters-independently
  (let [E @init/env
        honest (generate E (decl ["u"] 0 ["KP" (e/sort (l/succ (P "u"))) [["KP.mk" (c "KP" [(P "u")])]]]))
        ctor-as (fn [lps ty] (replace-record honest "KP.mk" #(assoc % :level-params (mapv nm lps) :type ty)))]
    (is (nil? (rejection E honest)))
    (is (nil? (rejection E (ctor-as ["v"] (c "KP" [(P "v")])))) "KP.mk.{v} : KP.{v} is the same row")
    (is (= :invalid-inductive-block (rejection E (ctor-as ["v"] (c "KP" [(P "w")])))) "an undeclared universe")
    (is (= :invalid-inductive-block (rejection E (ctor-as [] (c "KP" [l0])))) "the wrong number of universes")))

(defn- flip-binder-infos [x]
  (let [flip #(if (= :implicit %) :default :implicit)]
    (cond (e/lam? x) (e/lam (e/binder-name x) (flip-binder-infos (e/binder-type x)) (flip-binder-infos (e/binder-body x)) (flip (e/binder-info x)))
          (e/pi? x) (e/pi (e/binder-name x) (flip-binder-infos (e/binder-type x)) (flip-binder-infos (e/binder-body x)) (flip (e/binder-info x)))
          (e/app? x) (e/app (flip-binder-infos (e/app-fn x)) (flip-binder-infos (e/app-arg x)))
          :else x)))

(deftest records-differing-in-binder-infos-are-the-same
  (let [E @init/env
        honest (generate E (decl [] 0 ["KU8" type0 [["KU8.mk" (c "KU8")]]]))
        variant (replace-record honest "KU8.rec"
                                (fn [rec] (-> rec (update :type flip-binder-infos)
                                              (update :rules (fn [rs] (mapv #(update % :rhs flip-binder-infos) rs))))))]
    (is (not= (:type (by-name honest "KU8.rec")) (:type (by-name variant "KU8.rec"))) "the variant differs in binder infos")
    (is (nil? (rejection E variant)) "compared as Lean's structural equality, which ignores them")))

;; --- universe parameter flags, level normal forms -----------------------------------------

(deftest sort-and-const-derive-the-level-parameter-flag
  (let [v (nm "v")
        hdr (e/sort (l/succ (l/param v)))
        env (ind/add-declaration @init/env (decl ["v"] 0 ["KI3" hdr []]))]
    (is (e/has-lparam? hdr))
    (is (e/has-lparam? (c "KI3" [(l/param v)])))
    (is (= (e/sort l1) (tc/infer-type (tc/mk-tc env) (c "KI3" [l0]))))))

(deftest level-normal-forms-order-names-from-the-root
  (is (= "(max a.b z)" (str (l/normalize (l/max (P "z") (l/param (nm "a.b")))))))
  (is (neg? (n/compare-names (nm "a.b") (nm "z"))))
  (is (neg? (n/compare-names (nm "a") (nm "a.b")))))

(deftest loose-bvar-search-is-linear-in-the-dag
  ;; t(k+1) = Nat.add t(k) t(k) over #5: 2^60 paths, each shared node visited once
  (let [t (reduce (fn [t _] (ap (c "Nat.add") t t)) (b 5) (range 60))]
    (is (false? (e/has-loose-bvar? t 0)))
    (is (true? (e/has-loose-bvar? t 5)))))

;; --- constructors return their own type ---------------------------------------------------

(deftest a-constructor-returns-its-own-mutual-parent
  (doseq [unsafe? [false true]]
    (testing (str "unsafe " unsafe?)
      (let [d (fn [a bb] (assoc (decl [] 0 ["ParentA" type0 [["ParentA.mk" (c a)]]] ["ParentB" type0 [["ParentB.mk" (c bb)]]])
                                :unsafe? unsafe?))]
        (is (nil? (declare-rejection env/empty-env (d "ParentA" "ParentB"))))
        (is (= :invalid-ctor-type (declare-rejection env/empty-env (d "ParentB" "ParentB"))))
        (is (= :invalid-ctor-type (declare-rejection env/empty-env (d "ParentA" "ParentA"))))))))

;; --- quotients ----------------------------------------------------------------------------

(deftest non-canonical-quotient-declarations-are-refused
  (let [E @init/env
        quot (fn [s lps type kind] {:kind :quot :name (nm s) :level-params (mapv nm lps) :type type :quot-kind kind})
        with-eq (reduce ind/add-item env/empty-env
                        [{:kind :inductive-group :types [(env/lookup E (nm "Eq"))] :ctors [(env/lookup E (nm "Eq.refl"))]
                          :recs [(env/lookup E (nm "Eq.rec"))]}])]
    (is (= :invalid-quot (refusal #(tc/add-decl E (quot "BogusQuot" [] (c "False") :ind))))
        "a bogus name: the BogusQuot : False exploit")
    (is (= :invalid-quot (refusal #(tc/add-decl with-eq (quot "Quot.mk" ["u"] (c "False") :ctor))))
        "a canonical name with a bogus type")
    (is (= :already-declared (refusal #(tc/add-decl E (env/lookup E (nm "Quot.mk"))))))
    (testing "the real primitives admitted in order"
      (let [qenv (reduce (fn [env s] (tc/add-decl env (env/lookup E (nm s)))) with-eq ["Quot" "Quot.mk" "Quot.lift" "Quot.ind"])]
        (is (env/quot-enabled? qenv))))))

(deftest quot-ind-major-is-argument-four
  ;; Quot.ind {α} {r} {β} (mk : ∀ a, β (Quot.mk r a)) (q : Quot r) : β q
  (let [E @init/env
        t (tc/mk-tc E)
        u [l1]
        r (lam "a" nat (lam "b" nat (c "True")))
        qt (ap (c "Quot" u) nat r)
        beta (lam "q" qt prop)
        mk (tc/add-local! t (tc/fresh-fvar-id! t) "mk" (pi "a" nat (ap beta (ap (c "Quot.mk" u) nat r (b 0)))))
        a (e/nat-lit 3)
        q (ap (c "Quot.mk" u) nat r a)]
    (is (= (e/app mk a) (tc/whnf-core t (ap (c "Quot.ind" u) nat r beta mk q))))
    (is (= (e/app mk a) (tc/whnf-core t (ap (c "Quot.ind" u) nat r beta mk (e/let-expr "q" qt q (b 0)))))
        "the major is reduced first")
    (let [over (ap (c "Quot.ind" u) nat r beta mk (e/app q a))]
      (is (= over (tc/whnf-core t over)) "Quot.mk must carry exactly three arguments"))
    (testing "Quot.lift: major 5 of 6, extra arguments reapplied"
      (let [f (tc/add-local! t (tc/fresh-fvar-id! t) "f" (pi "a" nat (pi "x" nat nat)))
            h (tc/add-local! t (tc/fresh-fvar-id! t) "h" prop)
            extra (e/nat-lit 9)]
        (is (= (ap f a extra) (tc/whnf-core t (ap (c "Quot.lift" [l1 l1]) nat r (pi "x" nat nat) f h q extra))))))
    (testing "a definition hiding Quot.mk: quot_reduce_rec puts the major in full whnf, so whnf-core unfolds it too"
      (let [env (tc/add-decl E {:kind :def :name (nm "KMkq") :level-params [] :type qt :value q :hints 1 :safety :safe
                                :all [(nm "KMkq")]})
            t (tc/mk-tc env)
            mk (tc/add-local! t (tc/fresh-fvar-id! t) "mk" (pi "a" nat (ap beta (ap (c "Quot.mk" u) nat r (b 0)))))
            term (ap (c "Quot.ind" u) nat r beta mk (c "KMkq"))]
        (is (= (e/app mk a) (tc/whnf-core t term)))
        (is (= (e/app mk a) (tc/whnf t term)))))))
