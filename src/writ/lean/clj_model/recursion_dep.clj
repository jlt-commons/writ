(ns writ.lean.clj-model.recursion-dep
  "Dependent functional induction for non-tail-recursive counter functions (issue #249).

   `writ.lean.clj-model.recursion`'s `CljM.fix<k>.induct` uses a state-independent postcondition
   `Q : Option CljM.V → Prop`, which cannot close non-tail calls whose result the step computes
   with (`(inc (half (dec m)))`, `(inc (thirds (- n 3)))`). When standard template induction
   fails on a unary `Nat`-counter function whose goal equates the call's result to an `Int`
   expression `E(n)`, this namespace proves the functional equality

     ∀ c… fuel n, CljM.weight (vlong (Int.ofNat n)) < fuel
                  → CljM.fix1 F fuel 0 (vlong (Int.ofNat n)) = some (vlong E(n))

   by strong induction (`CljM.fix1.induct_dep`, proved once per env with no new axioms),
   rewriting each recursive call with the induction hypothesis and closing the resulting
   arithmetic equalities via `omega`."
  (:require [writ.lean.clj-model.recursion-gen :as rgen]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.tactic.basic :as basic]
            [writ.lean.tactic.extract :as extract]
            [writ.lean.tactic.proof :as tp]))

(def ^:private nm rgen/nm)
(def ^:private c rgen/c)
(def ^:private l1 rgen/l1)
(def ^:private V rgen/V)
(def ^:private NatT rgen/NatT)
(def ^:private IntT rgen/IntT)
(def ^:private OptV (e/app (e/const' (nm "Option") [lvl/zero]) V))
(def ^:private const-app? rgen/const-app?)

(def ^:private fresh (atom 8000000000))
(defn- fresh-id [] (swap! fresh inc))

(defn- pi [binders body]
  (reduce (fn [b [id n t]] (e/forall' n t (e/abstract1 b id) :default)) body (rseq (vec binders))))

(defn- lam* [binders body]
  (reduce (fn [b [id n t]] (e/lam n t (e/abstract1 b id) :default)) body (rseq (vec binders))))

(defn- arrows [doms cod]
  (reduce (fn [acc d] (e/forall' "_" d acc :default)) cod (reverse doms)))

(defn- self-type [] (arrows [NatT V] OptV))

(defn- nat-lt [a b]
  (e/app* (e/const' (nm "LT.lt") [lvl/zero]) NatT (c "instLTNat") a b))

(defn- eq-of [ty a b] (e/app* (e/const' (nm "Eq") [l1]) ty a b))
(defn- some-vlong [x] (e/app* (e/const' (nm "Option.some") [lvl/zero]) V (e/app (c "CljM.V.vlong") x)))
(defn- weight [x] (e/app (c "CljM.weight") x))

(def ^:private induct-dep-name "CljM.fix1.induct_dep")

(defn ensure-induct-dep!
  "Prove `CljM.fix1.induct_dep` once per env: `CljM.fix1.induct` with `Q` depending on `t x1`."
  []
  (when-not (env/lookup @state/lean-env (nm induct-dep-name))
    (let [selft '(=> Nat CljM.V (Option CljM.V))
          params ['F :- (list '=> selft selft)
                  'I :- '(=> Nat CljM.V Prop)
                  'Q :- '(=> Nat CljM.V (Option CljM.V) Prop)
                  'mu :- '(=> Nat CljM.V Nat)
                  'step :- (list 'forall ['self selft 't 'Nat 'x1 'CljM.V]
                                 (list '=> '(I t x1)
                                       '(forall [t2 Nat y1 CljM.V]
                                          (=> (I t2 y1) (< (mu t2 y1) (mu t x1)) (Q t2 y1 (self t2 y1))))
                                       '(Q t x1 (F self t x1))))
                  'fuel :- 'Nat]
          prop '(forall [t Nat x1 CljM.V]
                  (=> (I t x1) (< (mu t x1) fuel) (Q t x1 (CljM.fix1 F fuel t x1))))
          tactics '[(induction fuel)
                    (intro t x1 hI hmu) (omega)
                    (rename_i n ih) (intro t x1 hI hmu) (rw [CljM.fix1.eq_2])
                    (apply step) (exact hI)
                    (intro t2 y1 hI2 hlt) (apply ih) (exact hI2) (omega)]]
      (binding [a/*verbose* false]
        (a/prove-theorem (symbol induct-dep-name) params prop tactics))))
  induct-dep-name)

(defn- local-id [g n]
  (let [n (name/binder n)]
    (last (keep (fn [[id d]] (when (= n (:name d)) id)) (sort-by key (:lctx g))))))

(defn- attempt [ps tac]
  (try (a/run-tactic ps tac)
       (catch clojure.lang.ExceptionInfo ex
         (if (#{:tactic-error :elab-error} (:kind (ex-data ex))) nil (throw ex)))))

(defn- prove-prop [ps g prop]
  (let [ps0 (assoc ps :goals [])
        [ps1 mid] (tp/fresh-mvar ps0 prop (:lctx g))
        ps1 (assoc ps1 :root-mvar mid :goals [mid])
        simp-args (cond-> [(symbol "clj_model") 'List.length]
                    (local-id g "hrec") (conj '-hrec))
        solved (or (when-let [ps2 (attempt ps1 '(omega))]
                     (when (empty? (:goals ps2)) ps2))
                   (when-let [ps2 (attempt ps1 (list 'simp_all simp-args))]
                     (if (empty? (:goals ps2))
                       ps2
                       (when-let [ps3 (attempt ps2 '(omega))]
                         (when (empty? (:goals ps3)) ps3)))))]
    (when solved (extract/extract solved))))

(defn- self-call [x self-id]
  (let [seen (java.util.IdentityHashMap.)]
    (letfn [(walk [x]
              (when-not (.containsKey seen x)
                (.put seen x true)
                (or (when (e/app? x)
                      (let [[h args] (e/get-app-fn-args x)]
                        (when (and (e/fvar? h) (= self-id (e/fvar-id h)) (= 2 (count args))) args)))
                    (case (e/tag x)
                      :app (or (walk (e/app-fn x)) (walk (e/app-arg x)))
                      :lam (or (walk (e/lam-type x)) (walk (e/lam-body x)))
                      nil))))]
      (walk x))))

(defn- inv-pred []
  (let [t [(fresh-id) "t" NatT]
        x [(fresh-id) "x" V]
        a [(fresh-id) "a" NatT]
        ex-body (eq-of V (e/fvar (first x)) (e/app (c "CljM.V.vlong") (rgen/int-of-nat (e/fvar (first a)))))
        ex-lam (lam* [a] ex-body)]
    (lam* [t x] (e/app* (e/const' (nm "Exists") [l1]) NatT ex-lam))))

(defn- q-pred [spec-abs]
  (let [t [(fresh-id) "t" NatT]
        x [(fresh-id) "x" V]
        r [(fresh-id) "r" OptV]
        a [(fresh-id) "a" NatT]
        av (e/fvar (first a))
        hx (eq-of V (e/fvar (first x)) (e/app (c "CljM.V.vlong") (rgen/int-of-nat av)))
        eqr (eq-of OptV (e/fvar (first r)) (some-vlong (e/instantiate1 spec-abs av)))]
    (lam* [t x r] (pi [a] (arrows [hx] eqr)))))

(defn- mu-pred []
  (let [t [(fresh-id) "t" NatT]
        x [(fresh-id) "x" V]]
    (lam* [t x] (weight (e/fvar (first x))))))

(defn- rewrite-self-call [ps g {:keys [hrec-id a-id]} call]
  (let [[t' arg] call]
    (when-let [[arg-int] (const-app? arg "CljM.V.vlong" 1)]
      (let [b (rgen/int-to-nat arg-int)
            heq (prove-prop ps g (rgen/int-eq arg-int (rgen/int-of-nat b)))
            a-v (e/app (c "CljM.V.vlong") (rgen/int-of-nat (e/fvar a-id)))
            hmu (when heq (prove-prop ps g (nat-lt (weight arg) (weight a-v))))]
        (when (and heq hmu)
          (let [heqv (e/app* (e/const' (nm "congrArg") [l1 l1]) IntT V
                             arg-int (rgen/int-of-nat b) (c "CljM.V.vlong") heq)
                ex-lam (e/lam "k" NatT (eq-of V arg (e/app (c "CljM.V.vlong") (rgen/int-of-nat (e/bvar 0)))) :default)
                hI2 (e/app* (e/const' (nm "Exists.intro") [l1]) NatT ex-lam b heqv)
                hr (e/app* (e/fvar hrec-id) t' arg hI2 hmu b heqv)]
            (when-let [ps2 (try (basic/rewrite ps hr) (catch clojure.lang.ExceptionInfo _ nil))]
              (or (attempt ps2 (list 'simp_all [(symbol "clj_model") '-hrec])) ps2))))))))

(defn- close-dep-eq [ps g]
  (let [goal (:type g)]
    (or (when-let [[ty lhs rhs] (const-app? goal "Eq" 3)]
          (when (= ty OptV)
            (let [[_ lv] (const-app? lhs "Option.some" 2)
                  [_ rv] (const-app? rhs "Option.some" 2)
                  [li] (when lv (const-app? lv "CljM.V.vlong" 1))
                  [ri] (when rv (const-app? rv "CljM.V.vlong" 1))]
              (when (and li ri)
                (when-let [hi (prove-prop ps g (rgen/int-eq li ri))]
                  (let [wrap (e/lam "z" IntT (some-vlong (e/bvar 0)) :default)]
                    (basic/exact ps (e/app* (e/const' (nm "congrArg") [l1 l1]) IntT OptV li ri wrap hi))))))))
        (when-let [ps2 (attempt ps '(omega))]
          (when (empty? (:goals ps2)) ps2)))))

(defn- close-dep-goal [ps gid]
  (loop [ps (assoc ps :goals [gid])
         steps 4]
    (cond
      (empty? (:goals ps)) ps
      (neg? steps) nil
      :else
      (let [g (tp/current-goal ps)
            self-id (local-id g "self")
            hrec-id (local-id g "hrec")
            a-id (local-id g "a0")
            call (when self-id (self-call (:type g) self-id))]
        (if call
          (when-let [ps2 (and hrec-id a-id (rewrite-self-call ps g {:hrec-id hrec-id :a-id a-id} call))]
            (recur ps2 (dec steps)))
          (close-dep-eq ps g))))))

(defn- split-and-simp [ps simp-tac]
  (loop [ps ps
         todo (vec (:goals ps))
         done []]
    (if-let [gid (first todo)]
      (if-let [ps2 (attempt (assoc ps :goals [gid]) '(split_ifs))]
        (let [ps3 (a/run-tactic ps2 (list 'all_goals (list 'try simp-tac)))]
          (recur ps3 (into (vec (:goals ps3)) (rest todo)) done))
        (recur ps (rest todo) (conj done gid)))
      (assoc ps :goals done))))

(defn- finish [ps cname goal]
  (extract/verify ps)
  (env/check-constant (:env ps) (env/mk-thm (nm cname) [] goal (extract/extract ps))))

(defn- dep-step-statement [F other-ctx spec-abs]
  (let [self [(fresh-id) "self" (self-type)]
        t [(fresh-id) "t" NatT]
        x1 [(fresh-id) "x1" V]
        t2 [(fresh-id) "t2" NatT]
        y1 [(fresh-id) "y1" V]
        I (inv-pred)
        Q (q-pred spec-abs)
        mu (mu-pred)
        hyp (pi [t2 y1]
                (arrows [(e/app* I (e/fvar (first t2)) (e/fvar (first y1)))
                         (nat-lt (e/app* mu (e/fvar (first t2)) (e/fvar (first y1)))
                                 (e/app* mu (e/fvar (first t)) (e/fvar (first x1))))]
                        (e/app* Q (e/fvar (first t2)) (e/fvar (first y1))
                                (e/app* (e/fvar (first self)) (e/fvar (first t2)) (e/fvar (first y1))))))]
    (pi (concat other-ctx [self t x1])
        (arrows [(e/app* I (e/fvar (first t)) (e/fvar (first x1))) hyp]
                (e/app* Q (e/fvar (first t)) (e/fvar (first x1))
                        (e/app* F (e/fvar (first self)) (e/fvar (first t)) (e/fvar (first x1))))))))

(defn- prove-dep-step [env {:keys [F other-ctx spec-abs unfold cname]}]
  (let [step-goal (dep-step-statement F other-ctx spec-abs)
        [ps _] (tp/start-proof env step-goal)
        cs (mapv second other-ctx)
        ps (basic/intros ps (into cs ["self" "t" "x1" "hI" "hrec" "a0" "hx"]))
        ps (a/run-tactic ps '(rw [hx]))
        ps (a/run-tactic ps '(rw [hx] at hrec))
        s (symbol "clj_model")
        ps (a/run-tactic ps (list 'try (list 'simp (conj (vec unfold) s))))
        ps (split-and-simp ps (list 'simp_all [s '-hrec]))
        ps (reduce (fn [ps gid]
                     (let [others (vec (remove #{gid} (:goals ps)))]
                       (if-let [ps2 (close-dep-goal ps gid)]
                         (assoc ps2 :goals others)
                         (reduced nil))))
                   ps (vec (:goals ps)))]
    (when (and ps (empty? (:goals ps)))
      (finish ps (str cname ".dep_step") step-goal))))

(defn- nat-arg-fvar-id [grp init-templates]
  (when (and (= 1 (:k grp)) (= 1 (count init-templates)))
    (let [[iexpr] (const-app? (first (:args (first init-templates))) "CljM.V.vlong" 1)
          nfv (when iexpr (rgen/nat-to-int-arg iexpr))
          nid (when (and nfv (e/fvar? nfv)) (e/fvar-id nfv))
          n-entry (when nid (some #(when (= nid (first %)) %) (:ctx grp)))]
      (when (and n-entry (= NatT (nth n-entry 2)))
        nid))))

(defn- entry-fvars [entry]
  (let [t (nth entry 2 nil)
        v (nth entry 3 nil)]
    (cond-> (if t (rgen/fvars-in t) [])
      v (into (rgen/fvars-in v)))))

(defn- filter-other-ctx
  "Drop `nid` and transitively any context entry whose type (or value) references `nid` or
   a previously dropped fvar id, so `other-ctx` stays self-contained."
  [ctx nid]
  (loop [kept ctx
         dropped #{nid}]
    (let [newly-dropped (into #{}
                              (keep (fn [entry]
                                      (let [id (first entry)]
                                        (when (or (dropped id)
                                                  (some dropped (entry-fvars entry)))
                                          id))))
                              kept)]
      (if (empty? newly-dropped)
        (vec kept)
        (let [dropped' (into dropped newly-dropped)]
          (recur (filterv #(not (dropped' (first %))) kept) dropped'))))))

(defn- dep-spec-info [grp init-templates]
  (when-let [nid (nat-arg-fvar-id grp init-templates)]
    (when-let [target (rgen/extract-vlong-eq-target (:q-body grp) (:r-id grp))]
      (let [other-ctx (filter-other-ctx (:ctx grp) nid)
            other-ids (set (map first other-ctx))
            allowed (conj other-ids nid)
            init-arg (first (:args (first init-templates)))]
        (when (and (every? allowed (rgen/fvars-in target))
                   (every? allowed (rgen/fvars-in init-arg))
                   (every? other-ids (rgen/fvars-in (:F grp)))
                   (every? other-ids (rgen/fvars-in (:tag grp))))
          {:nid nid :other-ctx other-ctx
           :arg-abs (e/abstract1 init-arg nid)
           :spec-abs (e/abstract1 target nid)})))))

(defn prove-dep-group!
  "Try dependent functional induction on unary `Nat`-counter group `grp` whose goal equates
   its result to a `vlong` `Int` expression. Returns `{:name cname :dep? true}` on success,
   or nil when inapplicable or unproved."
  [grp init-templates cname unfold]
  (when-let [{:keys [other-ctx arg-abs spec-abs]} (dep-spec-info grp init-templates)]
    (let [induct (ensure-induct-dep!)
          env0 @state/lean-env
          F (:F grp)]
      (when-let [env1 (prove-dep-step env0 {:F F :other-ctx other-ctx :spec-abs spec-abs
                                            :unfold unfold :cname cname})]
        (let [fuel [(fresh-id) "fuel" NatT]
              n [(fresh-id) "n" NatT]
              nv (e/fvar (first n))
              xv (e/app (c "CljM.V.vlong") (rgen/int-of-nat nv))
              xv-stmt (e/instantiate1 arg-abs nv)
              hmu [(fresh-id) "hmu" (nat-lt (weight xv-stmt) (e/fvar (first fuel)))]
              stmt (pi (concat other-ctx [fuel n hmu])
                       (eq-of OptV (e/app* (c "CljM.fix1") F (e/fvar (first fuel)) (:tag grp) xv-stmt)
                              (some-vlong (e/instantiate1 spec-abs nv))))
              I (inv-pred)
              Q (q-pred spec-abs)
              mu (mu-pred)
              ex-lam (e/lam "k" NatT (eq-of V xv (e/app (c "CljM.V.vlong") (rgen/int-of-nat (e/bvar 0)))) :default)
              refl-xv (e/app* (e/const' (nm "Eq.refl") [l1]) V xv)
              hI (e/app* (e/const' (nm "Exists.intro") [l1]) NatT ex-lam nv refl-xv)
              step-app (apply e/app* (c (str cname ".dep_step")) (map (comp e/fvar first) other-ctx))
              pf (lam* (concat other-ctx [fuel n hmu])
                       (e/app* (c induct) F I Q mu step-app
                               (e/fvar (first fuel)) (:tag grp) xv hI (e/fvar (first hmu)) nv refl-xv))
              env2 (env/check-constant env1 (env/mk-thm (nm cname) [] stmt pf))]
          (reset! state/lean-env env2)
          {:name cname :dep? true})))))
