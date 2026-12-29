(ns writ.lean.clj-model.total-eqf
  "`=` at a fuel that is a state's size (`CljM.eqF`) for `clj_model_total`
   (writ.lean.clj-model.total, writ-c7d.155)."
  (:require [writ.lean.clj-model.total-terms :refer [const one bool-ty btrue V vnil head-name args eqb option beta nat nat-lit nat-val fuel-bound sizes-in fuel-stepped? own-fuel? proj-reduce eqF-steps toNat-ofNat nat-lt nat-le nat-add len]]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.tactic.basic :as basic]
            [writ.lean.tactic.proof :as tp]
            [writ.lean.tc :as tc]))

(defn- goal [ps gid] (tp/current-goal (assoc ps :goals [gid])))

(defn- new-goal [ps gid ty] (tp/fresh-mvar ps ty (:lctx (goal ps gid))))

(defn- close [ps gid term] (tp/assign-mvar ps gid {:kind :exact :term term}))

(defn- fuel-fact
  "ps with gid, a fact of Nat order about a fuel, closed by omega from the sizes in `fuel` and in
   the equations of Nat in gid's context (a fuel stepped, `CljM.ans_fuel`): each is positive,
   and a chain's is above its list's length (`CljM.len_lt_size_lchain`); or nil."
  [{:keys [attempt run]} ps gid fuel]
  (attempt
   #(let [sizes (into (sizes-in fuel)
                      (mapcat (fn [[_ d]] (let [ty (:type d)]
                                            (when (and (= :local (:tag d)) (= "Eq" (head-name ty)) (= nat (first (args ty))))
                                              (sizes-in ty)))))
                      (:lctx (goal ps gid)))
          facts (mapcat (fn [sz]
                          (let [v (first (args sz))]
                            (cons [(nat-lt (nat-lit 0) sz) (e/app (const "CljM.size_pos") v)]
                                  (when (= "CljM.lchain" (head-name v))
                                    (let [ys (first (args v))]
                                      [[(nat-lt (len ys) sz) (e/app (const "CljM.len_lt_size_lchain") ys)]])))))
                        (sort-by str sizes))
          ps (reduce (fn [ps [ty pf]] (basic/exact (basic/have-tac ps "hsz" ty) pf)) (assoc ps :goals [gid]) facts)
          g (first (:goals ps))
          [ps gs] (or (attempt (fn [] (run ps g '(simp only [CljM.length_set CljM.length_map] at *)))) [ps [g]])
          [ps gs] (if (seq gs) (run ps (first gs) '(omega)) [ps gs])]
      (when (empty? gs) ps))))

(defn- fuel-lengths
  "[ps fuel-locals]: ps with goal gid, under `hn : n + k = fuel` (`CljM.ans_fuel`), with
   `List.length ys ≤ n` for each chain `CljM.lchain ys` whose size is in fuel (what
   `CljM.eqF_chain_some` asks of the fuel of a chain's `=`), and hn cleared: the sizes in it
   are a state's, which simp_all and subst_vars on a later path's facts would compute;
   `fuel-locals` lists the new `hlen` ids and `n` newest-first so `prove-bind` can clear them
   once `CljM.eqF` returns `Option.some _`. nil when omega does not show one."
  [ops ps gid fuel]
  (let [n (some (fn [[id d]] (when (and (= :local (:tag d)) (= nat (:type d))) id))
                (reverse (sort-by key (:lctx (goal ps gid)))))
        hn (key (last (sort-by key (filter #(= :local (:tag (val %))) (:lctx (goal ps gid))))))
        yss (keep (fn [sz] (let [v (first (args sz))] (when (= "CljM.lchain" (head-name v)) (first (args v)))))
                  (sort-by str (sizes-in fuel)))]
    (when-let [[ps hids] (reduce (fn [[ps hids] ys]
                                   (let [ps (basic/have-tac ps "hlen" (nat-le (len ys) (e/fvar n)))
                                         [tg mg] (:goals ps)
                                         hid (key (last (sort-by key (filter #(= :local (:tag (val %))) (:lctx (goal ps mg))))))]
                                     (if-let [ps (fuel-fact ops ps tg fuel)]
                                       [(assoc ps :goals [mg]) (conj hids hid)]
                                       (reduced nil))))
                                 [(assoc ps :goals [gid]) []] yss)]
      [(basic/clear ps hn) (conj (vec (reverse hids)) n)])))

(defn- eqF-step
  "gid with its `CljM.eqF (x + k) mode a b`, k a numeral, stepped by the lemma of its shape
   (`eqF-steps`, each proved by rfl once for every n) to what it computes at x + (k - 1), or
   nil. Not simp: its unfolding of eqF to the definition's `dite` leaves the kernel comparing
   that with the eqF by evaluating both whole comparisons (writ-c7d.155)."
  [ps gid congr m]
  (let [[fuel mode a b] (args m)
        a (proj-reduce a) b (proj-reduce b)
        md (nat-val mode)
        ha (head-name a) hb (head-name b)
        [lem fields] (or (get eqF-steps [md ha nil]) (get eqF-steps [md nil hb])
                         (when (and (= 0 md) (= "CljM.V.vkw" ha)) ["CljM.eqF_kw" [:a0 :b :n]]))]
    (when lem
      (let [[x k] (take-last 2 (args fuel))
            n (nat-add x (nat-lit (dec (nat-val k))))
            field (fn [f] (case f :a a :b b :n n
                            (let [[w i] [(subs (name f) 0 1) (Long/parseLong (subs (name f) 1))]]
                              (nth (args (if (= "a" w) a b)) i))))
            pf (apply e/app* (const lem) (if (some #{:n} fields) (map field fields) (cons n (map field fields))))
            st (tc/attach-lctx (tc/mk-tc-state (:env ps)) (:lctx (goal ps gid)))
            m2 (last (args (tc/infer-type-only st pf)))]
        (congr ps m2 pf)))))

(defn- eqF-view
  "What by-eqF reads of gid's term t, `CljM.eqF fuel mode a b` or a bind of one: those, with a
   and b read through items/hd/ev as the constructors they are (`proj-reduce`); wrap, the
   goal's term with the eqF replaced; and congr, gid closed by the term with the eqF as m2
   given pf : eqF = m2 (`CljM.ans_congr`)."
  [{:keys [by]} gid {:keys [P mk] :as v} t]
  (let [bind? (= "Option.bind" (head-name t))
        [α _ m f] (if bind? (args t) [bool-ty nil t nil])
        m (beta m)
        [fuel mode a b] (args m)
        eqF? (= 4 (count (args m)))
        a (if eqF? (proj-reduce a) a) b (if eqF? (proj-reduce b) b)
        m (if eqF? (e/app* (e/get-app-fn m) fuel mode a b) m)
        wrap (fn [x] (if bind? (e/app* (e/get-app-fn t) α (:β v) x f) x))]
    {:bind? bind? :α α :m m :f f :fuel fuel :mode mode :a a :b b :wrap wrap
     :congr (fn [ps m2 pf]
              (let [t2 (wrap m2)
                    ob (option α)]
                (by ps gid "CljM.ans_congr"
                    [(:ty v) P t t2
                     (e/app* (const "congrArg" [one one]) ob (:ty v) m m2 (e/lam "z" ob (wrap (e/bvar 0)) :default) pf)]
                    [(mk t2)])))}))

(defn- eqF-chain-answer
  "[m2 pf]: the answer of `=` of chain ys and zs, true of a chain and itself
   (`CljM.eqF_chain_refl`), and of a chain with one element set and the chain the element at
   that index's (`CljM.eqF_chain_set`); h1, h2, hv the goals of the facts each asks."
  [{:keys [set? ys zs fuel mode h1 h2 hv]}]
  (if set?
    (let [[_ _ k w] (args ys)
          at (e/app* (const "CljM.eqF") (nat-lit 1) mode w (e/app* (const "List.getD" [lvl/zero]) V zs k vnil))]
      [(e/app* (const "ite" [one]) (option bool-ty) (nat-lt k (len zs)) (e/app* (const "Nat.decLt") k (len zs))
               at (e/app* (const "Option.some" [lvl/zero]) bool-ty btrue))
       (e/app* (const "CljM.eqF_chain_set") zs k w fuel (e/mvar h1) (e/mvar hv) (e/mvar h2))])
    [(e/app* (const "Option.some" [lvl/zero]) bool-ty btrue)
     (e/app* (const "CljM.eqF_chain_refl") ys fuel (e/mvar h1) (e/mvar h2))]))

(defn- eqF-chain
  "gid by `=` of a chain of values at fuel above its length: its answer when the other chain is
   it or it with one element set (`eqF-chain-answer`), else only that it answers
   (`CljM.eqF_chain_some`), the bind followed at any answer (`CljM.ans_bind_some`). Every
   element `CljM.eqTotV`: no double, whose `=` on a NaN makes no claim. nil otherwise."
  [{:keys [attempt prove run] :as ops} ps gid {:keys [v q]}]
  (let [{:keys [β P mk kind]} v
        {:keys [bind? α m f fuel mode a b congr]} q
        ys (first (args a))
        zs (when (= "CljM.lchain" (head-name b)) (first (args b)))
        set? (and zs (= "List.set" (head-name ys)) (= zs (second (args ys))))
        xs (if set? zs ys)
        [ps h1] (new-goal ps gid (eqb (e/app* (const "List.all" [lvl/zero]) V xs (const "CljM.eqTotV")) btrue))
        [ps h2] (new-goal ps gid (nat-lt (len xs) fuel))
        [ps hv] (if set? (new-goal ps gid (eqb (e/app (const "CljM.eqTotV") (last (args ys))) btrue)) [ps nil])]
    (when-let [ps (when-let [ps (fuel-fact ops ps h2 fuel)] (attempt #(cond-> (prove ps h1) hv (prove hv))))]
      (cond
        (or set? (= ys zs)) (let [[m2 pf] (eqF-chain-answer {:set? set? :ys ys :zs zs :fuel fuel :mode mode :h1 h1 :h2 h2 :hv hv})] (congr ps m2 pf))
        (not bind?) (when (= :some kind) (close ps gid (e/app* (const "CljM.eqF_chain_some") ys b fuel (e/mvar h1) (e/mvar h2))))
        :else (let [some-pf (e/app* (const "CljM.eqF_chain_some") ys b fuel (e/mvar h1) (e/mvar h2))
                    [ps k] (new-goal ps gid (e/forall' "q" α (mk (e/app f (e/bvar 0))) :default))
                    ps (close ps gid (e/app* (const "CljM.ans_bind_some") α β P m f some-pf (e/mvar k)))
                    [ps [g]] (run ps k '(intro q))]
                (prove ps g))))))

(defn- eqF-at-bound
  "gid at a fuel F known to be at least a numeral K (`fuel-bound`): argued at n + K for a local
   n with n + K = F (`CljM.ans_fuel`), which the step lemmas then take a step at a time
   (`eqF-step`). nil when no such K is shown."
  [{:keys [run prove with-fuel-locals] :as ops} ps gid {:keys [v q]}]
  (let [{:keys [P mk]} v
        {:keys [m fuel mode a b wrap]} q
        [n _] (fuel-bound fuel)]
    (when (pos? n)
      (let [K (nat-lit n)
            [ps hk] (new-goal ps gid (nat-le K fuel))]
        (when-let [ps (fuel-fact ops ps hk fuel)]
          (let [at (fn [N] (wrap (e/app* (e/get-app-fn m) N mode a b)))
                Q (e/lam "N" nat (e/app P (at (e/bvar 0))) :default)
                [ps g] (new-goal ps gid (e/forall' "n" nat
                                                   (e/forall' "hn" (e/app* (const "Eq" [one]) nat (nat-add (e/bvar 0) K) fuel)
                                                              (mk (at (nat-add (e/bvar 1) K))) :default)
                                                   :default))
                ps (close ps gid (e/app* (const "CljM.ans_fuel") Q fuel K (e/mvar hk) (e/mvar g)))
                [ps [g]] (run ps g '(intro n hn))]
            (when-let [[ps flocs] (fuel-lengths ops ps g fuel)]
              (with-fuel-locals flocs #(prove ps (first (:goals ps)))))))))))

(defn by-eqF
  "gid, `P (Option.bind (CljM.eqF fuel mode a b) f) = true` (or of the eqF alone) with a fuel
   that is no numeral (an `=` of two states, its fuel their sizes): a chain's `=` by
   `eqF-chain`, a fuel by-eqF stepped by `eqF-step`, any other at a numeral below its fuel
   (`eqF-at-bound`); a keyword against a value no constructor by `CljM.eqF_kw`. nil otherwise."
  [ops ps gid {:keys [v t]}]
  (let [{:keys [m fuel mode a b wrap congr] :as q} (eqF-view ops gid v t)]
    (cond
      (not (identical? m (toNat-ofNat m)))
      ((:reduce-to ops) ps gid ((:mk v) (wrap (toNat-ofNat m))))
      (and fuel (some-> (nat-val fuel) pos?) (= 0 (nat-val mode)) (= "CljM.V.vkw" (head-name a))
           (not (e/has-loose-bvars? m)) (not (.startsWith (str (head-name b)) "CljM.V.")))
      (let [s (first (args a))]
        (congr ps (e/app* (const "Option.some" [lvl/zero]) bool-ty (e/app* (const "CljM.kwEqB") s b))
               (e/app* (const "CljM.eqF_kw") s b (nat-lit (dec (nat-val fuel))))))
      (or (nil? fuel) (some? (nat-val fuel)) (e/has-loose-bvars? m)) nil
      (and (= 0 (nat-val mode)) (= "CljM.lchain" (head-name a))) (eqF-chain ops ps gid {:v v :q q})
      (fuel-stepped? fuel) (when (own-fuel? fuel) (eqF-step ps gid congr m))
      :else (eqF-at-bound ops ps gid {:v v :q q}))))
