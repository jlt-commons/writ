(ns writ.lean.clj-model.data-ind
  "Structural induction proofs over recursive `data` values (writ-3pl.5.1.17).

   UNTRUSTED proof producer: every declaration and final theorem is checked by `writ.kernel`
   on Lean's standard axioms only. Tactics and expression utilities live in
   `writ.lean.clj-model.data-ind-tactics`."
  (:require [clojure.string :as str]
            [writ.lean.attrs :as attrs]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.state :as state]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.data-ind-tactics :as t
             :refer [nm present? const-str short-name strip-foralls eq-sides fix-app? walk-expr]]
            [writ.lean.clj-model.proof :as proof]))

;; ── Inspecting recursive data type `D` and its encoder `wenc` ───────────────────────────

(def ^:private discrete-types #{"Int" "Nat" "Bool" "String"})

(defn- ctor-field-types [env ctor]
  (let [ci (env/lookup env ctor)]
    (loop [ty (:type ci) acc []]
      (if (e/forall? ty)
        (recur (e/forall-body ty) (conj acc (e/forall-type ty)))
        acc))))

(defn- parse-ctor [env D-str ctor]
  (let [ftys (ctor-field-types env ctor)
        fields (mapv (fn [i ty]
                       (let [s (const-str ty)]
                         {:idx i :ty (when s (symbol s)) :rec? (= s D-str)
                          :discrete? (boolean (or (= s D-str) (discrete-types s)))}))
                     (range) ftys)]
    (when (every? :ty fields)
      {:ctor (str ctor) :short (short-name (str ctor)) :fields fields})))

(defn- data-ctors-info [env D wenc]
  (when-let [ci (env/lookup env (nm D))]
    (let [ctors (:ctors ci)]
      (when (seq ctors)
        (let [parsed (mapv #(parse-ctor env (str D) %) ctors)]
          (when (and (every? some? parsed)
                     (every? #(env/lookup env (nm (str wenc ".eq_" %))) (range 1 (inc (count ctors)))))
            parsed))))))

;; ── Per-arity and per-data-type foundation lemmas ───────────────────────────────────────

(defn- ensure-fix-step! [k]
  (let [thm (str "CljM.fix" k ".step")]
    (when-not (present? thm)
      (config/off-the-clock
       #(binding [a/*verbose* false]
          (let [xs (mapv #(symbol (str "x" %)) (range 1 (inc k)))
                selft (list* '=> 'Nat (concat (repeat k 'CljM.V) ['(Option CljM.V)]))
                params (vec (concat ['F :- (list '=> selft selft) 'fuel :- 'Nat 'h :- '(< 0 fuel) 't :- 'Nat]
                                    (mapcat (fn [x] [x :- 'CljM.V]) xs)))
                fix-sym (symbol (str "CljM.fix" k))
                stmt (list '= '(Option CljM.V)
                           (list* fix-sym 'F 'fuel 't xs)
                           (list* 'F (list fix-sym 'F '(- fuel 1)) 't xs))]
            (a/prove-theorem (symbol thm) params stmt
                             ['(cases fuel) '(omega) (list 'rw [(symbol (str "CljM.fix" k ".eq_2"))]) '(simp)])))))
    thm))

(defn- vvec-form [& xs]
  (list 'CljM.V.vvec (reduce (fn [acc x] (list 'CljM.V.vcons x acc)) 'CljM.V.vnil (reverse xs))))

(defn- nest-add1 [k]
  (reduce (fn [acc _] (list '+ acc 1)) 'n (range k)))

(defn- tvec-proof [k hs]
  (let [peel-n (vec (mapcat (fn [_] ['(cases n) '(omega) '(rename_i n)]) (range (+ k 3))))
        peeled (nest-add1 (+ k 3))]
    (vec (concat peel-n
                 (mapcat (fn [i h]
                           (let [heq (symbol (str "_heq_" i))]
                             [(list 'have heq (list '= 'Nat (list '- peeled (+ 3 i)) (nest-add1 (- k i))))
                              '(omega)
                              (list 'rw [heq] 'at h)]))
                         (range) hs)
                 ['(rw [CljM.eqF_vec0]) '(simp [CljM.seqKind CljM.items])
                  '(rw [CljM.eqF_cons0]) '(rw [CljM.eqF_kw0]) '(simp)]
                 (mapcat (fn [h] ['(try (rw [CljM.eqF_cons0])) (list 'try (list 'rw [h])) '(try (simp))]) hs)
                 ['(try (rw [CljM.eqF_nil0])) '(try (rfl))]))))

(def ^:private eqf-scalar-lemmas
  [['CljM.eqF_cons0 '[n :- Nat, h1 :- CljM.V, t1 :- CljM.V, h2 :- CljM.V, t2 :- CljM.V]
    '(= (Option Bool) (CljM.eqF (+ n 1) 0 (CljM.V.vcons h1 t1) (CljM.V.vcons h2 t2))
        (Option.bind (CljM.eqF n 0 h1 h2) (fn [q :- Bool] (if q (CljM.eqF n 0 t1 t2) (Option.some false)))))
    '[(rfl)]]
   ['CljM.eqF_nil0 '[n :- Nat] '(= (Option Bool) (CljM.eqF (+ n 1) 0 CljM.V.vnil CljM.V.vnil) (Option.some true)) '[(rfl)]]
   ['CljM.eqF_kw0_raw '[n :- Nat, s :- String] '(= (Option Bool) (CljM.eqF (+ n 1) 0 (CljM.V.vkw s) (CljM.V.vkw s)) (Option.some (== s s))) '[(rfl)]]
   ['CljM.eqF_kw0 '[n :- Nat, s :- String] '(= (Option Bool) (CljM.eqF (+ n 1) 0 (CljM.V.vkw s) (CljM.V.vkw s)) (Option.some true)) '[(rw [CljM.eqF_kw0_raw]) (simp [beq_self_eq_true])]]
   ['CljM.eqF_str0_raw '[n :- Nat, s :- String] '(= (Option Bool) (CljM.eqF (+ n 1) 0 (CljM.V.vstr s) (CljM.V.vstr s)) (Option.some (== s s))) '[(rfl)]]
   ['CljM.eqF_str0 '[n :- Nat, s :- String] '(= (Option Bool) (CljM.eqF (+ n 1) 0 (CljM.V.vstr s) (CljM.V.vstr s)) (Option.some true)) '[(rw [CljM.eqF_str0_raw]) (simp [beq_self_eq_true])]]
   ['CljM.eqF_bool0 '[n :- Nat, b :- Bool] '(= (Option Bool) (CljM.eqF (+ n 1) 0 (CljM.V.vbool b) (CljM.V.vbool b)) (Option.some true)) '[(cases b) (all_goals (rfl))]]
   ['CljM.eqF_sym0_raw '[n :- Nat, s :- String] '(= (Option Bool) (CljM.eqF (+ n 1) 0 (CljM.V.vsym s) (CljM.V.vsym s)) (Option.some (== s s))) '[(rfl)]]
   ['CljM.eqF_sym0 '[n :- Nat, s :- String] '(= (Option Bool) (CljM.eqF (+ n 1) 0 (CljM.V.vsym s) (CljM.V.vsym s)) (Option.some true)) '[(rw [CljM.eqF_sym0_raw]) (simp [beq_self_eq_true])]]
   ['CljM.eqF_long0_refl '[n :- Nat, i :- Int] '(= (Option Bool) (CljM.eqF (+ n 1) 0 (CljM.V.vlong i) (CljM.V.vlong i)) (Option.some true)) '[(simp [CljM.eqF_long0 CljM.eqLong])]]
   ['CljM.eqF_kw_ge '[n :- Nat, h :- (<= 1 n), s :- String] '(= (Option Bool) (CljM.eqF n 0 (CljM.V.vkw s) (CljM.V.vkw s)) (Option.some true)) '[(cases n) (omega) (exact (CljM.eqF_kw0 _ s))]]
   ['CljM.eqF_str_ge '[n :- Nat, h :- (<= 1 n), s :- String] '(= (Option Bool) (CljM.eqF n 0 (CljM.V.vstr s) (CljM.V.vstr s)) (Option.some true)) '[(cases n) (omega) (exact (CljM.eqF_str0 _ s))]]
   ['CljM.eqF_bool_ge '[n :- Nat, h :- (<= 1 n), b :- Bool] '(= (Option Bool) (CljM.eqF n 0 (CljM.V.vbool b) (CljM.V.vbool b)) (Option.some true)) '[(cases n) (omega) (exact (CljM.eqF_bool0 _ b))]]
   ['CljM.eqF_sym_ge '[n :- Nat, h :- (<= 1 n), s :- String] '(= (Option Bool) (CljM.eqF n 0 (CljM.V.vsym s) (CljM.V.vsym s)) (Option.some true)) '[(cases n) (omega) (exact (CljM.eqF_sym0 _ s))]]
   ['CljM.eqF_long_ge '[n :- Nat, h :- (<= 1 n), i :- Int] '(= (Option Bool) (CljM.eqF n 0 (CljM.V.vlong i) (CljM.V.vlong i)) (Option.some true)) '[(cases n) (omega) (exact (CljM.eqF_long0_refl _ i))]]])

(defn- eqf-tvec-lemmas []
  (for [k (range 4)
        :let [vs (mapv #(nth '[a b c] %) (range k))
              hs (mapv #(nth '[ha hb hc] %) (range k))
              params (vec (concat ['n :- 'Nat 'hn :- (list '<= (+ k 3) 'n) 'tag :- 'String]
                                  (mapcat (fn [v] [v :- 'CljM.V]) vs)
                                  (mapcat (fn [i v h]
                                            [h :- (list '= '(Option Bool) (list 'CljM.eqF (list '- 'n (+ 3 i)) 0 v v) '(Option.some true))])
                                          (range) vs hs)))
              vv (apply vvec-form '(CljM.V.vkw tag) vs)]]
    [(symbol (str "CljM.eqF_tvec" k)) params
     (list '= '(Option Bool) (list 'CljM.eqF 'n 0 vv vv) '(Option.some true))
     (tvec-proof k hs)]))

(defn- prove-safe! [nme params stmt tacs]
  (when-not (present? (str nme))
    (try (a/prove-theorem nme params stmt tacs)
         (catch Throwable th
           (when (config/budget-error? th) (throw th))
           nil))))

(defn- ensure-eqF-steps! []
  (config/off-the-clock
   #(binding [a/*verbose* false]
      (doseq [[nme params stmt tacs] (concat eqf-scalar-lemmas (eqf-tvec-lemmas))]
        (prove-safe! nme params stmt tacs)))))

(def ^:private enc->vctor
  {"CljM.encInt" "CljM.V.vlong" "CljM.encBool" "CljM.V.vbool"
   "CljM.encString" "CljM.V.vstr" "CljM.encKw" "CljM.V.vkw" "CljM.encSym" "CljM.V.vsym"})

(defn- expand-scalar-encs [x]
  (case (e/tag x)
    :app (let [[h args] (e/get-app-fn-args x) hn (const-str h)]
           (cond
             (and (= 1 (count args)) (contains? enc->vctor hn))
             (e/app (e/const' (nm (get enc->vctor hn)) []) (expand-scalar-encs (first args)))
             (and (= 1 (count args)) (= "CljM.encNat" hn))
             (e/app (e/const' (nm "CljM.V.vlong") [])
                    (e/app (e/const' (nm "Int.ofNat") []) (expand-scalar-encs (first args))))
             :else (e/app (expand-scalar-encs (e/app-fn x)) (expand-scalar-encs (e/app-arg x)))))
    :lam (e/lam (e/lam-name x) (expand-scalar-encs (e/lam-type x)) (expand-scalar-encs (e/lam-body x)) (e/lam-info x))
    x))

(def ^:private scalar-eqf-ge
  {"CljM.V.vlong" 'CljM.eqF_long_ge "CljM.V.vkw" 'CljM.eqF_kw_ge
   "CljM.V.vstr" 'CljM.eqF_str_ge "CljM.V.vbool" 'CljM.eqF_bool_ge "CljM.V.vsym" 'CljM.eqF_sym_ge})

(defn- vvec-field-heads [eqn-type]
  (let [[_ body] (strip-foralls eqn-type)]
    (when-let [[_ rhs] (eq-sides body)]
      (let [[h args] (e/get-app-fn-args (expand-scalar-encs rhs))]
        (when (and (= "CljM.V.vvec" (const-str h)) (= 1 (count args)))
          (loop [c (first args) acc []]
            (let [[ch cargs] (e/get-app-fn-args c)]
              (cond
                (and (= "CljM.V.vcons" (const-str ch)) (= 2 (count cargs)))
                (recur (second cargs) (conj acc (const-str (e/get-app-fn (first cargs)))))
                (= "CljM.V.vnil" (const-str ch)) (when (seq acc) (vec (rest acc)))
                :else nil))))))))

(defn- ctor-eqf-tactics [wenc idx fheads]
  (let [eq-i (symbol (str wenc ".eq_" (inc idx)))
        tvec-k (symbol (str "CljM.eqF_tvec" (count fheads)))
        s (symbol proof/simp-set)
        field-tacs (mapcat (fn [fh]
                             (if (= fh wenc)
                               ['(clj_model_rw_eqf_ih) '(rfl)]
                               [(list 'apply (get scalar-eqf-ge fh)) '(omega)]))
                           fheads)]
    (vec (concat [(list 'rw [eq-i]) (list 'rw [eq-i] 'at 'hn)
                  (list 'simp (into [s 'CljM.size] t/scalar-enc-syms) 'at 'hn)
                  (list 'try (list 'simp 'only t/scalar-enc-syms))
                  (list 'apply tvec-k) '(omega)]
                 field-tacs))))

(defn- add-eq-self-v-ctor! [D wenc idx {:keys [ctor short]}]
  (let [vthm (str D ".eq_self_v_" short)
        self-nm (str D ".eq_self")]
    (if (present? vthm)
      vthm
      (when-let [eci (env/lookup (a/env) (nm (str wenc ".eq_" (inc idx))))]
        (try
          (let [[bs ebody] (strip-foralls (:type eci))
                erhs' (expand-scalar-encs (second (eq-sides ebody)))
                n (count bs)
                ctor-app (apply e/app* (e/const' (nm ctor) []) (mapv #(e/bvar (- n 1 %)) (range n)))
                opt-v (e/app (e/const' (nm "Option") [lvl/zero]) (e/const' (nm "CljM.V") []))
                lhs (e/app* (e/const' (nm "CljM.eq") []) erhs' erhs')
                rhs (e/app* (e/const' (nm "Option.some") [lvl/zero]) (e/const' (nm "CljM.V") [])
                            (e/app (e/const' (nm "CljM.V.vbool") []) (e/const' (nm "Bool.true") [])))
                stmt (reduce (fn [b [bn bt]] (e/forall' bn bt b :default))
                             (e/app* (e/const' (nm "Eq") [(lvl/succ lvl/zero)]) opt-v lhs rhs) (rseq bs))
                pf (reduce (fn [b [bn bt]] (e/lam bn bt b :default))
                           (e/app (e/const' (nm self-nm) []) ctor-app) (rseq bs))]
            (swap! state/lean-env env/check-constant (env/mk-thm (nm vthm) [] stmt pf))
            (swap! state/lean-env attrs/add-to-simp-set proof/simp-set [vthm])
            vthm)
          (catch Throwable th (when (config/budget-error? th) (throw th)) nil))))))

(defn- prove-data-eq-self! [D wenc ctors]
  (let [eqf-nm (str D ".eqF_refl") self-nm (str D ".eq_self")
        ctor-heads (mapv (fn [idx] (some-> (env/lookup (a/env) (nm (str wenc ".eq_" (inc idx)))) :type vvec-field-heads))
                         (range (count ctors)))]
    (when (every? (fn [chs] (and chs (every? (fn [fh] (or (= fh wenc) (contains? scalar-eqf-ge fh))) chs))) ctor-heads)
      (binding [a/*verbose* false]
        (prove-safe! (symbol eqf-nm)
                     ['x :- D 'n :- 'Nat 'hn :- (list '< (list 'CljM.size (list (symbol wenc) 'x)) 'n)]
                     (list '= '(Option Bool) (list 'CljM.eqF 'n 0 (list (symbol wenc) 'x) (list (symbol wenc) 'x)) '(Option.some true))
                     (into ['(induction x generalizing n)]
                           (mapcat (fn [i chs] (ctor-eqf-tactics wenc i chs)) (range) ctor-heads)))
        (when (present? eqf-nm)
          (let [sz (list 'CljM.size (list (symbol wenc) 'x))
                fl (list '+ 4 (list '* 2 (list '+ sz sz)))]
            (prove-safe! (symbol self-nm) ['x :- D]
                         (list '= '(Option CljM.V) (list 'CljM.eq (list (symbol wenc) 'x) (list (symbol wenc) 'x))
                               '(Option.some (CljM.V.vbool true)))
                         [(list 'simp ['CljM.eq 'CljM.fuel]) (list 'have 'hlt (list '< sz fl))
                          '(omega) (list 'have 'h ':= (list (symbol eqf-nm) 'x fl 'hlt)) '(simp [h Option.bind])])
            (when (present? self-nm)
              (swap! state/lean-env attrs/add-to-simp-set proof/simp-set [self-nm])
              (doseq [[i c] (map-indexed vector ctors)] (add-eq-self-v-ctor! D wenc i c)))))))))

(defn- ensure-data-eq-self! [D wenc ctors]
  (when (and (not (present? (str D ".eq_self")))
             (every? #(and (<= (count (:fields %)) 3) (every? :discrete? (:fields %))) ctors))
    (config/off-the-clock
     #(do (ensure-eqF-steps!)
          (prove-data-eq-self! D wenc ctors)))))

(def ^:private seq-lemma-defs
  [['CljM.isNil_appendC_snoc '[xs :- CljM.V, x :- CljM.V]
    '(= Bool (CljM.isNil (CljM.appendC xs (CljM.V.vcons x CljM.V.vnil))) false)
    '[(induction xs) (all_goals (simp [CljM.appendC CljM.isNil]))] true]
   ['CljM.lastC_appendC_snoc '[xs :- CljM.V, x :- CljM.V]
    '(= CljM.V (CljM.lastC (CljM.appendC xs (CljM.V.vcons x CljM.V.vnil))) x)
    '[(induction xs) (all_goals (try (simp [CljM.appendC CljM.lastC])))
      (all_goals (try (rw [CljM.isNil_appendC_snoc]))) (all_goals (try (simp_all [CljM.isNil])))] true]
   ['CljM.conjC_vvec_ex '[a :- CljM.V, cs :- CljM.V]
    '(Exists (fn [r :- CljM.V] (= (Option CljM.V) (CljM.conjC (CljM.V.vvec a) cs) (Option.some (CljM.V.vvec r)))))
    '[(induction cs generalizing a) (all_goals (simp [CljM.conjC CljM.conj1]))
      (all_goals (try (clj_model_intro_exists)))
      (all_goals (try (rename_i h t ih_h ih_t)))
      (all_goals (try (exact (ih_t (CljM.appendC a (CljM.V.vcons h CljM.V.vnil))))))] false]])

(defn- ensure-seq-lemmas! []
  (config/off-the-clock
   #(binding [a/*verbose* false]
      (doseq [[nme params stmt tacs simp?] seq-lemma-defs]
        (prove-safe! nme params stmt tacs)
        (when (and simp? (present? (str nme)))
          (swap! state/lean-env attrs/add-to-simp-set proof/simp-set [(str nme)]))))))

(defn- add-fold-ctor! [D wenc idx {:keys [short]}]
  (let [thm (str D ".fold_" short)]
    (if (present? thm)
      thm
      (when-let [eqn (env/lookup (a/env) (nm (str wenc ".eq_" (inc idx))))]
        (try
          (let [[bs body] (strip-foralls (:type eqn))
                [lhs rhs] (eq-sides body)
                eq-h (first (e/get-app-fn-args body))
                eq-ty (nth (second (e/get-app-fn-args body)) 0)
                stmt (reduce (fn [b [bn bt]] (e/forall' bn bt b :default))
                             (e/app* eq-h eq-ty (expand-scalar-encs rhs) lhs) (rseq bs))
                pf (reduce (fn [b [bn bt]] (e/lam bn bt b :default))
                           (e/app* (e/const' (nm "Eq.refl") [(first (e/const-levels eq-h))]) eq-ty lhs) (rseq bs))]
            (swap! state/lean-env env/check-constant (env/mk-thm (nm thm) [] stmt pf))
            thm)
          (catch Throwable th (when (config/budget-error? th) (throw th)) nil))))))

(defn- ensure-fold-lemmas! [D wenc ctors]
  (config/off-the-clock
   #(vec (keep-indexed (fn [i c] (add-fold-ctor! D wenc i c)) ctors))))

;; ── Callee inspection, fuel-independence, unfolding, return-shape ───────────────────────

(defn- callee-fix-info [env cname]
  (when-let [ci (env/lookup env (nm cname))]
    (when (env/def? ci)
      (loop [x (:value ci) n 0]
        (if (e/lam? x)
          (recur (e/lam-body x) (inc n))
          (when-let [fc (fix-app? x)]
            (when (and (= n (:k fc)) (const-str (:F fc)))
              {:name cname :k n :F (const-str (:F fc))})))))))

(defn- non-rec-helpers [env model-name]
  (vec (remove #(or (callee-fix-info env %) (str/ends-with? % ".F") (str/ends-with? % ".TF"))
               (proof/user-model-defs env model-name))))

(defn- peel-n-lams [x n]
  (loop [cur x i 0 ids []]
    (if (and (< i n) (e/lam? cur))
      (let [id (+ 9000000 i)]
        (recur (e/instantiate1 (e/lam-body cur) (e/fvar id)) (inc i) (conj ids id)))
      [ids cur])))

(defn- bind-some-inner [t]
  (let [[h args] (e/get-app-fn-args t)]
    (when (and (= "Option.bind" (const-str h)) (= 4 (count args)) (e/lam? (nth args 3)))
      (let [src (nth args 2)
            [sh sargs] (e/get-app-fn-args src)
            inner (when (and (= "Option.some" (const-str sh)) (= 2 (count sargs))) (nth sargs 1))]
        {:src src :inner inner :cont (nth args 3)}))))

(defn- callee-arg-encoders [env model-name cname {:keys [k codecs]}]
  (let [found (volatile! nil)
        next-id (atom 9100000)
        enc-of (fn [arg m] (when (e/fvar? arg) (get m (e/fvar-id arg))))
        record! (fn [args m]
                  (let [encs (mapv #(enc-of % m) args)]
                    (when (some some? encs)
                      (vswap! found #(if % (mapv (fn [a b] (or a b)) % encs) encs)))))]
    (when-let [v (:value (env/lookup env (nm model-name)))]
      (let [[ids body] (peel-n-lams v (count codecs))
            id->enc (zipmap ids (map :enc codecs))]
        (letfn [(walk [cur m]
                  (case (e/tag cur)
                    :let (let [val (e/let-value cur) id (swap! next-id inc) enc (enc-of val m)]
                           (walk val m)
                           (walk (e/instantiate1 (e/let-body cur) (e/fvar id)) (cond-> m enc (assoc id enc))))
                    :app (if-let [{:keys [src inner cont]} (bind-some-inner cur)]
                           (let [id (swap! next-id inc) enc (when inner (enc-of inner m))]
                             (walk src m)
                             (walk (e/instantiate1 (e/lam-body cont) (e/fvar id)) (cond-> m enc (assoc id enc))))
                           (let [[h args] (e/get-app-fn-args cur)]
                             (when (and (= cname (const-str h)) (= k (count args))) (record! args m))
                             (walk (e/app-fn cur) m) (walk (e/app-arg cur) m)))
                    :lam (walk (e/lam-body cur) m)
                    nil))]
          (walk body id->enc))))
    (or @found (vec (repeat k nil)))))

(defn- ensure-fuel-indep! [{:keys [D wenc callee pos]}]
  (let [{:keys [name k F]} callee
        thm (str name ".fuel_indep_" (short-name D))]
    (if (present? thm)
      thm
      (let [xs (mapv #(symbol (str "x" %)) (range k))
            args (assoc xs pos (list (symbol wenc) 'e))
            params (vec (concat (mapcat (fn [i x] (if (= i pos) ['e :- D] [x :- 'CljM.V])) (range k) xs)
                                ['f1 :- 'Nat 'f2 :- 'Nat
                                 'h1 :- (list '< (list 'CljM.weight (list (symbol wenc) 'e)) 'f1)
                                 'h2 :- (list '< (list 'CljM.weight (list (symbol wenc) 'e)) 'f2)]))
            fix-sym (symbol (str "CljM.fix" k))
            fix-eq2 (symbol (str "CljM.fix" k ".eq_2"))
            F-sym (symbol F)
            stmt (list '= '(Option CljM.V) (list* fix-sym F-sym 'f1 0 args) (list* fix-sym F-sym 'f2 0 args))
            s (symbol proof/simp-set)
            tacs ['(induction e generalizing f1 f2)
                  '(try (all_goals (cases f1))) '(try (all_goals (try (omega))))
                  '(try (all_goals (cases f2))) '(try (all_goals (try (omega))))
                  (list 'try (list 'all_goals (list 'rw [fix-eq2 fix-eq2])))
                  (list 'try (list 'all_goals (list 'simp [F-sym s])))
                  (list 'try (list 'all_goals (list 'try (list 'simp [s] 'at 'h1 'h2))))
                  '(try (all_goals (try (clj_model_rw_fuel_ih))))
                  '(try (all_goals (try (rfl))))]]
        (binding [a/*verbose* false] (prove-safe! (symbol thm) params stmt tacs))
        (when (present? thm) thm)))))

(defn- prove-unfold-ctor! [{:keys [D wenc callee pos fuel-thm]} {:keys [ctor short fields]}]
  (let [{:keys [name k F]} callee
        thm (str name ".unfold_" (short-name D) "_" short)]
    (if (present? thm)
      thm
      (let [c-sym (symbol name) F-sym (symbol F) wenc-sym (symbol wenc)
            step-sym (symbol (ensure-fix-step! k)) s (symbol proof/simp-set)
            ys (mapv #(symbol (str "y" %)) (range k))
            xs (mapv #(symbol (str "x" %)) (range k))
            self-lam (list 'fn (into '[_ :- Nat] (mapcat (fn [y] [y :- 'CljM.V]) ys)) (list* c-sym ys))
            fvars (mapv #(symbol (str "f" (:idx %))) fields)
            ctor-app (if (seq fvars) (list* (symbol ctor) fvars) (symbol ctor))
            args (assoc xs pos (list wenc-sym ctor-app))
            params (vec (concat (mapcat (fn [v f] [v :- (:ty f)]) fvars fields)
                                (mapcat (fn [i x] (when (not= i pos) [x :- 'CljM.V])) (range k) xs)))
            ih-haves (mapv (fn [rv] (list 'have (symbol (str "ih_" rv)) ':=
                                          (list* (symbol fuel-thm) (map-indexed #(if (= %1 pos) rv %2) xs))))
                           (keep (fn [[v f]] (when (:rec? f) v)) (map vector fvars fields)))
            tacs (vec (concat ih-haves
                              [(list 'try (list 'simp 'only [c-sym])) (list 'try (list 'rw [step-sym]))
                               (list 'try (list 'all_goals (list 'try (list 'simp [F-sym s]))))
                               '(try (all_goals (try (omega))))
                               '(try (all_goals (try (clj_model_rw_fuel_ih))))
                               '(try (all_goals (try (rfl))))]))]
        (binding [a/*verbose* false]
          (prove-safe! (symbol thm) params (list '= '(Option CljM.V) (list* c-sym args) (list* F-sym self-lam 0 args)) tacs))
        (when (present? thm) thm)))))

(defn- ensure-unfold-lemmas! [ctx]
  (vec (keep #(prove-unfold-ctor! ctx %) (:ctors ctx))))

(defn- swap-expr [pat rep x]
  (if (= x pat)
    rep
    (case (e/tag x)
      :app (e/app (swap-expr pat rep (e/app-fn x)) (swap-expr pat rep (e/app-arg x)))
      :lam (e/lam (e/lam-name x) (swap-expr pat rep (e/lam-type x)) (swap-expr pat rep (e/lam-body x)) (e/lam-info x))
      x)))

(defn- add-unfold-v-ctor! [{:keys [D wenc]} idx {:keys [short]} uthm]
  (let [suffix (str ".unfold_" (short-name D) "_" short)
        vthm (str (subs uthm 0 (- (count uthm) (count suffix))) ".unfold_v_" (short-name D) "_" short)]
    (if (present? vthm)
      vthm
      (when-let [uci (env/lookup (a/env) (nm uthm))]
        (when-let [eci (env/lookup (a/env) (nm (str wenc ".eq_" (inc idx))))]
          (try
            (let [[ebs ebody] (strip-foralls (:type eci))
                  [elhs erhs] (eq-sides ebody)
                  [ubs ubody] (strip-foralls (:type uci))
                  extra (- (count ubs) (count ebs))
                  pat (e/lift elhs 0 extra)
                  rep (e/lift (expand-scalar-encs erhs) 0 extra)
                  [ulhs urhs] (eq-sides ubody)
                  [eq-h eq-args] (e/get-app-fn-args ubody)
                  stmt (reduce (fn [b [bn bt]] (e/forall' bn bt b :default))
                               (e/app* eq-h (nth eq-args 0) (swap-expr pat rep ulhs) (swap-expr pat rep urhs)) (rseq ubs))
                  pf (reduce (fn [b [bn bt]] (e/lam bn bt b :default))
                             (apply e/app* (e/const' (nm uthm) []) (mapv #(e/bvar (- (count ubs) 1 %)) (range (count ubs)))) (rseq ubs))]
              (swap! state/lean-env env/check-constant (env/mk-thm (nm vthm) [] stmt pf))
              vthm)
            (catch Throwable th (when (config/budget-error? th) (throw th)) nil)))))))

(defn- ensure-unfold-v-lemmas! [D wenc ctors unfold-thms]
  (let [dinfo {:D D :wenc wenc}]
    (vec (keep-indexed (fn [i c] (when-let [u (nth unfold-thms i nil)] (add-unfold-v-ctor! dinfo i c u))) ctors))))

(defn- scan-consts [env cns]
  (let [s (volatile! #{})]
    (doseq [cn cns :let [v (:value (env/lookup env (nm cn)))] :when v]
      (walk-expr v #(when-let [c (const-str %)] (vswap! s conj c))))
    @s))

(defn- shape-picks [all cs direct?]
  (let [vec-first? (and direct? (or (cs "CljM.into") (cs "CljM.conj")))
        vec-any? (or (cs "CljM.V.vvec") (cs "CljM.vec") (cs "CljM.conj") (cs "CljM.into"))
        int-any? (some cs ["CljM.V.vlong" "CljM.add" "CljM.mul" "CljM.sub" "CljM.neg" "CljM.count"])]
    (cond-> []
      vec-first? (conj (:Vec all) (:D all))
      (and (not vec-first?) vec-any?) (conj (:D all) (:Vec all))
      (or (cs "CljM.V.vbool") (cs "CljM.not")) (conj (:Bool all))
      int-any? (conj (:Int all))
      (some cs ["CljM.V.vlseq" "CljM.concat" "CljM.mkSeq"]) (conj (:LSeq all))
      (cs "CljM.V.vlist") (conj (:List all)))))

(defn- guess-ret-shapes [env F {:keys [helpers D wenc]}]
  (let [all {:D {:tag "D" :ty D :wrap #(list (symbol wenc) %)}
             :Int {:tag "Int" :ty 'Int :wrap #(list 'CljM.V.vlong %)}
             :Bool {:tag "Bool" :ty 'Bool :wrap #(list 'CljM.V.vbool %)}
             :Vec {:tag "Vec" :ty 'CljM.V :wrap #(list 'CljM.V.vvec %)}
             :LSeq {:tag "LSeq" :ty 'CljM.V :wrap #(list 'CljM.V.vlseq true %)}
             :List {:tag "List" :ty 'CljM.V :wrap #(list 'CljM.V.vlist %)}}]
    (vec (take 2 (distinct (concat (shape-picks all (scan-consts env [F]) true)
                                   (shape-picks all (scan-consts env helpers) false)
                                   [{:tag "V" :ty 'CljM.V :wrap identity}]))))))

(defn- ret-tactics [{:keys [unfold-only base-simp full-simp fold-syms]} tag]
  (let [fold-step (if (and (= tag "D") (seq fold-syms))
                    [(list 'try (list 'all_goals (list 'try (list 'simp 'only fold-syms))))] [])
        close-now (vec (concat fold-step ['(try (all_goals (try (clj_model_intro_exists))))]))]
    (vec (concat ['(induction e)
                  (list 'try (list 'all_goals (list 'try (list 'simp 'only unfold-only))))
                  (list 'try (list 'all_goals (list 'try (list 'simp base-simp))))
                  '(try (all_goals (try (clj_model_destr_ret))))
                  (list 'try (list 'all_goals (list 'try (list 'simp base-simp))))
                  '(try (all_goals (try (clj_model_destr_ret))))
                  (list 'try (list 'all_goals (list 'try (list 'simp base-simp))))
                  '(try (all_goals (try (clj_model_split_find))))
                  (list 'try (list 'all_goals (list 'try (list 'simp base-simp))))]
                 close-now
                 ['(try (any_goals (clj_model_cases_data)))
                  (list 'try (list 'all_goals (list 'try (list 'simp full-simp))))]
                 close-now
                 ['(try (any_goals (clj_model_cases_data)))
                  (list 'try (list 'all_goals (list 'try (list 'simp full-simp))))]
                 close-now
                 [(list 'try (list* 'repeat '(any_goals (split_ifs))
                                    (list 'try (list 'all_goals (list 'try (list 'simp full-simp))))
                                    close-now))]))))

(defn- ensure-ret-lemma! [{:keys [D wenc callee pos arg-encs unfold-thms fold-thms helpers codec-by-enc]}]
  (let [{:keys [name k F]} callee
        xs (mapv #(symbol (str "x" %)) (range k))
        eff-encs (assoc arg-encs pos wenc)
        params (vec (mapcat (fn [i x enc]
                              (cond (= i pos) ['e :- D] enc [x :- (:ty (get codec-by-enc enc))] :else [x :- 'CljM.V]))
                            (range k) xs eff-encs))
        call-args (vec (map-indexed (fn [i x]
                                      (let [enc (nth eff-encs i)]
                                        (cond (= i pos) (list (symbol wenc) 'e) enc (list (symbol enc) x) :else x)))
                                    xs))
        s (symbol proof/simp-set)
        tctx {:unfold-only (mapv symbol unfold-thms) :fold-syms (mapv symbol fold-thms)
              :base-simp [(symbol F) s] :full-simp (vec (concat [(symbol F) s] (map symbol helpers)))}]
    (some (fn [{:keys [tag ty wrap]}]
            (let [thm (str name ".ret_" (short-name D) "_" tag)]
              (when-not (present? thm)
                (binding [a/*verbose* false]
                  (prove-safe! (symbol thm) params
                               (list 'Exists (list 'fn ['r :- ty]
                                                   (list '= '(Option CljM.V) (list* (symbol name) call-args) (list 'Option.some (wrap 'r)))))
                               (ret-tactics tctx tag))))
              (when (present? thm) {:thm thm :k k :pos pos :arg-encs eff-encs})))
          (guess-ret-shapes (a/env) F {:helpers helpers :D D :wenc wenc}))))

;; ── Proving a law over recursive data ───────────────────────────────────────────────────

(def ^:private int-ring-lemmas
  ["Int.zero_mul" "Int.mul_zero" "Int.one_mul" "Int.mul_one" "Int.zero_add" "Int.add_zero" "Int.neg_neg"])

(defn- data-params [n]
  (let [{:keys [pairs codecs]} (b/info n)]
    (vec (keep (fn [[[p ty] c]] (when (:recursive-data? c) [p ty (:enc c)])) (map vector pairs codecs)))))

(defn- try-script! [n tactics]
  (try (b/prove-conforms! n tactics) {:proved true}
       (catch Throwable th
         (when (config/budget-error? th) (throw th))
         {:proved false :msg (str (ex-message th))})))

(defn- goals-mention-wenc? [msg wencs]
  (let [targets (keep #(when-let [i (str/index-of % "⊢")] (subs % i)) (str/split-lines (or msg "")))]
    (if (empty? targets) true (boolean (some (fn [tgt] (some #(str/includes? tgt %) wencs)) targets)))))

(defn- eqf-refl-entry [D wenc ctors]
  (let [eqf-thm (str D ".eqF_refl")]
    (when (present? eqf-thm)
      {:wenc wenc :eqf-thm eqf-thm
       :ctor-patterns (vec (keep-indexed
                            (fn [idx {:keys [ctor short fields]}]
                              (when-let [fhs (some-> (env/lookup (a/env) (nm (str wenc ".eq_" (inc idx)))) :type vvec-field-heads)]
                                (when (= (count fhs) (count fields))
                                  {:ctor ctor :tag' short :fields (mapv (fn [fh f] {:head fh :ty (:ty f)}) fhs fields)})))
                            ctors))})))

(def ^:dynamic *failed-ret-cache*
  "Per-check atom of `[env-id callee-name D-str arg-encs pos]` tuples where `ensure-ret-lemma!`
   already failed for a non-budget reason in the current check, or nil outside a multi-law check."
  nil)

(defn- prepare-callee-ret! [acc {:keys [D callee arg-encs pos] :as cctx} uthms]
  (let [env-id (System/identityHashCode (env/lookup (a/env) (nm (:name callee))))
        ret-key [env-id (:name callee) (str D) arg-encs pos]]
    (when-not (and *failed-ret-cache* (@*failed-ret-cache* ret-key))
      (binding [t/*ret-lemmas* (:ret-map @acc)]
        (if-let [ri (try (ensure-ret-lemma! (assoc cctx :unfold-thms uthms))
                         (catch Throwable th
                           (when (config/budget-error? th) (throw th))
                           nil))]
          (swap! acc assoc-in [:ret-map (:name callee)] ri)
          (when *failed-ret-cache*
            (swap! *failed-ret-cache* conj ret-key)))))))

(defn- prepare-one-callee! [acc ctx c]
  (let [{:keys [D wenc ctors model-name codecs]} ctx
        arg-encs (callee-arg-encoders (a/env) model-name (:name c) {:k (:k c) :codecs codecs})
        pos (or (first (keep-indexed #(when (= %2 wenc) %1) arg-encs)) 0)
        cctx (assoc ctx :callee c :pos pos :arg-encs arg-encs)]
    (when-let [ft (ensure-fuel-indep! cctx)]
      (let [uthms (ensure-unfold-lemmas! (assoc cctx :fuel-thm ft))]
        (when (seq uthms)
          (let [vthms (ensure-unfold-v-lemmas! D wenc ctors uthms)]
            (swap! acc #(-> % (update :unfold-thms into (concat uthms vthms))
                            (update :F-syms conj (:F c))))
            (prepare-callee-ret! acc cctx uthms)))))))

(defn- prepare-one-data! [acc ctx [D wenc]]
  (when-let [ctors (data-ctors-info (a/env) D wenc)]
    (when (:needs-eq? ctx)
      (ensure-data-eq-self! D wenc ctors)
      (when-let [entry (eqf-refl-entry D wenc ctors)]
        (swap! acc assoc-in [:eqf-refl-map (str D)] entry))
      (when (present? (str D ".eq_self"))
        (let [vs (filter present? (map #(str D ".eq_self_v_" (:short %)) ctors))]
          (swap! acc update :eqself-thms into (cons (str D ".eq_self") vs)))))
    (let [fthms (ensure-fold-lemmas! D wenc ctors)
          dctx (assoc ctx :D D :wenc wenc :ctors ctors :fold-thms fthms)]
      (swap! acc update :fold-thms into fthms)
      (doseq [c (:rcallees ctx)] (prepare-one-callee! acc dctx c)))))

(def ^:private seq-trigger-ops #{"CljM.conjC" "CljM.appendC" "CljM.lastC" "CljM.conj" "CljM.conj1" "CljM.into"})
(def ^:private eq-trigger-ops #{"CljM.eq" "CljM.eqS" "CljM.neq" "CljM.eqF"})

(defn- prepare-callees! [model-name {:keys [dparams codecs pairs helpers]}]
  (let [env (a/env)
        unique-ds (distinct (map (fn [[_ D wenc]] [D wenc]) dparams))
        data-map (into {} (map (fn [[D wenc]] [(str D) wenc]) unique-ds))
        acc (atom {:unfold-thms [] :fold-thms [] :eqself-thms [] :eqf-refl-map {} :F-syms [] :ret-map {} :data-map data-map})
        rcallees (vec (keep #(callee-fix-info env %) (proof/user-model-defs env model-name)))
        model-cs (scan-consts env [model-name])
        all-cs (scan-consts env (concat [model-name] helpers (map :F rcallees)))
        ctx {:model-name model-name :codecs codecs :helpers helpers
             :needs-eq? (boolean (some eq-trigger-ops model-cs))
             :codec-by-enc (into {} (map (fn [[_ ty] c] [(:enc c) {:ty ty :codec c}]) pairs codecs))
             :rcallees rcallees}]
    (when (some seq-trigger-ops all-cs)
      (ensure-seq-lemmas!)
      (when (present? "CljM.conjC_vvec_ex")
        (swap! acc assoc-in [:ret-map "CljM.conjC"] {:thm "CljM.conjC_vvec_ex" :k 2 :pos 1 :arg-encs ["CljM.V.vvec" nil]})))
    (binding [t/*data-types* data-map]
      (doseq [dw unique-ds] (prepare-one-data! acc ctx dw)))
    @acc))

(defn- law-script [{:keys [model-sym fold-syms unfold-only eqself-syms simp-syms]}]
  (let [step-unfold (cond-> [(list 'try (list 'all_goals (list 'try (list 'simp 'only unfold-only))))]
                      (seq fold-syms)
                      (into [(list 'try (list 'all_goals (list 'try (list 'simp 'only fold-syms))))
                             (list 'try (list 'all_goals (list 'try (list 'simp 'only unfold-only))))]))
        fold-first (if (seq fold-syms) [(list 'try (list 'all_goals (list 'try (list 'simp 'only fold-syms))))] [])
        close-eq (cond-> ['(try (all_goals (try (clj_model_close_eqf_refl))))
                          '(try (all_goals (try (simp [Option.bind Option.isSome]))))]
                   (and (seq fold-syms) (seq eqself-syms))
                   (into [(list 'try (list 'all_goals (list 'try (list 'simp 'only eqself-syms))))
                          '(try (all_goals (try (simp [Option.bind Option.isSome]))))]))]
    (vec (concat [(list 'try (list 'all_goals (list 'try (list 'simp 'only [model-sym]))))]
                 fold-first step-unfold
                 ['(try (all_goals (try (clj_model_destr_ret))))
                  (list 'try (list 'all_goals (list 'try (list 'simp simp-syms))))]
                 step-unfold
                 ['(try (all_goals (try (clj_model_destr_ret))))
                  (list 'try (list 'all_goals (list 'try (list 'simp_all simp-syms))))
                  '(try (all_goals (try (clj_model_destr_ret))))
                  (list 'try (list 'all_goals (list 'try (list 'simp_all simp-syms))))
                  '(try (all_goals (try (clj_model_split_find))))
                  (list 'try (list 'all_goals (list 'try (list 'simp_all simp-syms))))]
                 close-eq
                 ['(try (all_goals (try (omega))))]
                 (map (fn [_]
                        (list* 'try '(any_goals (clj_model_cases_data))
                               (concat step-unfold
                                       ['(try (all_goals (try (clj_model_destr_ret))))
                                        (list 'try (list 'all_goals (list 'try (list 'simp_all simp-syms))))
                                        (list 'try (list 'repeat '(any_goals (split_ifs))
                                                         (list 'try (list 'all_goals (list 'try (list 'simp_all simp-syms))))))]
                                       close-eq
                                       ['(try (all_goals (try (omega))))])))
                      (range 2))))))

(def ^:private provable-law-ops
  "Top-level ops `data_ind` can discharge (equalities and collection membership/universal
   predicates); bare inequality invariants like `(<= 0 (depth t))` fast-fail before `prepare!`."
  #{"CljM.eq" "CljM.eqS" "CljM.sameV" "CljM.sameS" "CljM.some" "CljM.every"})

(defn- law-supported? [env model-name]
  (boolean (some provable-law-ops (scan-consts env [model-name]))))

(defn- prove-supported! [n dparams {:keys [codecs ret-codec model-name pairs]}]
  (proof/prepare! model-name codecs ret-codec)
  (let [helpers (non-rec-helpers (a/env) model-name)
        {:keys [unfold-thms fold-thms eqself-thms eqf-refl-map F-syms ret-map data-map]}
        (try (prepare-callees! model-name {:dparams dparams :codecs codecs :pairs pairs :helpers helpers})
             (catch Throwable th
               (when (config/budget-error? th) (throw th))
               {:unfold-thms [] :fold-thms [] :eqself-thms [] :eqf-refl-map {} :F-syms [] :ret-map {} :data-map {}}))
        ring (map symbol (filter present? int-ring-lemmas))
        script (law-script {:model-sym (symbol model-name) :fold-syms (mapv symbol fold-thms)
                            :unfold-only (mapv symbol unfold-thms) :eqself-syms (mapv symbol eqself-thms)
                            :simp-syms (vec (concat [(symbol model-name)] (map symbol helpers)
                                                    (map symbol F-syms) ring [(symbol proof/simp-set)]))})]
    (when (seq unfold-thms)
      (binding [t/*ret-lemmas* ret-map t/*data-types* data-map t/*eqf-refl-lemmas* eqf-refl-map]
        (let [r0 (try-script! n script)]
          (cond
            (:proved r0) :proved
            (not (goals-mention-wenc? (:msg r0) (vals data-map))) nil
            :else (when (some (fn [[p _ _]] (:proved (try-script! n (into [(list 'induction p)] script)))) dparams)
                    :proved)))))))

(defn prove!
  "Try to prove conformance of recursive-data law model `n` by structural induction over its
   recursive `data` parameters. Returns :proved on success, or nil when this strategy does not
   close `n` (never throws except on budget/deadline)."
  [n]
  (let [dparams (data-params n)]
    (when (seq dparams)
      (let [info (b/info n)]
        (when (law-supported? (a/env) (:model-name info))
          (prove-supported! n dparams info))))))
