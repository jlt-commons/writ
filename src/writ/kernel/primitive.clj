(ns writ.kernel.primitive
  "The declarations the kernel's built-in extensions stand for, and the
  checks that admit them.

  Reduction evaluates Nat.succ and the Nat binary operations on literals,
  turns a Nat literal into Nat.zero / Nat.succ and a string literal into
  String.ofList of Char.ofNat codes, and decides Nat.beq / Nat.ble to
  Bool.true / Bool.false -- all by name.  An export may declare those names
  itself, and nothing would tie the built-in arithmetic to its
  definitions: Nat.add := fun a b => 0 makes 1 + 1 evaluate to 2 and unfold
  to 0, and False follows.

  So the names are reserved, as lean4lean does it (Lean4Lean/Primitive.lean
  and Environment/Basic.lean, Apache 2.0, Mario Carneiro): a declaration
  with a primitive name is admitted only in the one form the extensions
  assume, and otherwise refused.  Nat and Bool must be single safe
  inductives in Type with exactly their constructors (check-inductive);
  every operation must be a safe definition without universe parameters,
  of its type, whose defining equations hold definitionally, checked by the
  kernel itself on free variables (check-def!).  Those equations determine
  the function on every numeral, so the built-in evaluation agrees with the
  definition wherever both apply.  Equations mention other primitives
  (Nat.sub's mentions Nat.pred, Nat.mul's Nat.add, ...), which were
  themselves checked when admitted.  Nat.div, Nat.mod, Nat.gcd and
  Nat.bitwise are fuel or well-founded recursions; their checks certify
  the compiled form one recursion step at a time.

  The checks run against a checker over the environment without the
  declaration, after its type and value are checked, through the
  operations tc passes in (ops): :check :infer :def-eq? :whnf :whnf-core
  :unfold :prop? :local! and :env."
  (:require [writ.kernel.env :as env]
            [writ.kernel.expr :as e]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]
            [writ.kernel.reduce :as r :refer [kernel-error expr-eq?]]))

(set! *warn-on-reflection* true)

(def names
  "The reserved names (lean4lean's Environment.primitives)."
  (into #{} (map n/from-string)
        ["Bool" "Bool.false" "Bool.true" "Nat" "Nat.zero" "Nat.succ"
         "Nat.add" "Nat.pred" "Nat.sub" "Nat.mul" "Nat.pow" "Nat.gcd" "Nat.mod" "Nat.div"
         "Nat.beq" "Nat.ble" "Nat.bitwise" "Nat.land" "Nat.lor" "Nat.xor"
         "Nat.shiftLeft" "Nat.shiftRight" "String.ofList" "Char.ofNat"]))

(defn primitive? [nm] (contains? names nm))

(defn refuse-name!
  "Refuse nm when it is reserved: a declaration that is no checked primitive
  may not take it."
  [nm]
  (when (primitive? nm)
    (throw (kernel-error :invalid-primitive (str "unexpected use of primitive name `" nm "`") {:name nm}))))

;; --- vocabulary ------------------------------------------------------------------------

(defn- c ([s] (e/const (n/from-string s) [])) ([s lvls] (e/const (n/from-string s) lvls)))
(defn- ap [f & xs] (e/mk-apps f xs))
(defn- arrow [a b] (e/pi "x" a b :default))
(defn- lam0 [d body] (e/lam "x" d body :default))

(def ^:private l1 (l/succ l/zero))
(def ^:private prop e/prop)
(def ^:private type0 (e/sort l1))
(def ^:private nat (c "Nat"))
(def ^:private bool (c "Bool"))
(def ^:private tru (c "Bool.true"))
(def ^:private fal (c "Bool.false"))
(def ^:private zero (c "Nat.zero"))
(defn- succ [x] (ap (c "Nat.succ") x))
(defn- pred [x] (ap (c "Nat.pred") x))
(defn- add [x y] (ap (c "Nat.add") x y))
(defn- sub [x y] (ap (c "Nat.sub") x y))
(defn- mul [x y] (ap (c "Nat.mul") x y))
(defn- mod* [x y] (ap (c "Nat.mod") x y))
(defn- div* [x y] (ap (c "Nat.div") x y))
(def ^:private one (succ zero))
(def ^:private two (succ one))
(def ^:private nat->nat (arrow nat nat))
(def ^:private nat->nat->nat (arrow nat (arrow nat nat)))
(def ^:private nat-le (ap (c "LE.le" [l/zero]) nat (c "instLENat")))
(defn- le [x y] (ap nat-le x y))
(defn- ofnat0 [] (ap (c "OfNat.ofNat" [l/zero]) nat (e/nat-lit 0) (ap (c "instOfNatNat") (e/nat-lit 0))))

(defn- fail! [nm]
  (throw (kernel-error :invalid-primitive (str "invalid form for primitive def `" nm "`") {:name nm})))

(defn- erase-mdata
  "The type with the mdata on each domain of its Pi spine removed."
  [t]
  (if (e/pi? t)
    (e/pi (e/binder-name t)
          (loop [d (e/binder-type t)] (if (e/mdata? d) (recur (e/mdata-expr d)) d))
          (erase-mdata (e/binder-body t))
          (e/binder-info t))
    t))

(defn- ok? [d] (and (= :safe (or (:safety d) :safe)) (empty? (:level-params d))))

(defn- has? [ops s] (some? (env/lookup (:env ops) (n/from-string s))))

(defn- require! [ops d & deps]
  (when-not (and (ok? d) (every? #(has? ops %) deps)) (fail! (:name d))))

(defn- type-is! [d t]
  (when-not (expr-eq? (erase-mdata (:type d)) t) (fail! (:name d))))

(defn- def-eq! [ops nm a b]
  (when-not ((:def-eq? ops) a b) (fail! nm)))

(defn- local! [ops s t] ((:local! ops) s t))

(defn- check! [ops x] ((:check ops) x))

(defn- lambda-telescope
  "[fvars body]: a local for each leading lambda of x."
  [ops x]
  (loop [x x, fvs []]
    (if (e/lam? x)
      (let [fv (local! ops (e/binder-name x) (e/instantiate-rev (e/binder-type x) fvs))]
        (recur (e/binder-body x) (conj fvs fv)))
      [fvs (e/instantiate-rev x fvs)])))

(defn- mk-lambda
  "fun fvs => body, the binder types the locals' (types holds them)."
  [fvs types body]
  (let [ids (mapv e/fvar-id fvs)]
    (loop [i (dec (count fvs)), r (e/abstract-fvars body ids)]
      (if (neg? i)
        r
        (recur (dec i) (e/lam "x" (e/abstract-fvars (nth types i) (subvec ids 0 i)) r :default))))))

;; --- decisions: Decidable is a Bool with Bool.Reflects evidence ----------------------------

(def ^:private reflects (c "Bool.Reflects"))
(def ^:private to-dec (c "Decidable.intro"))

(defn- check-reflects! [ops nm]
  (def-eq! ops nm (check! ops reflects) (arrow bool (arrow prop prop)))
  (def-eq! ops nm (check! ops (c "Not")) (arrow prop prop))
  (let [p (local! ops "p" prop)]
    (def-eq! ops nm (ap reflects tru p) p)
    (def-eq! ops nm (ap reflects fal p) (ap (c "Not") p))))

(defn- check-ite! [ops nm]
  (let [p (local! ops "p" prop)
        a (local! ops "α" type0)
        ite (fn [bb h] (ap (c "ite" [l1]) a p (ap to-dec p bb h)))
        bb (local! ops "b" bool)
        h (local! ops "H" (ap reflects bb p))
        _ (def-eq! ops nm (check! ops (ite bb h)) (arrow a (arrow a a)))
        t (local! ops "t" a)
        f (local! ops "e" a)
        ht (local! ops "H" (ap reflects tru p))
        hf (local! ops "H" (ap reflects fal p))]
    (def-eq! ops nm (ap (ite tru ht) t f) t)
    (def-eq! ops nm (ap (ite fal hf) t f) f)))

(defn- check-nat-dite! [ops nm]
  (let [p (local! ops "p" prop)
        dite (fn [bb h] (ap (c "dite" [l1]) nat p (ap to-dec p bb h)))
        bb (local! ops "bb" bool)
        h (local! ops "H" (ap reflects bb p))
        _ (def-eq! ops nm (check! ops (dite bb h)) (arrow (arrow p nat) (arrow (arrow (ap (c "Not") p) nat) nat)))
        a (local! ops "a" (arrow p nat))
        b (local! ops "b" (arrow (ap (c "Not") p) nat))
        ht (local! ops "H" (ap reflects tru p))
        hf (local! ops "H" (ap reflects fal p))]
    (def-eq! ops nm (ap (dite tru ht) a b) (ap a ht))
    (def-eq! ops nm (ap (dite fal hf) a b) (ap b hf))))

(defn- reflects-decide [prop-of dec]
  ;; fun n m => (dec n m).reflects_decide
  (lam0 nat (lam0 nat (ap (c "Decidable.reflects_decide") (ap prop-of (e/bvar 1) (e/bvar 0))
                          (ap dec (e/bvar 1) (e/bvar 0))))))



;; --- decisions before Bool.Reflects (Lean 4.33): isTrue / isFalse ----------------------
;;
;; Lean before 4.35 has no Bool.Reflects: Decidable's constructors are isFalse and isTrue,
;; Nat.decLe is `if h : Nat.ble n m = true then isTrue _ else isFalse _` and Nat.decEq a
;; match on Nat.beq n m.  lean4lean describes them with a Reflection (type, ofTrue, ofFalse,
;; toDec): Reflection.defn₁ and Reflection.defn₂, Lean4Lean/Primitive.lean as of its v4.33
;; toolchain (commit 61ff34d).  The relation `type p b` is the Church encoding of
;; (b = true → p) ∧ (¬b = true → ¬p) (defn₁) or (b = true → p) ∧ (b = false → ¬p) (defn₂).
;; Every term below is checked by the kernel before it is relied on; the checks are lean4lean's
;; Reflection.check, checkITE and checkNatDITE.

(defn- binders
  "kind (e/lam or e/pi) over specs [[name info type-fn] ...], each type-fn given the
  locals before it, around (apply body-fn locals).  Closed when the types and body
  mention no other locals."
  [ops kind specs body-fn]
  (let [[fvs types infos] (reduce (fn [[fvs types infos] [nm info tf]]
                                    (let [t (apply tf fvs)]
                                      [(conj fvs (local! ops nm t)) (conj types t) (conj infos info)]))
                                  [[] [] []] specs)
        ids (mapv e/fvar-id fvs)]
    (loop [i (dec (count fvs)), r (e/abstract-fvars (apply body-fn fvs) ids)]
      (if (neg? i)
        r
        (recur (dec i) (kind (nth (map first specs) i) (e/abstract-fvars (nth types i) (subvec ids 0 i))
                             r (nth infos i)))))))

(defn- eqb [x v] (ap (c "Eq" [l1]) bool x v))
(defn- not* [p] (ap (c "Not") p))
(defn- is-true [p h] (ap (c "Decidable.isTrue") p h))
(defn- is-false [p h] (ap (c "Decidable.isFalse") p h))

(defn- church-type
  "fun p b => ∀ {q : Prop}, ((b = true → p) → (neg b → ¬p) → q) → q"
  [ops neg]
  (binders ops e/lam [["p" :default (fn [] prop)] ["b" :default (fn [_] bool)]]
           (fn [p b]
             (binders ops e/pi [["q" :implicit (fn [] prop)]]
                      (fn [q] (arrow (arrow (arrow (eqb b tru) p) (arrow (arrow (neg b) (not* p)) q)) q))))))

(defn- legacy-reflection
  "lean4lean's Reflection.defn₁ (:ne, after `if h : b = true`) or defn₂ (:false, after
  Bool.casesOn b)."
  [ops style]
  (let [neg (case style :ne #(not* (eqb % tru)) :false #(eqb % fal))
        rtype (church-type ops neg)
        H-of (fn [p b] (ap rtype p b))
        ;; H q k, k taking the two implications
        use-H (fn [H q b p k] (ap H q (binders ops e/lam [["h" :default (fn [] (arrow (eqb b tru) p))]
                                                          ["h'" :default (fn [_] (arrow (neg b) (not* p)))]]
                                               k)))
        of-true (binders ops e/lam [["p" :default (fn [] prop)] ["H" :default (fn [p] (H-of p tru))]]
                         (fn [p H] (use-H H p tru p (fn [h _] (ap h (ap (c "Eq.refl" [l1]) bool tru))))))
        of-false (binders ops e/lam [["p" :default (fn [] prop)] ["H" :default (fn [p] (H-of p fal))]]
                          (fn [p H]
                            (use-H H (not* p) fal p
                                   (fn [_ h]
                                     (ap h (case style
                                             :ne (binders ops e/lam [["e" :default (fn [] (eqb fal tru))]]
                                                          (fn [x] (ap (c "Bool.noConfusion" [l/zero]) (c "False") fal tru x)))
                                             :false (ap (c "Eq.refl" [l1]) bool fal)))))))
        to-dec (binders ops e/lam [["p" :default (fn [] prop)] ["b" :default (fn [_] bool)]
                                   ["H" :default (fn [p b] (H-of p b))]]
                        (fn [p b H]
                          (let [yes (fn [h] (is-true p (use-H H p b p (fn [h' _] (ap h' h)))))
                                no (fn [h] (is-false p (use-H H (not* p) b p (fn [_ h'] (ap h' h)))))]
                            (case style
                              :ne (ap (c "dite" [l1]) (ap (c "Decidable") p) (eqb b tru)
                                      (ap (c "instDecidableEqBool") b tru)
                                      (binders ops e/lam [["h" :default (fn [] (eqb b tru))]] yes)
                                      (binders ops e/lam [["h" :default (fn [] (not* (eqb b tru)))]] no))
                              :false (ap (c "Bool.casesOn" [l1])
                                         (binders ops e/lam [["b'" :default (fn [] bool)]]
                                                  (fn [b'] (arrow (eqb b b') (ap (c "Decidable") p))))
                                         b
                                         (binders ops e/lam [["h" :default (fn [] (eqb b fal))]] no)
                                         (binders ops e/lam [["h" :default (fn [] (eqb b tru))]] yes)
                                         (ap (c "Eq.refl" [l1]) bool b))))))]
    {:type rtype :of-true of-true :of-false of-false :to-dec to-dec}))

(defn- legacy-proof
  "fun n m {q} (H : _ → _ → q) => H (@yes n m) (@no n m), for the condition
  prop / as-bool and the reflection's neg."
  [ops prop-of as-bool neg yes no]
  (binders ops e/lam [["n" :default (fn [] nat)] ["m" :default (fn [_] nat)] ["q" :implicit (fn [_ _] prop)]
                      ["H" :default (fn [n m q]
                                      (let [b (ap as-bool n m), p (ap prop-of n m)]
                                        (arrow (arrow (eqb b tru) p) (arrow (arrow (neg b) (not* p)) q))))]]
           (fn [n m _ H] (ap H (ap (c yes) n m) (ap (c no) n m)))))

(defn- legacy-check-ite! [ops nm {rt :type to-dec :to-dec}]
  (let [ite (binders ops e/lam [["p" :default (fn [] prop)] ["b" :default (fn [_] bool)]
                                ["H" :default (fn [p b] (ap rt p b))] ["α" :default (fn [_ _ _] type0)]]
                     (fn [p b H a] (ap (c "ite" [l1]) a p (ap to-dec p b H))))
        ty (binders ops e/pi [["p" :default (fn [] prop)] ["b" :default (fn [_] bool)]
                              ["H" :default (fn [p b] (ap rt p b))] ["α" :default (fn [_ _ _] type0)]]
                    (fn [_ _ _ a] (arrow a (arrow a a))))
        _ (def-eq! ops nm (check! ops ite) ty)
        p (local! ops "p" prop)
        branch (fn [pick] (binders ops e/lam [["α" :default (fn [] type0)] ["t" :default (fn [a] a)]
                                              ["e" :default (fn [a _] a)]]
                                   (fn [_ t f] (pick t f))))
        ht (local! ops "H" (ap rt p tru))
        hf (local! ops "H" (ap rt p fal))]
    (def-eq! ops nm (ap ite p tru ht) (branch (fn [t _] t)))
    (def-eq! ops nm (ap ite p fal hf) (branch (fn [_ f] f)))))

(defn- legacy-check-nat-dite! [ops nm {rt :type to-dec :to-dec of-true :of-true of-false :of-false}]
  (def-eq! ops nm (check! ops (c "Not")) (arrow prop prop))
  (let [specs [["p" :default (fn [] prop)] ["b" :default (fn [_] bool)] ["H" :default (fn [p b] (ap rt p b))]]
        dite (binders ops e/lam specs (fn [p b H] (ap (c "dite" [l1]) nat p (ap to-dec p b H))))
        ty (binders ops e/pi specs (fn [p _ _] (arrow (arrow p nat) (arrow (arrow (not* p) nat) nat))))
        _ (def-eq! ops nm (check! ops dite) ty)
        _ (def-eq! ops nm (check! ops of-true)
                   (binders ops e/pi [["p" :default (fn [] prop)]] (fn [p] (arrow (ap rt p tru) p))))
        _ (def-eq! ops nm (check! ops of-false)
                   (binders ops e/pi [["p" :default (fn [] prop)]] (fn [p] (arrow (ap rt p fal) (not* p)))))
        p (local! ops "p" prop)
        a (local! ops "a" (arrow p nat))
        b (local! ops "b" (arrow (not* p) nat))
        ht (local! ops "H" (ap rt p tru))
        hf (local! ops "H" (ap rt p fal))]
    (def-eq! ops nm (ap dite p tru ht a b) (ap a (ap of-true p ht)))
    (def-eq! ops nm (ap dite p fal hf a b) (ap b (ap of-false p hf)))))

(defn- legacy-check-cond!
  "lean4lean's Condition.check for reflectNatNat under a Reflection."
  [ops nm {p :prop dec :dec as-bool :as-bool proof :proof r :reflection} {:keys [ite dite]}]
  (check! ops dec)
  (def-eq! ops nm (check! ops (:type r)) (arrow prop (arrow bool prop)))
  (let [d (binders ops e/lam [["x" :default (fn [] nat)] ["y" :default (fn [_] nat)]]
                   (fn [x y]
                     (ap (binders ops e/lam [["p" :default (fn [] prop)] ["b" :default (fn [_] bool)]
                                             ["H" :default (fn [p b] (ap (:type r) p b))]]
                                  (fn [p b H] (ap (:to-dec r) p b H)))
                         (ap p x y) (ap as-bool x y) (ap proof x y))))]
    (check! ops d)
    (def-eq! ops nm d dec)
    (when ite (legacy-check-ite! ops nm r))
    (when dite (legacy-check-nat-dite! ops nm r))))

(defn- cond-nat-le
  "Nat.decLe as Lean 4.36 has it (Bool.Reflects) or, in an environment without
  Bool.Reflects, as Lean 4.33 has it (lean4lean's natLE with Reflection.defn₁)."
  [ops]
  (if (has? ops "Bool.Reflects")
    {:prop nat-le :dec (c "Nat.decLe") :as-bool (c "Nat.ble")
     :proof (reflects-decide nat-le (c "Nat.decLe"))}
    {:prop nat-le :dec (c "Nat.decLe") :as-bool (c "Nat.ble")
     :reflection (legacy-reflection ops :ne)
     :proof (legacy-proof ops nat-le (c "Nat.ble") #(not* (eqb % tru))
                          "Nat.le_of_ble_eq_true" "Nat.not_le_of_not_ble_eq_true")}))

(defn- cond-nat-eq
  "Nat.decEq, as cond-nat-le (lean4lean's natEq with Reflection.defn₂ before 4.35)."
  [ops]
  (let [eq-nat (ap (c "Eq" [l1]) nat)]
    (if (has? ops "Bool.Reflects")
      {:prop eq-nat :dec (c "Nat.decEq") :as-bool (c "Nat.beq")
       :proof (reflects-decide eq-nat (c "Nat.decEq"))}
      {:prop eq-nat :dec (c "Nat.decEq") :as-bool (c "Nat.beq")
       :reflection (legacy-reflection ops :false)
       :proof (legacy-proof ops eq-nat (c "Nat.beq") #(eqb % fal)
                            "Nat.eq_of_beq_eq_true" "Nat.ne_of_beq_eq_false")})))

(def ^:private cond-bool
  {:prop (lam0 bool (ap (c "Eq" [l1]) bool (e/bvar 0) tru))
   :dec (lam0 bool (ap (c "Bool.decEq") (e/bvar 0) tru))})

(defn- check-cond!
  "lean4lean's Condition.check: the decider is what the condition says, and
  ite / dite on it take the branch the boolean names."
  [ops nm {p :prop dec :dec as-bool :as-bool proof :proof :as cnd} & {:keys [ite dite] :as flags}]
  (check! ops dec)
  (cond
    (:reflection cnd) (legacy-check-cond! ops nm cnd flags)
    as-bool
    (let [y (e/bvar 0), x (e/bvar 1)
          d (lam0 nat (lam0 nat (ap (lam0 e/prop (lam0 bool (lam0 (ap reflects (e/bvar 0) (e/bvar 1))
                                                                   (ap to-dec (e/bvar 2) (e/bvar 1) (e/bvar 0)))))
                                    (ap p x y) (ap as-bool x y) (ap proof x y))))]
      (check-reflects! ops nm)
      (check! ops d)
      (def-eq! ops nm d dec)
      (when ite (check-ite! ops nm))
      (when dite (check-nat-dite! ops nm)))
    :else
    (do
      (def-eq! ops nm (check! ops p) (arrow bool prop))
      (when ite
        (let [nat-ite (lam0 bool (ap (c "ite" [l1]) nat (ap p (e/bvar 0)) (ap dec (e/bvar 0))))]
          (def-eq! ops nm (check! ops nat-ite) (arrow bool (arrow nat (arrow nat nat))))
          (def-eq! ops nm (ap nat-ite tru) (lam0 nat (lam0 nat (e/bvar 1))))
          (def-eq! ops nm (ap nat-ite fal) (lam0 nat (lam0 nat (e/bvar 0))))))
      (when dite (fail! nm)))))

(defn- c-ite [{p :prop dec :dec} a args t f]
  (ap (c "ite" [l1]) a (e/mk-apps p args) (e/mk-apps dec args) t f))

(defn- c-dite [{pf :prop dec :dec} args t f]
  (let [p (e/mk-apps pf args)]
    (ap (c "dite" [l1]) nat p (e/mk-apps dec args) (lam0 p t) (lam0 (ap (c "Not") p) f))))

(defn- c-decide
  "The condition's decision as a Bool: its as-bool where Decidable carries Bool.Reflects,
  else ite to true / false (lean4lean's Condition.decide)."
  [{:keys [as-bool reflection] :as cnd} args]
  (if (and as-bool (not reflection)) (e/mk-apps as-bool args) (c-ite cnd bool args tru fal)))

(defn- fvar-ids
  "The ids of the free variables in x."
  [x]
  (let [out (java.util.HashSet.)]
    (e/replace x (fn [y _] (not (e/has-fvar? y)))
               (fn [y _] (when (e/fvar? y) (.add out (e/fvar-id y)) y)))
    (set out)))

;; --- well-founded recursion through WellFounded.Nat.fix ------------------------------------

(defn- unfold-nat-wf
  "lean4lean's unfoldNatWellFounded: certify that e is the compiled form of a
  recursion through WellFounded.Nat.fix with measure meas (a closed lambda),
  one fuel step at a time; the probe {:pack :dom :F}."
  [ops nm x meas]
  (let [fail #(fail! nm)
        [mfvs meas-body] (lambda-telescope ops meas)
        mtypes (mapv #((:infer ops) %) mfvs)
        applied (e/mk-apps x mfvs)
        _ (check! ops applied)
        e1 (or ((:unfold ops) ((:whnf-core ops) applied)) (fail))
        fx ((:whnf-core ops) e1)
        fix (e/get-app-fn fx), args (e/get-app-args fx)
        _ (when-not (and (e/const? fix) (= (n/from-string "WellFounded.Nat.fix") (e/const-name fix))
                         (= 2 (count (e/const-levels fix))) (= 5 (count args)))
            (fail))
        [alpha motive f F a0] args
        fix-fn (e/mk-apps fix [alpha motive f F])
        ty ((:infer ops) a0)
        a (local! ops "a" ty)]
    (def-eq! ops nm (check! ops (e/app f a)) nat)
    (def-eq! ops nm (e/app f a0) meas-body)
    (let [g ((:whnf-core ops) (or ((:unfold ops) (e/app fix-fn a)) (fail)))
          fix-go (e/get-app-fn g), gargs (e/get-app-args g)
          _ (when-not (= 7 (count gargs)) (fail))
          [alpha' motive' f' F' fuel a' pf] gargs
          _ (when-not (every? true? (map expr-eq? [alpha motive f F a] [alpha' motive' f' F' a'])) (fail))
          _ (when-not (e/app? fuel) (fail))
          eager (e/app-fn fuel), n0 (e/app-arg fuel)]
      (when-not ((:prop? ops) ((:infer ops) pf)) (fail))
      (def-eq! ops nm n0 (succ (e/app f a)))
      (when-not (has? ops "Nat.beq") (fail))
      (let [xv (local! ops "x" nat)]
        (def-eq! ops nm (e/app eager xv) (c-ite cond-bool nat [(ap (c "Nat.beq") xv xv)] xv xv)))
      (let [[gfvs go-body] (lambda-telescope ops (or ((:unfold ops) fix-go) (fail)))
            _ (when-not (= 5 (count gfvs)) (fail))
            gF (nth gfvs 3), t (nth gfvs 4)
            _ (when-not (e/app? go-body) (fail))
            nat-rec (e/app-fn go-body)
            _ (when-not (and (not (some #(= (e/fvar-id t) %) (fvar-ids nat-rec)))
                             (expr-eq? t (e/app-arg go-body)))
                (fail))
            _ (check! ops (succ t))
            [rfvs gor] (lambda-telescope ops ((:whnf-core ops) (e/app nat-rec (succ t))))
            _ (when-not (and (= 2 (count rfvs)) (e/app? gor) (expr-eq? (e/app gF (first rfvs)) (e/app-fn gor))) (fail))
            [ifvs ih] (lambda-telescope ops (e/app-arg gor))]
        (when-not (and (= 2 (count ifvs)) (e/app? ih)
                       (expr-eq? (e/app-fn ih) (e/app (e/app nat-rec t) (first ifvs))))
          (fail))))
    (when (some (set (mapv e/fvar-id mfvs)) (fvar-ids F)) (fail))
    (let [ft ((:whnf ops) ((:infer ops) F))
          _ (when-not (e/pi? ft) (fail))
          A (e/binder-type ft)
          _ (def-eq! ops nm ty A)
          av (local! ops "a" A)
          ct ((:whnf ops) (e/instantiate1 (e/binder-body ft) av))
          _ (when-not (e/pi? ct) (fail))]
      {:F F
       :dom (e/lam "a" A (e/abstract-fvars (e/binder-type ct) [(e/fvar-id av)]) :default)
       :pack (mk-lambda mfvs mtypes a0)})))

(defn- probe!
  "F at the packed arguments subst, with ih a local, is (mk-rhs ih)."
  [ops nm {:keys [pack dom F]} subst mk-rhs]
  (let [a (e/mk-apps pack subst)
        ih (local! ops "ih" (e/app dom a))
        rhs (mk-rhs ih)]
    (check! ops rhs)
    (def-eq! ops nm (ap F a ih) rhs)))

;; --- the checks ---------------------------------------------------------------------------

(defn- with-x-y [ops] [(local! ops "x" nat) (local! ops "y" nat)])

(defn- check-add! [ops d]
  (require! ops d "Nat")
  (type-is! d nat->nat->nat)
  (let [f #(ap (:value d) %1 %2), [x y] (with-x-y ops), nm (:name d)]
    (def-eq! ops nm (f x zero) x)
    (def-eq! ops nm (f x (succ y)) (succ (f x y)))))

(defn- check-pred! [ops d]
  (require! ops d "Nat")
  (type-is! d nat->nat)
  (let [f #(ap (:value d) %), x (local! ops "x" nat), nm (:name d)]
    (def-eq! ops nm (f zero) zero)
    (def-eq! ops nm (f (succ x)) x)))

(defn- check-sub! [ops d]
  (require! ops d "Nat.pred")
  (type-is! d nat->nat->nat)
  (let [f #(ap (:value d) %1 %2), [x y] (with-x-y ops), nm (:name d)]
    (def-eq! ops nm (f x zero) x)
    (def-eq! ops nm (f x (succ y)) (pred (f x y)))))

(defn- check-mul! [ops d]
  (require! ops d "Nat.add")
  (type-is! d nat->nat->nat)
  (let [f #(ap (:value d) %1 %2), [x y] (with-x-y ops), nm (:name d)]
    (def-eq! ops nm (f x zero) zero)
    (def-eq! ops nm (f x (succ y)) (add (f x y) x))))

(defn- check-pow! [ops d]
  (require! ops d "Nat.mul")
  (type-is! d nat->nat->nat)
  (let [f #(ap (:value d) %1 %2), [x y] (with-x-y ops), nm (:name d)]
    (def-eq! ops nm (f x zero) one)
    (def-eq! ops nm (f x (succ y)) (mul (f x y) x))))

(def ^:private gcd-proof (n/from-string "_private.Init.Data.Nat.Gcd.0.Nat.gcd._unary._proof_1"))
(def ^:private bitwise-proof (n/from-string "_private.Init.Data.Nat.Bitwise.Basic.0.Nat.bitwise._unary._proof_1"))

(defn- check-gcd! [ops d]
  (require! ops d "Nat.mod" "Bool")
  (type-is! d nat->nat->nat)
  (let [nm (:name d)]
    (check-cond! ops nm cond-bool :ite true)
    (let [P (unfold-nat-wf ops nm (:value d) (lam0 nat (lam0 nat (e/bvar 1))))
          nv (local! ops "n" nat)
          _ (probe! ops nm P [zero nv] (fn [_] nv))
          m (local! ops "m" nat)
          ;; fun m n => gcd._unary._proof_1 (m+1) n (Nat.ne_of_beq_eq_false (Eq.refl false))
          pf (lam0 nat (lam0 nat (ap (e/const gcd-proof []) (succ (e/bvar 1)) (e/bvar 0)
                                     (ap (c "Nat.ne_of_beq_eq_false") (succ (e/bvar 1)) (ofnat0)
                                         (ap (c "Eq.refl" [l1]) bool fal)))))]
      (probe! ops nm P [(succ m) nv]
              (fn [ih] (ap ih (ap (:pack P) (mod* nv (succ m)) (succ m)) (ap pf m nv)))))))

(defn- check-bool-cases!
  "A Nat -> Nat -> Bool recurrence: true at 0 0, b0s at 0 (x+1), false at
  (x+1) 0, and f (x+1) (y+1) = f x y."
  [ops d b0s]
  (require! ops d "Nat" "Bool")
  (type-is! d (arrow nat (arrow nat bool)))
  (let [f #(ap (:value d) %1 %2), nm (:name d)
        _ (def-eq! ops nm (f zero zero) tru)
        x (local! ops "x" nat)
        _ (def-eq! ops nm (f zero (succ x)) b0s)
        _ (def-eq! ops nm (f (succ x) zero) fal)
        y (local! ops "y" nat)]
    (def-eq! ops nm (f (succ x) (succ y)) (f x y))))

(defn- check-bitwise! [ops d]
  (require! ops d "Nat" "Bool")
  (type-is! d (arrow (arrow bool (arrow bool bool)) nat->nat->nat))
  (let [nm (:name d), ceq (cond-nat-eq ops)]
    (check-cond! ops nm ceq :ite true :dite true)
    (check-cond! ops nm cond-bool :ite true)
    (let [f (local! ops "f" (arrow bool (arrow bool bool)))
          P (unfold-nat-wf ops nm (e/app (:value d) f) (lam0 nat (lam0 nat (e/bvar 1))))
          nv (local! ops "n" nat)
          m (local! ops "m" nat)]
      (probe! ops nm P [nv m]
              (fn [ih]
                (c-dite ceq [nv zero] (c-ite cond-bool nat [(ap f fal tru)] m zero)
                        (c-ite ceq nat [m zero] (c-ite cond-bool nat [(ap f tru fal)] nv zero)
                               (let [r (ap ih (ap (:pack P) (div* nv two) (div* m two))
                                           (ap (e/const bitwise-proof []) nv m (e/bvar 0)))
                                     b1 (c-decide ceq [(mod* nv two) one])
                                     b2 (c-decide ceq [(mod* m two) one])]
                                 (c-ite cond-bool nat [(ap f b1 b2)] (add (add r r) one) (add r r))))))))))

(defn- bitwise-op
  "The Bool operation op in d := Nat.bitwise op, else a refusal."
  [ops d]
  (require! ops d "Nat.bitwise")
  (type-is! d nat->nat->nat)
  (let [v (:value d)]
    (when-not (and (e/app? v) (r/const0? (e/app-fn v) (n/from-string "Nat.bitwise"))) (fail! (:name d)))
    (fn [a b] (ap (e/app-arg v) a b))))

(defn- check-land! [ops d]
  (let [f (bitwise-op ops d), x (local! ops "x" bool), nm (:name d)]
    (def-eq! ops nm (f fal x) fal)
    (def-eq! ops nm (f tru x) x)))

(defn- check-lor! [ops d]
  (let [f (bitwise-op ops d), x (local! ops "x" bool), nm (:name d)]
    (def-eq! ops nm (f fal x) x)
    (def-eq! ops nm (f tru x) tru)))

(defn- check-xor! [ops d]
  (let [f (bitwise-op ops d), nm (:name d)]
    (def-eq! ops nm (f fal fal) fal)
    (def-eq! ops nm (f tru fal) tru)
    (def-eq! ops nm (f fal tru) tru)
    (def-eq! ops nm (f tru tru) fal)))

(defn- check-shift-left! [ops d]
  (require! ops d "Nat.mul")
  (type-is! d nat->nat->nat)
  (let [f #(ap (:value d) %1 %2), [x y] (with-x-y ops), nm (:name d)]
    (def-eq! ops nm (f x zero) x)
    (def-eq! ops nm (f x (succ y)) (f (mul two x) y))))

(defn- check-shift-right! [ops d]
  (require! ops d "Nat.div")
  (type-is! d nat->nat->nat)
  (let [f #(ap (:value d) %1 %2), [x y] (with-x-y ops), nm (:name d)]
    (def-eq! ops nm (f x zero) x)
    (def-eq! ops nm (f x (succ y)) (div* (f x y) two))))

(defn- ensure-type! [ops nm t]
  (when-not (e/sort? ((:whnf ops) t)) (fail! nm)))

(defn- check-char-of-nat! [ops d]
  (require! ops d "Nat")
  (ensure-type! ops (:name d) (check! ops (c "Char")))
  (type-is! d (arrow nat (c "Char"))))

(defn- check-string-of-list! [ops d]
  (require! ops d)
  (let [nm (:name d), ch (c "Char"), lc (ap (c "List" [l/zero]) ch)]
    (ensure-type! ops nm (check! ops lc))
    (ensure-type! ops nm ((:infer ops) ch))
    (def-eq! ops nm (check! ops (ap (c "List.nil" [l/zero]) ch)) lc)
    (def-eq! ops nm (check! ops (ap (c "List.cons" [l/zero]) ch)) (arrow ch (arrow lc lc)))
    (type-is! d (arrow lc (c "String")))))

(defn- check-fuel-rec!
  "lean4lean's checkNatFuelRec, the recursion Nat.mod and Nat.div share
  through their go (goName): the top equation (top go x y), then go's own."
  [ops d cle go-name ite lhs H els top]
  (let [nm (:name d)
        _ (def-eq! ops nm (check! ops nat-le) (arrow nat (arrow nat prop)))
        go-const (e/const (n/from-string go-name) [])
        ;; ∀ n, 1 ≤ n → ∀ fuel x : Nat, x + 1 ≤ fuel → Nat
        go-type (e/pi "n" nat (arrow (le one (e/bvar 0))
                                     (e/pi "fuel" nat (e/pi "x" nat (arrow (le (succ (e/bvar 0)) (e/bvar 1)) nat) :default)
                                           :default))
                      :default)
        _ (def-eq! ops nm (check! ops go-const) go-type)
        go (fn [& xs] (e/mk-apps go-const xs))
        _ (check-cond! ops nm cle :ite ite :dite true)
        [x y] (with-x-y ops)
        top-e (top go x y)
        _ (check! ops top-e)
        _ (def-eq! ops nm (ap (:value d) (lhs x) y) top-e)
        hy (local! ops "hy" (le one y))
        fuel (local! ops "fuel" nat)
        h (local! ops "h" (le (succ x) (succ fuel)))
        step (c-dite cle [y x]
                     (H (go y hy fuel (sub x y) (ap (c "Nat.div_rec_fuel_lemma") x y fuel hy (e/bvar 0) h)))
                     (els x))]
    (check! ops step)
    (def-eq! ops nm (go y hy (succ fuel) x h) step)))

(defn- check-mod! [ops d]
  (require! ops d "Nat.sub" "Bool")
  (type-is! d nat->nat->nat)
  (let [x (local! ops "x" nat)]
    (def-eq! ops (:name d) (ap (:value d) zero x) zero))
  (let [cle (cond-nat-le ops)]
    (check-fuel-rec! ops d cle "Nat.modCore.go" true succ identity identity
                     (fn [go x y]
                       (let [sx (succ x)]
                         (c-ite cle nat [y sx]
                                (c-dite cle [one y]
                                        (go y (e/bvar 0) (succ sx) sx (ap (c "Nat.lt_succ_self") sx))
                                        sx)
                                sx))))))

(defn- check-div! [ops d]
  (require! ops d "Nat.sub" "Bool")
  (type-is! d nat->nat->nat)
  (let [cle (cond-nat-le ops)]
    (check-fuel-rec! ops d cle "Nat.div.go" false identity succ (fn [_] zero)
                     (fn [go x y]
                       (c-dite cle [one y] (go y (e/bvar 0) (succ x) x (ap (c "Nat.lt_succ_self") x)) zero)))))

(def ^:private def-checks
  {"Nat.add" check-add! "Nat.pred" check-pred! "Nat.sub" check-sub! "Nat.mul" check-mul!
   "Nat.pow" check-pow! "Nat.mod" check-mod! "Nat.div" check-div! "Nat.gcd" check-gcd!
   "Nat.beq" #(check-bool-cases! %1 %2 fal) "Nat.ble" #(check-bool-cases! %1 %2 tru)
   "Nat.bitwise" check-bitwise! "Nat.land" check-land! "Nat.lor" check-lor! "Nat.xor" check-xor!
   "Nat.shiftLeft" check-shift-left! "Nat.shiftRight" check-shift-right!
   "Char.ofNat" check-char-of-nat! "String.ofList" check-string-of-list!})

(defn check-def!
  "Refuse the definition d (type and value already checked) when its name is
  reserved and it is not the primitive the kernel assumes.  lean4lean's
  checkDef followed by checkName."
  [ops d]
  (when (primitive? (:name d))
    (if-let [f (def-checks (str (:name d)))]
      (f ops d)
      (refuse-name! (:name d)))))

;; --- inductives ---------------------------------------------------------------------------

(defn- primitive-inductive?
  "lean4lean's checkInductive: d is Bool or Nat exactly; a refusal when it is
  one of them in Type with the wrong constructors."
  [d]
  (let [types (:types d)]
    (when (and (not (:unsafe? d)) (empty? (:lparams d)) (zero? (:nparams d)) (= 1 (count types))
               (expr-eq? (:type (first types)) type0))
      (let [t (first types)
            ctors (mapv (juxt (comp str :name) :type) (:ctors t))
            same? (fn [expected] (and (= (count expected) (count ctors))
                                      (every? true? (map (fn [[en et] [an at]] (and (= en an) (expr-eq? et at)))
                                                         expected ctors))))
            bad #(throw (kernel-error :invalid-primitive (str "invalid form for primitive inductive `" (:name t) "`")
                                      {:name (:name t)}))]
        (case (str (:name t))
          "Bool" (or (same? [["Bool.false" bool] ["Bool.true" bool]]) (bad))
          "Nat" (or (same? [["Nat.zero" nat] ["Nat.succ" (arrow nat nat)]]) (bad))
          false)))))

(defn check-inductive!
  "Refuse the inductive declaration d (writ.kernel.inductive's shape) when it
  declares a reserved name and is not exactly Bool or Nat."
  [d]
  (when-not (primitive-inductive? d)
    (doseq [t (:types d)]
      (refuse-name! (:name t))
      (doseq [ct (:ctors t)] (refuse-name! (:name ct))))))
