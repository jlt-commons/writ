(ns writ.lean.meta.reduce-matcher
  "Lean's Meta.reduceMatcher? (Meta/WHNF.lean): reduce a matcher application
  whose discriminants select an alternative, with delta limited to
  canUnfoldAtMatcher.  Equation generation needs it to simplify matches on
  constructors; simp uses it too.

  Ported from Ansatz's src/ansatz/tactic/simp.clj (try-reduce-matcher and
  its helpers; Apache 2.0).  See NOTICE."
  (:require [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.meta :as meta]
            [writ.lean.meta.match.matcher-info :as matcher-info]
            [writ.lean.name :as name]
            [writ.lean.reduce :as red]
            [writ.lean.tc :as tc]))

(def ^:private match-unfold-whitelist
  "Lean 4.33.1 Meta/WHNF.lean canUnfoldAtMatcher exceptions admitted after
  ordinary permission fails, including numeric fields marked irreducible."
  #{"OfNat.ofNat" "NatCast.natCast" "Zero.zero" "One.one"
    "decEq" "Nat.decEq" "Char.ofNat" "Char.ofNatAux" "String.decEq" "List.hasDecEq" "Fin.ofNat"
    "UInt8.ofNat" "UInt8.decEq" "UInt16.ofNat" "UInt16.decEq" "UInt32.ofNat" "UInt32.decEq"
    "UInt64.ofNat" "UInt64.decEq" "HMod.hMod" "Mod.mod"})

(defn can-unfold-at-matcher?
  "Lean canUnfoldAtMatcher at instances transparency: reducible constants
  and instance-reducible definitions, a class field (unfolded at default,
  its instance at instances), and Lean's fixed list.  The @[match_pattern]
  attribute is not exported, so those definitions are not included."
  [env const-name]
  (let [ci (env/lookup env const-name)]
    (boolean
     (and ci
          (or (meta/can-unfold-default? env const-name :instances)
              (and (:from-class? (meta/projection-fn-info env const-name))
                   (meta/can-unfold-default? env const-name :default))
              (contains? match-unfold-whitelist (name/->string const-name)))))))

(defn max-fvar-id
  "The largest free-variable id in the local context and in expr (0 if none)."
  [lctx expr]
  (loop [pending [expr] seen #{} m (reduce max 0 (filter number? (keys lctx)))]
    (if-let [x (peek pending)]
      (let [pending (pop pending)]
        (if (contains? seen x)
          (recur pending seen m)
          (let [seen (conj seen x)]
            (case (e/tag x)
              :fvar (recur pending seen (max m (long (e/fvar-id x))))
              :app (recur (conj pending (e/app-fn x) (e/app-arg x)) seen m)
              :lam (recur (conj pending (e/lam-type x) (e/lam-body x)) seen m)
              :forall (recur (conj pending (e/forall-type x) (e/forall-body x)) seen m)
              :let (recur (conj pending (e/let-type x) (e/let-value x) (e/let-body x)) seen m)
              :mdata (recur (conj pending (e/mdata-expr x)) seen m)
              :proj (recur (conj pending (e/proj-struct x)) seen m)
              (recur pending seen m)))))
      m)))

(defn unfold-nested-dite
  "Lean 4.33.1 Meta/WHNF.lean unfoldNestedDIte: replace the dite constants in
  a matcher's value, before the caller's arguments are inserted."
  [env value]
  (let [cache (java.util.IdentityHashMap.)
        dite (name/from-string "dite")]
    (letfn [(visit [x]
              (or (.get cache x)
                  (let [r (if (and (e/const? x) (= dite (e/const-name x)))
                            (let [ci (env/lookup! env dite)]
                              (e/instantiate-level-params (env/ci-value ci)
                                                          (zipmap (env/ci-level-params ci) (e/const-levels x))))
                            (case (e/tag x)
                              :app (let [[h args] (e/get-app-fn-args x)]
                                     (apply e/app* (visit h) (map visit args)))
                              :lam (e/lam (e/lam-name x) (visit (e/lam-type x))
                                          (visit (e/lam-body x)) (e/lam-info x))
                              :forall (e/forall' (e/forall-name x) (visit (e/forall-type x))
                                                 (visit (e/forall-body x)) (e/forall-info x))
                              :let (e/update-let x (visit (e/let-type x))
                                                 (visit (e/let-value x)) (visit (e/let-body x)))
                              :mdata (e/mdata (e/mdata-data x) (visit (e/mdata-expr x)))
                              :proj (e/proj (e/proj-type-name x) (e/proj-idx x) (visit (e/proj-struct x)))
                              x))
                        r (if (= r x) x r)]
                    (.put cache x r)
                    r)))]
      (visit value))))

(defn try-reduce-matcher
  "Lean Meta.reduceMatcher?: reduce a matcher application whose
  discriminants select an alternative.  The matcher is applied to its
  parameter, motive and discriminant prefix and to fresh locals in place of
  the alternatives; its value goes through unfoldNestedDIte, then whnf with
  delta limited to canUnfoldAtMatcher, so ordinary definitions inside the
  discriminants stay folded.  If the head is the local of alternative i,
  the result is that alternative applied to the local's arguments and to
  any arguments beyond the alternatives.  st is a state with :env and
  :lctx.  Returns {:expr reduced :proof? nil} (definitional), or nil."
  [st expr]
  (let [env (:env st)
        [head args] (e/get-app-fn-args expr)]
    (when (e/const? head)
      (when-let [info (matcher-info/get-matcher-info-core? env (name/->string (e/const-name head)))]
        (let [args (vec args)
              prefix (+ (:num-params info) 1 (:num-discrs info))
              nalts (matcher-info/num-alts info)]
          (when (and (pos? nalts) (>= (count args) (+ prefix nalts)))
            (let [base (inc (max-fvar-id (:lctx st) expr))
                  ci (env/lookup! env (e/const-name head))
                  value (e/instantiate-level-params (env/ci-value ci)
                                                    (zipmap (env/ci-level-params ci) (e/const-levels head)))
                  value (unfold-nested-dite env value)
                  probe (apply e/app* value (into (subvec args 0 prefix)
                                                  (map #(e/fvar (+ base %)) (range nalts))))
                  reduced (red/whnf env probe (:lctx st)
                                    {:can-unfold? #(can-unfold-at-matcher? env %)
                                     :infer-fn #(tc/infer-type st %)})
                  [rhead rargs] (when reduced (e/get-app-fn-args reduced))]
              (when (and rhead (e/fvar? rhead)
                         (<= base (e/fvar-id rhead) (+ base nalts -1)))
                (let [i (- (e/fvar-id rhead) base)
                      alt (nth args (+ prefix i))
                      result (reduce (fn [f a] (if (e/lam? f) (e/instantiate1 (e/lam-body f) a) (e/app f a)))
                                     alt
                                     (concat rargs (subvec args (+ prefix nalts))))]
                  {:expr result :proof? nil :cache true})))))))))
