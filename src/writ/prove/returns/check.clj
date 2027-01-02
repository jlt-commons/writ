(ns writ.prove.returns.check
  "Whether a law's instance returns: whether the law, a lemma's or an
  induction hypothesis's, gives a value at the arguments it is used at.

  A law proved says it holds or its code throws, so it is a fact only of
  arguments at which it returns.  That is worked out from what ran: the
  calls in the term it is used on, and in the facts, for a goal that gives
  a value ran them; and from the code: a call returns when its arguments
  do and the fn called returns at arguments of their types.  A recursive
  fn's own calls are taken to return as its body is read, which says that
  it returns only if it ends, so it must be shown to (writ.prove.ends).

  To return is to give a value and all that it holds: a lazy sequence
  whose elements throw does not."
  (:require [clojure.set :as set]
            [writ.prove.ends :as ends]
            [writ.prove.returns :as returns]
            [writ.prove.returns.asking :as asking]
            [writ.prove.returns.core :as core]
            [writ.prove.returns.infer :as infer :refer [type-of]]
            [writ.prove.returns.types :as ty]
            [writ.prove.rewrite :as rw]
            [writ.prove.rewrite.known :as k]
            [writ.prove.term :as t :refer [head]]))

(def ^:private open-limit
  "How many definitions deep a call is opened."
  4)

(def ^:private deepest-judging
  "How many recursive calls may be under way as one is judged."
  8)

(declare whole?)

;; --- what ran ----------------------------------------------------------------------

(defn ran-in
  "The calls that ran where each of terms returned, under ctx: in the
  branch of an if too, when ctx says which was taken."
  [ctx terms]
  (letfn [(ran [x]
            (case (head x)
              :if (into (ran (second x))
                        (case (rw/truthiness ctx (second x))
                          true (ran (nth x 2))
                          false (ran (nth x 3))
                          (set/intersection (ran (nth x 2)) (ran (nth x 3)))))
              (:call :app) (into #{x} (mapcat ran) (drop 2 x))
              :ap (into #{x} (mapcat ran) (rest x))
              :lin (into #{} (mapcat (comp ran first)) (nth x 2))
              (:le :ieq) (ran (second x))
              #{}))]
    (into #{} (mapcat ran) terms)))

(defn- ran-here
  "calls, and those of the terms asked about that ran where ctx's facts,
  more than when they were first read, now say."
  [ctx calls]
  (if-let [terms (get-in ctx [:asking :ran])] (into calls (ran-in ctx terms)) calls))

(def ^:private whole-valued
  "The clojure.core fns whose value, when they return, holds nothing put
  off that may throw, their arguments holding nothing such."
  '#{first second last butlast nth get get-in seq next vec vector list conj assoc assoc-in
     dissoc disj merge hash-map array-map hash-set set keys vals key val sort subvec zipmap identity})

(defn- ran-whole?
  "Did call t, whose first k parts are its head and name, run, with all its
  value holds?  A lazy sequence returns before its elements do."
  [ctx calls k t depth]
  (and (returns/ran? ctx calls k t depth)
       (or (ty/whole-type? (:tenv ctx) (type-of ctx t))
           (and (= :call (head t)) (contains? whole-valued (second t))))))

(defn- opened
  "t with each call of a fn that is not recursive, among its arguments, as
  the fn's body: the same value, or the same throw, where the call's own
  arguments return."
  [ctx calls t depth]
  (if (contains? #{:call :app} (head t))
    (let [[kind f & args] t
          args (mapv #(opened ctx calls % depth) args)
          {:keys [params body recursive?] :as d} (when (= :app kind) (get-in ctx [:defs f]))]
      (if (and body (not recursive?) (pos? depth) (= (count params) (count args))
               (ty/vector-params-ok? d (mapv #(type-of ctx %) args))
               (every? #(whole? ctx calls % (dec depth)) args))
        (opened ctx calls (t/subst body (zipmap params args)) (dec depth))
        (into [kind f] args)))
    t))

;; --- calls -------------------------------------------------------------------------

(defn- within-range
  "ctx with x an element of coll, when coll is a range."
  [ctx coll x]
  (if (and (= :call (head coll)) (= 'range (second coll)) (<= 3 (count coll) 4))
    (let [[lo hi] (if (= 3 (count coll)) [[:lit 0] (nth coll 2)] (drop 2 coll))]
      (reduce (fn [ctx fact]
                (let [fact (rw/normalize ctx fact)]
                  (if (= :lit (head fact)) ctx (rw/assume ctx fact true))))
              ctx [[:call '<= lo x] [:call '< x hi]]))
    ctx))

(declare fn-returns?)

(defn- comp-returns?
  "Does (comp f1 ... fk) return at arguments of types tys, the last an
  element of coll?"
  [ctx {:keys [calls depth fs tys coll]}]
  (cond (empty? fs) (= 1 (count tys))
        (= 1 (count fs)) (fn-returns? ctx {:calls calls :depth depth :f (first fs) :tys tys :coll coll})
        :else (loop [g (peek fs), more (rseq (pop fs)), arg-tys tys, c coll]
                (and (fn-returns? ctx {:calls calls :depth depth :f g :tys arg-tys :coll c})
                     (if (empty? more)
                       true
                       (recur (first more) (next more) [(infer/fn-type ctx g arg-tys)] nil))))))

(defn- fn-returns?
  "Does f, a fn as a term, return at arguments of types tys, the last an
  element of coll?"
  [ctx {:keys [calls depth f tys coll]}]
  (let [vars (asking/fresh-vars ctx (count tys))
        ctx (within-range (asking/under ctx vars tys) coll (peek vars))]
    (cond (some #{'None} tys) true
          (= :cfn (head f)) (whole? ctx calls (into [:call (second f)] vars) depth)
          (= :dfn (head f)) (whole? ctx calls (into [:app (second f)] vars) depth)
          (= :fn (head f)) (and (= (count (second f)) (count tys))
                                (whole? ctx calls (t/subst (nth f 2) (zipmap (second f) vars)) depth))
          (= :lit (head f)) (and (keyword? (second f)) (<= 1 (count tys) 2)
                                 (core/lookup-safe? ctx (first tys) 'Keyword))
          (= :call (head f))
          (case (second f)
            hash-set (and (= 1 (count tys)) (whole? ctx calls f depth)
                          (ty/eq-safe? (:tenv ctx) (first tys)))
            complement (and (= 3 (count f))
                            (fn-returns? ctx {:calls calls :depth depth :f (nth f 2) :tys tys :coll coll}))
            comp (comp-returns? ctx {:calls calls :depth depth :fs (subvec f 2) :tys tys :coll coll})
            false)
          :else false)))

(defn- counts
  "{i j} where argument i is the count of argument j."
  [ctx args]
  (let [normal #(rw/normalize ctx %)
        sizes (delay (mapv #(normal [:call 'count %]) args))]
    (into {} (for [[i arg] (map-indexed vector (map normal args))
                   :when (not (symbol? arg))
                   [j size] (map-indexed vector @sizes)
                   :when (and (not= i j) (= arg size))]
               [i j]))))

(defn- closed-fns
  "{i f} where argument i is a fn that holds no variable."
  [args]
  (into {} (keep-indexed (fn [i a]
                           (when (or (contains? #{:cfn :dfn} (head a))
                                     (and (= :fn (head a)) (empty? (t/vars a))))
                             [i a])))
        args))

(defn- ends?
  "Is a call of f shown to end, at arguments of types tys and the fns
  passed?  f is shown to end by its own code's calls of it; a fn passed
  that may come to call f would call it again apart from those."
  [ctx f tys fns]
  (let [{:keys [recursive? ends]} (get-in ctx [:defs f])]
    (and (if ends (ty/fit? tys ends) (not recursive?))
         (not (contains? (ends/reachable (:defs ctx) (mapcat ends/names-in (vals fns))) f)))))

(defn- under-way
  "The call of f now being judged that one like asked is the same as, or a
  narrower one than."
  [ctx {:keys [f tys counts fns]}]
  (first (filter #(and (= f (:f %)) (ty/fit? tys (:tys %)) (= fns (:fns %))
                       (every? (fn [[i j]] (= j (get counts i))) (:counts %)))
                 (get-in ctx [:asking :judging]))))

(defn- body-returns?
  "Does the body of the fn of call, asked at parameters vars, return?"
  [ctx {:keys [f counts fns] :as call} vars]
  (let [{:keys [params body]} (get-in ctx [:defs f])
        given (map-indexed (fn [i v]
                             (if-let [j (get counts i)]
                               [:call 'count (nth vars j)]
                               (get fns i v)))
                           vars)]
    (whole? (update-in ctx [:asking :judging] conj call) #{}
            (t/subst body (zipmap params given)) open-limit)))

(defn- fn-body-returns?
  "Does the code's f return at every value of the types of args, any that
  is a fn or the count of another being that?"
  [ctx f args]
  (let [{:keys [params body ends] :as d} (get-in ctx [:defs f])
        tys (mapv #(type-of ctx %) args)
        call {:f f :tys tys :counts (counts ctx args) :fns (closed-fns args)}
        judging (get-in ctx [:asking :judging])]
    (if-not (and body (= (count params) (count args))
                 (ty/vector-params-ok? d tys)
                 (ends? ctx f tys (:fns call)))
      false
      (if-let [same (under-way ctx call)]
        ;; one that comes back to itself, though by its code it never does,
        ;; is not shown to end
        (do (asking/lean! ctx same) (some? ends))
        (if (>= (count judging) deepest-judging)
          (do (asking/lean! ctx :deep) false)
          (asking/ask-body ctx {:q [:returns call] :tys tys :under-way judging :own call :otherwise false}
                           (fn [ctx vars] (boolean (body-returns? ctx call vars)))))))))

(defn- assumed-returns?
  "Is f one whose code is not read, but which is assumed to return at
  arguments of the types it declares, as args are?"
  [ctx f args]
  (let [params (get-in ctx [:sig-params f])]
    (when (and (nil? (:body (get-in ctx [:defs f]))) (get-in ctx [:trusted-rets f]) params
               (ty/fit? (map #(type-of ctx %) args) (map ty/plain params)))
      (asking/uses! ctx f)
      true)))

(defn- app-returns? [ctx calls f args depth]
  (let [{:keys [params body] :as d} (get-in ctx [:defs f])]
    (or (fn-body-returns? ctx f args)
        (assumed-returns? ctx f args)
        (and body (pos? depth) (= (count params) (count args))
             (ty/vector-params-ok? d (mapv #(type-of ctx %) args))
             (whole? ctx calls (t/subst body (zipmap params args)) (dec depth))))))

(defn- call-returns? [ctx calls [kind f & args :as t] depth]
  ;; the very term that ran: its arguments served it as they are, an
  ;; element of a lazy one that throws and all
  (or (and (= :call kind) (= 'not= f) (= 2 (count args))
           (call-returns? ctx calls [:call '= (first args) (second args)] depth))
      (and (seq calls) (contains? calls (opened ctx calls t depth))
           (ty/whole-type? (:tenv ctx) (type-of ctx t)))
      (and (every? #(or (contains? #{:fn :cfn} (head %)) (whole? ctx calls % depth)) args)
           (or (ran-whole? ctx calls 2 t depth)
               (if (= :call kind)
                 (core/returns? ctx f args #(fn-returns? ctx {:calls calls :depth depth :f %1 :tys %2 :coll %3}))
                 (app-returns? ctx calls f args depth))))))

(defn- applied-call-returns?
  "Does applying a computed core fn value f (hash-set, complement or comp)
  to args return?"
  [ctx {:keys [calls f args depth]}]
  (case (second f)
    hash-set (and (= 1 (count args)) (core/term-eq-safe? ctx (first args)))
    complement (and (= 3 (count f)) (whole? ctx calls (into [:ap (nth f 2)] args) depth))
    comp (let [fs (subvec f 2)]
           (cond (empty? fs) (= 1 (count args))
                 (= 1 (count fs)) (whole? ctx calls (into [:ap (first fs)] args) depth)
                 :else (whole? ctx calls
                               (reduce (fn [acc g] [:ap g acc]) (into [:ap (peek fs)] args) (rseq (pop fs)))
                               depth)))
    false))

(defn- applied-returns? [ctx calls [_ f & args :as t] depth]
  (and (every? #(whole? ctx calls % depth) (rest t))
       (or (ran-whole? ctx calls 1 t depth)
           (case (head f)
             :dfn (whole? ctx calls (into [:app (second f)] args) depth)
             :cfn (whole? ctx calls (into [:call (second f)] args) depth)
             :fn (and (= (count (second f)) (count args)) (pos? depth)
                      (whole? ctx calls (t/subst (nth f 2) (zipmap (second f) args)) (dec depth)))
             :lit (and (keyword? (second f)) (<= 1 (count args) 2)
                       (core/lookup-safe? ctx (type-of ctx (first args)) 'Keyword))
             :call (applied-call-returns? ctx {:calls calls :f f :args args :depth depth})
             false))))

(defn- if-returns? [ctx calls [_ c then else] depth]
  (and (whole? ctx calls c depth)
       (every? (fn [[ctx truth]] (whole? ctx (ran-here ctx calls) (if truth then else) depth))
               (infer/ways ctx (rw/normalize ctx c)))))

(defn- whole?
  "Does t return, with all its value holds, under ctx, wherever each of
  calls did?  A call is opened at most depth definitions deep."
  [ctx calls t depth]
  (let [ok? #(whole? ctx calls % depth)]
    (boolean
      (case (head t)
        (nil :lit :nil :enil :fn :cfn :dfn) true
        (:sq :le :ieq) (ok? (second t))
        :elems (and (core/readable-type? ctx (type-of ctx (second t))) (ok? (second t)))
        (:econs :eapp) (every? ok? (rest t))
        :lin (every? (comp ok? first) (nth t 2))
        :if (if-returns? ctx calls t depth)
        :ap (applied-returns? ctx calls t depth)
        (:call :app) (call-returns? ctx calls t depth)
        false))))

;; --- the questions a proof asks ------------------------------------------------------

(defn contracts-only
  "ctx without the induction hypotheses, and with no lemma but the
  contracts: what each fn gives, which its code was read to prove."
  [ctx]
  (let [contracts (vec (remove :law (:lemmas ctx)))]
    (assoc (rw/without-lemmas ctx)
           :asked nil :unfolded (atom #{}) :lemmas contracts
           :lemma-index (delay (k/index-rules contracts)))))

(defn- judged
  "Does law return under ctx, where calls, made by (ran ctx), ran?  What
  that stands on is noted for the proof to cite when it does.  One the
  rewriter cannot read within its fuel is not shown to."
  [ctx terms ran law]
  (let [[returns used] (asking/noting (asking/start ctx terms)
                                      (fn [ctx]
                                        (try (whole? ctx (ran ctx) law open-limit)
                                             (catch clojure.lang.ExceptionInfo e
                                               (if (::rw/fuel (ex-data e)) false (throw e))))))]
    (when returns (asking/note! ctx used))
    returns))

(defn instance-returns?
  "Does law, a lemma's or a hypothesis's at the arguments it is used at,
  its hypothesis and all, return where x, the term it rewrites, and ctx's
  facts did?  A fact of a test that nothing ran says nothing here."
  [ctx x law]
  (let [terms (cons x (remove (or (:unran-facts ctx) #{}) (keys (:facts ctx))))]
    (judged (contracts-only ctx) terms #(ran-in % terms) law)))

(defn goal-returns?
  "Does law return under ctx wherever each of calls did?"
  [ctx calls law]
  (judged ctx nil (constantly calls) law))
