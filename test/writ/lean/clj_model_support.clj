(ns writ.lean.clj-model-support
  "What the Clojure-model tests share: a session with the model and codecs installed, model ops
   evaluated by the kernel (in place of Ansatz's compiled model functions), and the adequacy
   harness: a model is translated, the kernel evaluates it on generated EDN, the same function
   runs on Jolt, and wherever the model answers the two must agree (strict =). That replaces
   Ansatz's clj-check, which ran the compiled model.

  Ported from the helpers of Ansatz's test/ansatz/clj_model*_test.clj and the faithfulness
  part of src/ansatz/clj_check.clj (Apache 2.0). See NOTICE."
  (:require [writ.lean.core :as a]
            [writ.lean.core-support :as cs]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.translate :as tr]
            [writ.lean.env :as env]
            [writ.lean.name :as name]))

(defn setup
  "A :once fixture: an isolated session (writ.lean.core-support) with the model and the
   scalar codecs installed."
  [f]
  (cs/isolated-session
   (fn []
     (binding [a/*verbose* false]
       (m/install-model!)
       (b/install-codecs!)
       (f)))))

(defn define-model!
  "Translate `impl-form` (a fn literal, or a symbol naming a defmodel/defn var, read in
   `ns-sym`) into the kernel definition `<kname>` : CljM.V → … → Option CljM.V, with no
   boundary types: for a model compared on EDN. `opts` as translate (:arity)."
  [kname impl-form ns-sym & [opts]]
  (m/install-model!)
  (let [source (b/model-source impl-form ns-sym)
        form (tr/model-defn (str kname) (:form source) (:ns source) nil opts)]
    (m/eval-forms! [form])
    {:name (str kname)
     :fixed (:clj-model/fixed (meta form)) :rest? (:clj-model/rest? (meta form))}))

(defn lookup [n] (env/lookup (a/env) (name/from-string (str n))))

(defn proves?
  "Does the statement `prop` (closed) prove with `tactics`?"
  [prop tactics]
  (try (binding [a/*verbose* false]
         (a/prove-theorem (gensym "clj-model-fact") '[] prop tactics))
       true
       (catch Throwable _ false)))

(defn- claim->edn [claim] (if claim (:some claim) :none))

(defn run-op
  "The kernel's answer of model op `k` on Clojure values `xs`: the value, or :none."
  [k & xs]
  (claim->edn (apply m/evaluate-op k xs)))

(defn chain
  "The surface term of the chain of the encoded `xs` (a variadic op's one argument)."
  [xs]
  (second (m/encode (vec xs))))

(defn run-args
  "Run a variadic model op (one chain of arguments)."
  [k & xs]
  (claim->edn (m/evaluate (list (symbol k) (chain xs)))))

;; ── Generated EDN ───────────────────────────────────────────────────────────────────────
;; As Ansatz's clj-check, without NaN and the infinities (no Float literal spells them; the
;; kernel computes every finite double through Init's Float model).

(def ^:private long-edges [0 1 -1 2 7 -7 Long/MAX_VALUE Long/MIN_VALUE])

;; integers past long range: Jolt's boxed arithmetic promotes to them, and the model computes on
;; them exactly
(def ^:private big-edges [9223372036854775808N -9223372036854775809N 18446744073709551616N
                          (- Long/MAX_VALUE 1) Long/MAX_VALUE Long/MIN_VALUE (inc' Long/MIN_VALUE) 0 -1 1])
(def ^:private double-edges [0.0 -0.0 1.5 -2.0 1.0E300])
(def ^:private string-edges ["" "a" "ab" "😀" " \t" "Ab/c"])
(def ^:private keyword-edges [:a :b :c :ns/k])

(defn big-map [] (zipmap (map #(keyword (str "k" %)) (range 10)) (range 10)))

(defn edn-edges
  "Edge values of an EDN generator kind: :any :int :big :nat :num :bool :string :key :map :coll :value,
   :ints, :intset, :kmap, :mixmap, :seqable, :double; [:vec k], [:pair a b], [:opt k]."
  [kind]
  (if (vector? kind)
    (let [[tag a b] kind]
      (case tag
        :vec (let [es (edn-edges a)] [[] [(first es)] (vec (take 3 es))])
        :pair (vec (for [x (take 3 (edn-edges a)) y (take 3 (edn-edges b))] [x y]))
        :opt (into [nil] (edn-edges a))))
    (case kind
      :double double-edges
      ;; hash sets: empty, a singleton, array-sized and past 8, in Jolt's hash order
      :intset [#{} #{5} #{1 2} #{1 2 3} #{-1 0 7} (set (range 9)) (set (range 3 15))]
      :ints [nil [] () [1 2 3] '(3 1 2) [2 2 1] [Long/MAX_VALUE 1] #{1 2 3} #{} (map inc [0 1 2]) (range 3) [-1]]
      :kmap [{} {:a 1} {:a 1 :b 2} {:b 2 :a 1 :c 3} {:a Long/MAX_VALUE :b 1} (big-map)]
      :mixmap [{} {:b 2 :a 1 :c 3} (zipmap [:i :h :g :f :e :d :c :b :a] (range 9)) (big-map)
               (zipmap (map #(keyword (str (char (+ 97 %)))) (range 12)) (range 12))]
      :seqable (into (edn-edges :coll) ["" "ab" "😀" [1 2 3] #{:a :b :c} (big-map)])
      :int long-edges
      :big big-edges
      :nat [0 1 2 7 Long/MAX_VALUE]
      :num (into long-edges double-edges)
      :bool [false true]
      :string string-edges
      :key (into keyword-edges [0 1 "a" nil])
      :map [{} {:a 1} {:a 1 :b 2} {:a Long/MAX_VALUE :b 1} {:a "x" :b 1} (hash-map :a 1 :b 2) (big-map)]
      :coll [nil [] () {} #{} [1 2] '(1 2) {:a 1} #{1 2} (map inc [0 1])]
      :value [nil {:a 1 :b 2} {:a 1} {:a Long/MAX_VALUE :b 1} {:a -3 :b 1.5} {:a "x" :b 1} {} [1 2]
              {:b 2 :a 1 :c [1]} true 3 "s" :k #{1}]
      :any [nil true false 0 1 -1 Long/MAX_VALUE Long/MIN_VALUE 0.0 -0.0 1.5 ""
            "😀" :a :ns/k 'sym \a () '(1 2) [] [1 2] {} {:a 1 :b 2} (hash-map :a 1 :b 2)
            (big-map) #{} #{1 2} (map inc [0 1])])))

(defn random-edn
  "A random EDN value of `kind` from `rng`, nested at most `depth` deep."
  [^java.util.Random rng kind depth]
  (let [pick (fn [xs] (nth xs (.nextInt rng (count xs))))
        small-int (fn [] (long (- (.nextInt rng 41) 20)))
        sub (fn [k] (random-edn rng k (dec depth)))]
    (if (vector? kind)
      (let [[tag a b] kind]
        (case tag
          :vec (vec (repeatedly (.nextInt rng 4) #(random-edn rng a 0)))
          :pair [(random-edn rng a 0) (random-edn rng b 0)]
          :opt (when (.nextBoolean rng) (random-edn rng a 0))))
      (case kind
        :double (random-edn rng :num 0)
        :int (if (zero? (.nextInt rng 5)) (pick long-edges) (small-int))
        ;; near and past either end of long range, or small
        :big (case (.nextInt rng 3)
               0 (+' Long/MAX_VALUE (small-int))
               1 (+' Long/MIN_VALUE (small-int))
               (*' (small-int) 9223372036854775807))
        :nat (if (zero? (.nextInt rng 5)) (pick [0 Long/MAX_VALUE]) (long (.nextInt rng 40)))
        :num (case (.nextInt rng 3) 0 (pick double-edges) 1 (* 10.0 (- (.nextDouble rng) 0.5)) (random-edn rng :int 0))
        :bool (.nextBoolean rng)
        :intset (set (repeatedly (.nextInt rng 11) #(long (- (.nextInt rng 41) 20))))
        :ints (let [xs (repeatedly (.nextInt rng 5) #(random-edn rng :int 0))]
                (case (.nextInt rng 5) 0 (vec xs) 1 (apply list xs) 2 (set xs) 3 (map identity xs) (vec (map #(mod % 5) xs))))
        :kmap (let [n (if (zero? (.nextInt rng 6)) (+ 9 (.nextInt rng 3)) (.nextInt rng 5))]
                (into {} (map (fn [i] [(keyword (str (char (+ 97 i)))) (random-edn rng :int 0)]) (range n))))
        :mixmap (let [n (if (.nextBoolean rng) (.nextInt rng 5) (+ 9 (.nextInt rng 4)))]
                  (into {} (map (fn [i] [(keyword (str (char (+ 97 i)))) (random-edn rng :int 0)])
                                (take n (sort-by (fn [_] (.nextInt rng)) (range 14))))))
        :seqable (case (.nextInt rng 3) 0 (random-edn rng :string 0) 1 (random-edn rng :ints 0) (random-edn rng :coll depth))
        :string (pick (into string-edges ["b" "abc"]))
        :key (pick (into keyword-edges [0 1 2 "a"]))
        :map (let [n (if (zero? (.nextInt rng 8)) (+ 9 (.nextInt rng 3)) (.nextInt rng 4))
                   vk (if (pos? depth) :any :int)]
               (into {} (repeatedly n #(vector (random-edn rng :key 0) (sub vk)))))
        :value (case (.nextInt rng 6)
                 0 (pick [nil true false "s" :k])
                 1 (random-edn rng :int 0)
                 2 (vec (repeatedly (.nextInt rng 3) #(sub :value)))
                 (into {} (for [k [:a :b :c] :when (< (.nextInt rng 10) 7)]
                            [k (if (or (zero? depth) (< (.nextInt rng 10) 7)) (random-edn rng :int 0) (sub :value))])))
        :coll (case (.nextInt rng 5)
                0 nil
                1 (vec (repeatedly (.nextInt rng 4) #(sub :any)))
                2 (random-edn rng :map depth)
                3 (set (repeatedly (.nextInt rng 3) #(random-edn rng :key 0)))
                (apply list (repeatedly (.nextInt rng 3) #(sub :any))))
        :any (case (.nextInt rng 8)
               0 nil
               1 (.nextBoolean rng)
               2 (random-edn rng :num 0)
               3 (random-edn rng :string 0)
               4 (random-edn rng :key 0)
               5 (if (pos? depth) (random-edn rng :coll depth) (pick [[] {} #{}]))
               6 (random-edn rng :int 0)
               (pick [\a 'sym (map inc [0 1])]))))))

(defn gen-edn-inputs
  "Argument tuples for generator `kinds`: the product of the edges (at most `max-edges`, spread
   evenly over the product where Ansatz took its first 200), then `n-random` random tuples from
   a generator seeded with `seed`. The kernel evaluates each call, so the counts are smaller
   than Ansatz's (200 and 60)."
  [kinds & {:keys [seed n-random max-edges] :or {seed 42 n-random 20 max-edges 60}}]
  (let [rng (java.util.Random. (long seed))
        product (vec (reduce (fn [acc k] (for [xs acc x (edn-edges k)] (conj xs x))) [[]] kinds))
        n (count product)
        edges (if (<= n max-edges) product (mapv #(product (quot (* % n) max-edges)) (range max-edges)))]
    (vec (concat edges
                 (repeatedly n-random (fn [] (mapv #(random-edn rng % 2) kinds)))))))

(defn outside-domain?
  "Does an input hold a hash map of at most 8 entries? The model reads a small map as an array
   map (insertion order = iteration order, as for literals, assoc and into)."
  [x]
  (cond (instance? clojure.lang.PersistentHashMap x) (or (<= (count x) 8) (some outside-domain? (mapcat identity x)))
        (map? x) (some outside-domain? (mapcat identity x))
        (coll? x) (some outside-domain? x)
        :else false))

;; ── Faithfulness: the kernel's model against Jolt ───────────────────────────────────────

(defn- realize!
  "Realize a result (a lazy seq may throw when realized), refusing one over 100000 elements."
  [x]
  (let [budget (volatile! 100000)]
    (letfn [(walk [x]
              (when (neg? (vswap! budget dec)) (throw (ex-info "result too large to compare" {})))
              (cond (map? x) (run! (fn [[k v]] (walk k) (walk v)) x)
                    (coll? x) (run! walk x)))]
      (walk x)
      x)))

(defn model-call
  "The kernel's answer of the model `kname` ({:clj-model/fixed :clj-model/rest?} `arity`) on
   Clojure values `args`: {:some edn}, nil (no claim) or ::double (a double result)."
  [kname arity args]
  (m/evaluate (list* (symbol kname) (tr/pack-args arity (map m/encode args)))))

(defn verdict
  "Classify one call: the model's claim against Jolt's outcome ({:v x} or {:ex t}). Boxed
   arithmetic on Jolt promotes past long range to a BigInt and the model computes it exactly,
   so a promoted result is a claim like any other: it must agree."
  ([claim c] (verdict claim c nil))
  ([claim c _args]
   (cond (nil? claim) (if (contains? c :v) :no-claim :throws)
         (and (contains? c :v) (m/strict= (:some claim) (:v c))) :agree
         :else :model-bug)))

(defn faithfulness
  "Run the model `kname` and the Jolt function `clj-f` on `inputs` (those inside the domain)."
  [kname arity clj-f inputs]
  (let [results (mapv (fn [args]
                        (let [claim (model-call kname arity args)
                              c (try {:v (realize! (apply clj-f args))} (catch Throwable t {:ex t}))]
                          {:verdict (verdict claim c args) :args args
                           :model (if (map? claim) (:some claim) :none)
                           :jolt (if (contains? c :v) (:v c) {:threw (ex-message (:ex c))})}))
                      (remove outside-domain? inputs))]
    {:counts (merge {:agree 0 :throws 0 :no-claim 0 :model-bug 0} (frequencies (map :verdict results)))
     :model-bugs (vec (take 5 (filter #(= :model-bug (:verdict %)) results)))
     :no-claims (vec (take 3 (filter #(= :no-claim (:verdict %)) results)))}))

(def ^:private scratch-ns 'writ.lean.clj-model-support.rows)

(defn the-scratch-ns []
  (or (find-ns scratch-ns)
      (let [n (create-ns scratch-ns)] (binding [*ns* n] (refer-clojure)) n)))

(defn- row-kernel-name [id]
  (str "cljrow." (namespace id) "." (clojure.string/replace (name id) #"[^A-Za-z0-9]" "_") ".clj"))

(defn run-model-row
  "Run one row of the model contract: translate `(fn [params…] form)` into the model, then
   compare the kernel's evaluation with Jolt on generated EDN."
  [{:keys [id params form]} & {:keys [seed n-random max-edges] :or {n-random 20 max-edges 60}}]
  (m/install-model!)
  (let [fn-form (list 'fn (mapv first params) form)
        kname (row-kernel-name id)
        model-form (tr/model-defn kname fn-form (ns-name (the-scratch-ns)) nil)
        _ (when-not (lookup kname) (m/eval-forms! [model-form]))
        clj-f (binding [*ns* (the-scratch-ns)] (eval fn-form))
        inputs (gen-edn-inputs (map second params) :seed (or seed (hash id)) :n-random n-random :max-edges max-edges)]
    (assoc (faithfulness kname (meta model-form) clj-f inputs) :id id)))

(defn model-row-verdict
  "Does a model-row result pass? No model bug, at least one agreeing call, and no more
   no-claims than `:max-no-claim` (a fraction of the calls where Jolt returned)."
  [row {:keys [counts] :as result}]
  (let [{:keys [agree no-claim model-bug]} counts
        returned (+ agree no-claim)
        frac (if (pos? returned) (/ no-claim (double returned)) 0.0)
        limit (:max-no-claim row 0.0)]
    {:ok? (and (zero? model-bug) (pos? agree) (<= frac limit))
     :why (str "counts " counts " no-claim fraction " (format "%.2f" frac) " (max " limit ")"
               (when (seq (:model-bugs result)) (str " model bugs " (pr-str (:model-bugs result))))
               (when (> frac limit) (str " no-claims " (pr-str (:no-claims result)))))}))

(defn check-model
  "Faithfulness of the modelled function `f` (boundary/define-modelled!) against the Jolt
   function `clj-f` on `inputs` (argument tuples of Clojure values, passed as they are)."
  [f clj-f inputs]
  (let [{:keys [model-name arity]} (b/info f)]
    (faithfulness model-name arity clj-f inputs)))

(defn faithful?
  "No model bug and at least one agreeing call."
  [{:keys [counts]}]
  (and (zero? (:model-bug counts)) (pos? (:agree counts))))
