(ns writ.lean.clj-core-conformance-test
  "The clojure.core contract table (writ.lean.clj-core-contract-rows) against writ's Init: every
   row's form is defined with a/defn, the kernel evaluates it on generated inputs, and Jolt
   runs the same form; they must agree. Ansatz ran the compiled a/defn instead (writ has no
   code generation). A row's :expect is today's status; :diverges rows are strict expected
   failures. Rows whose constants Init lacks, or declares without a model, are skipped. Ansatz's runtime representation
   tests (Option boxes, the :tagged representation) are left out with the runtime.

  Ported from Ansatz's test/ansatz/clj_core_conformance_test.clj and the row runner of
  src/ansatz/clj_check.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.string :as str]
            [writ.lean.core :as a]
            [writ.lean.core-support :as cs]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-core-contract-rows :as contract]))

(def ^:private scratch-ns 'writ.lean.clj-core-conformance-test.rows)

(defn- the-scratch-ns []
  (or (find-ns scratch-ns)
      (let [n (create-ns scratch-ns)] (binding [*ns* n] (refer-clojure)) n)))

(defn- eval-in [form] (binding [*ns* (the-scratch-ns)] (eval form)))

(defn- root-message [^Throwable t]
  (ex-message (last (take-while some? (iterate ex-cause t)))))

(defn- row-kernel-name [id]
  (symbol (str "cc_" (str/replace (str (namespace id) "_" (name id)) #"[^A-Za-z0-9_]" "_"))))

;; ── Inputs ──────────────────────────────────────────────────────────────────────────────
;; As Ansatz's clj-check, without NaN and the infinities (no Float literal spells them).

(defn- edges [ty]
  (let [head (if (seq? ty) (first ty) ty)]
    (case head
      Nat [0 1 2 3 7]
      Int [0 1 -1 2 -2 7 -7]
      Float [0.0 -0.0 1.0 -1.0 2.0 -2.0 2.5 -7.5 7.0 0.1]
      Bool [false true]
      String ["" "a" "ab" "b"]
      List (let [es (edges (second ty))]
             (into [[] [(first es)]] (when (second es) [[(second es) (first es)] [(first es) (second es) (first es)]])))
      Option (into [nil] (take 3 (edges (second ty))))
      Prod (vec (for [x (take 3 (edges (nth ty 1))) y (take 3 (edges (nth ty 2)))] [x y]))
      CcPoint [{:x 0 :y 1} {:x 1 :y 2} {:x 2 :y 3}])))

(defn- random-value [^java.util.Random rng ty]
  (let [head (if (seq? ty) (first ty) ty)]
    (case head
      Nat (long (.nextInt rng 41))
      Int (long (- (.nextInt rng 81) 40))
      Float (case (.nextInt rng 4) 0 (double (- (.nextInt rng 41) 20)) (* 100.0 (- (.nextDouble rng) 0.5)))
      Bool (.nextBoolean rng)
      String (apply str (repeatedly (.nextInt rng 4) #(nth [\a \b \c] (.nextInt rng 3))))
      List (vec (repeatedly (.nextInt rng 5) #(random-value rng (second ty))))
      Option (when (.nextBoolean rng) (random-value rng (second ty)))
      Prod [(random-value rng (nth ty 1)) (random-value rng (nth ty 2))]
      CcPoint {:x (long (.nextInt rng 41)) :y (long (.nextInt rng 41))})))

(defn- gen-inputs [types seed & {:keys [n-random max-edges] :or {n-random 12 max-edges 40}}]
  (let [rng (java.util.Random. (long seed))
        product (vec (reduce (fn [acc t] (for [xs acc x (edges t)] (conj xs x))) [[]] types))
        n (count product)
        es (if (<= n max-edges) product (mapv #(product (quot (* % n) max-edges)) (range max-edges)))]
    (into es (repeatedly n-random (fn [] (mapv #(random-value rng %) types))))))

;; ── Agreement ───────────────────────────────────────────────────────────────────────────

(defn agree?
  "Do Jolt's result `c` and the kernel's `r` of type `ty` agree? Integers compare across
   Long/BigInt, doubles numerically with NaN equal to NaN, sequences element by element (nil
   and the empty sequence are the same value), Option by presence and then by value."
  [ty c r]
  (let [head (if (seq? ty) (first ty) ty)]
    (case head
      (Nat Int) (and (integer? c) (integer? r) (== c r))
      Float (and (double? c) (double? r) (or (and (Double/isNaN c) (Double/isNaN r)) (== c r)))
      List (and (or (nil? c) (sequential? c)) (or (nil? r) (sequential? r))
                (= (count c) (count r))
                (every? true? (map #(agree? (second ty) %1 %2) c r)))
      Option (if (or (nil? c) (nil? r)) (and (nil? c) (nil? r)) (agree? (second ty) c r))
      (= c r))))

;; ── Running a row ───────────────────────────────────────────────────────────────────────

(defn- define-row! [{:keys [id params ret form lean?]}]
  (let [kname (row-kernel-name id)
        binders (vec (mapcat (fn [[p t]] [p :- t]) params))]
    (binding [a/*verbose* false]
      (eval-in (list 'writ.lean.core/defn (cond-> kname lean? (vary-meta assoc :lean true)) binders ret form)))
    kname))

(defn- classify-call [clj-f kname {:keys [params ret]} args]
  (let [c (try {:v (apply clj-f args)} (catch Throwable t {:ex t}))
        r (when-not (:ex c)
            (try {:v (m/evaluate-typed (list* kname (map (fn [x [_ t]] (m/encode-typed x t)) args params)) ret)}
                 (catch Throwable t {:ex t})))]
    (cond (:ex c) {:class :clj-throws}
          (:ex r) {:class :kernel-throws :args args :clojure (:v c) :error (ex-message (:ex r))}
          (agree? ret (:v c) (:v r)) {:class :agree}
          :else {:class :diverge :args args :clojure (:v c) :kernel (:v r)})))

(defn- missing-constants
  "The constants of `required` the kernel cannot compute with: absent, or opaque (writ's Init
   declares Float.floor without a model, so the Float quot/rem/mod rows are skipped)."
  [required]
  (vec (remove #(let [ci (env/lookup (a/env) (name/from-string %))] (and ci (not= :opaque (:kind ci))))
               (sort required))))

(defn run-row [row]
  (let [missing (missing-constants (:requires row #{}))]
    (if (seq missing)
      {:id (:id row) :status :skipped :missing missing}
      (let [kname (row-kernel-name (:id row))
            defined (if (env/lookup (a/env) (name/from-string (str kname)))
                      {:kname kname}
                      (try {:kname (define-row! row)} (catch Throwable t {:refused t})))]
        (if-let [t (:refused defined)]
          {:id (:id row) :status :refused :error (root-message t)
           :data (let [datas (keep ex-data (take-while some? (iterate ex-cause t)))]
                   (or (first (filter :reason datas)) (first datas)))}
          (let [clj-f (eval-in (list 'fn (mapv first (:params row)) (:form row)))
                domain (when-let [d (:domain row)] (eval-in d))
                inputs (cond->> (gen-inputs (map second (:params row)) (hash (:id row)))
                         domain (filter #(apply domain %)))
                results (mapv #(classify-call clj-f (:kname defined) row %) inputs)]
            {:id (:id row) :status :ran
             :counts (frequencies (map :class results))
             :witnesses (vec (take 3 (filter #(#{:diverge :kernel-throws} (:class %)) results)))}))))))

(defn row-verdict [row {:keys [status counts] :as result}]
  (let [bad (+ (get counts :diverge 0) (get counts :kernel-throws 0))]
    (case status
      :skipped {:ok? true :why (str "skipped: missing " (:missing result))}
      :refused (if (= :refuse (:expect row))
                 (if-let [reason (:reason row)]
                   {:ok? (= reason (get-in result [:data :reason]))
                    :why (str "refused with " (pr-str (get-in result [:data :reason]))
                              ", expected reason " reason ": " (:error result))}
                   {:ok? true :why "refused"})
                 {:ok? false :why (str "expected " (:expect row) " but the definition was refused: " (:error result))})
      :ran (case (:expect row)
             (:agree :domain) {:ok? (and (zero? bad) (pos? (get counts :agree 0)))
                               :why (str "counts " counts " witnesses " (:witnesses result))}
             :diverges {:ok? (pos? (get counts :diverge 0))
                        :why (str "expected a divergence (a fix must flip this row), counts " counts)}
             :refuse {:ok? false :why (str "expected a refusal but the definition was accepted, counts "
                                           counts " witnesses " (:witnesses result))}))))

(defn- setup [f]
  (cs/isolated-session
   (fn []
     (binding [a/*verbose* false]
       (doseq [form contract/setup-forms] (eval-in form))
       (f)))))

(use-fixtures :once setup)

(defn- check-group [group]
  (doseq [row contract/rows :when (= group (:group row))]
    (let [result (run-row row)
          {:keys [ok? why]} (row-verdict row result)]
      (testing (str (:id row) " " (pr-str (:form row)))
        (is ok? (str (:id row) ": " why))))))

(deftest arithmetic (check-group :arithmetic))
(deftest comparison (check-group :comparison))
(deftest control (check-group :control))
(deftest nil-checks (check-group :nil))
(deftest bodies (check-group :bodies))
(deftest data (check-group :data))

(deftest the-harness-finds-the-known-divergence
  (testing "Nat subtraction under ^:lean: a witness with b > a"
    (let [row (first (filter #(= :sub/nat-lean (:id %)) contract/rows))
          {:keys [witnesses]} (run-row row)
          {:keys [args clojure kernel]} (first witnesses)]
      (is (< (first args) (second args)))
      (is (neg? clojure))
      (is (zero? kernel)))))

(deftest results-agree-across-representations
  (is (agree? 'Nat 3 3N))
  (is (agree? 'Float Double/NaN Double/NaN))
  (is (not (agree? 'Float 0.5 0.25)))
  (is (agree? '(List Nat) nil ()))
  (is (not (agree? '(List Nat) [1] [1 2]))))
