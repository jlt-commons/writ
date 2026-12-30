(ns writ.lean.clj-model-throws-test
  "Throw mode (writ.lean.clj-model.throws): functions translated to `CljM.R` (ret v | thr | nc)
   are evaluated by writ's kernel and run on Jolt. Adequacy: wherever the model says `thr`
   Jolt throws, and wherever it says `ret v` Jolt returns v (strict =); `nc` is no claim."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.walk :as walk]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.callees :as callees]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model.throws :as th]
            [writ.lean.clj-model.translate :as tr]
            [writ.lean.clj-model-support :as s]
            [writ.spec]
            [writ.spec-demo.ref]
            [writ.spec-demo.kernel-throws :as kt]))

(use-fixtures :once (fn [f] (s/setup (fn [] (th/install!) (f)))))

(def ^:private this-ns 'writ.lean.clj-model-throws-test)

(defonce ^:private counter (atom 0))

(defn- model!
  "Define the throw-mode model of fn `form` (CljM.V → … → CljM.R); its kernel name."
  [form]
  (let [nm (str "thr_test_" (swap! counter inc))
        {:keys [params body]} (binding [callees/*find-source* kl/find-source]
                                (tr/translate form this-ns nil {:mode :throw}))]
    (m/eval-forms! [(list 'writ.lean.core/defn (symbol nm) (vec (mapcat (fn [p] [p :- 'CljM.V]) params))
                          'CljM.R body)])
    nm))

(defn- jolt-run [f args]
  (try {:value (let [v (apply f args)] (walk/postwalk identity v) (if (seq? v) (doall v) v))}
       (catch Throwable t {:threw t})))

(defn- run
  "The model of `form` and Jolt on each argument tuple: {:ret n :thr n :nc n :bad [...]}."
  [form tuples]
  (let [nm (model! form)
        f (binding [*ns* (the-ns this-ns)] (eval form))]
    (reduce (fn [acc args]
              (let [o (th/evaluate (list* (symbol nm) (map m/encode args)))
                    j (jolt-run f args)
                    k (if (map? o) :ret o)
                    ok? (case k
                          :nc true
                          :thr (contains? j :threw)
                          :ret (and (contains? j :value) (m/strict= (:ret o) (:value j))))]
                (cond-> (update acc k inc)
                  (not ok?) (update :bad conj {:args args :model o :jolt (if (:threw j) :threw (:value j))}))))
            {:ret 0 :thr 0 :nc 0 :bad []} tuples)))

(def ^:private values
  "Every kind of value, and integers at the edges of int and long range and past them."
  [nil true 0 1 -1 1.5 \a "ab" :k 'sy [1 2] '(1 2) (map inc [1 2]) {:a 1} #{1} (first {:a 1})
   2147483647 2147483648 -2147483649 Long/MAX_VALUE 9223372036854775808N -9223372036854775809N])

(deftest arithmetic-and-comparisons-throw-on-a-non-number
  (doseq [op '[+ - * < <= > >=]]
    (let [r (run (list 'fn '[a b] (list op 'a 'b)) (for [a values b values] [a b]))]
      (is (= [] (:bad r)) (str op))
      (is (pos? (:thr r)) (str op))
      (is (pos? (:ret r)) (str op " (BigInt-range values compute exactly)"))))
  (doseq [op '[inc dec - zero? pos? neg? count]]
    (let [r (run (list 'fn '[a] (list op 'a)) (map vector values))]
      (is (= [] (:bad r)) (str op))
      (is (pos? (:thr r)) (str op))
      (is (pos? (:ret r)) (str op)))))

(deftest nth-throws-outside-the-collection
  (let [colls [nil [] [1 2] '(1 2) (map inc [1 2]) (seq #{1 2}) "ab" "😀x" {:a 1} #{1} (first {:a 1}) 5 :k true 1.5 \a]
        idxs [-1 0 1 2 3 2147483647 2147483648 -2147483649 Long/MAX_VALUE 9223372036854775808N nil 1.5 :k]
        r (run '(fn [v i] (nth v i)) (for [v colls i idxs] [v i]))]
    (is (= [] (:bad r)))
    (is (< 30 (:thr r)) "a negative index, an index = count, past int range, a map, a number")
    (is (< 8 (:ret r)))
    (testing "the edge cases themselves"
      (let [nm (model! '(fn [v i] (nth v i)))
            ev (fn [& args] (th/evaluate (list* (symbol nm) (map m/encode args))))]
        (is (= :thr (ev [1 2] -1)))
        (is (= :thr (ev [1 2] 2)))
        (is (= {:ret 2} (ev [1 2] 1)))
        (is (= :thr (ev nil 2147483648)) "nil past int range: Jolt's index overflows")
        (is (= {:ret nil} (ev nil 5)))
        (is (= :thr (ev [1 2] 9223372036854775808N)))
        (is (= :thr (ev [1 2] nil)) "a nil index throws")
        (is (= :thr (ev nil nil)) "a nil index throws on nil too")
        (is (not= :thr (ev nil :k)) "nil takes any other index")
        (is (= :thr (ev [1 2] :k)) "a keyword index throws")
        (is (= :thr (ev "ab" "a")))
        (is (= :nc (ev [1 2] 1.5)) "a double is truncated: no claim")))))

(deftest seq-throws-on-a-scalar
  (doseq [op '[seq first rest next second last empty? vec set reverse distinct frequencies sort keys vals]]
    (let [r (run (list 'fn '[a] (list op 'a)) (map vector (concat values [false "" [] () {} #{}])))]
      (is (= [] (:bad r)) (str op))
      ;; distinct is lazy: its throw comes when the seq is realised
      (is (= (if (= 'distinct op) 0 15) (:thr r)) (str op ": booleans, numbers, chars, keywords and symbols"))
      (is (pos? (:ret r)) (str op)))))

(deftest invoking-a-value
  (let [fs [nil true 0 1.5 \a "ab" :k 'sy [1 2] [] '(1 2) (map inc [1 2]) {:a 1} #{1} (first {:a 1})]
        xs [nil 0 1 2 -1 2147483648 1.5 :a :k "ab" [0]]]
    (testing "one argument: nil, booleans, numbers, chars, strings and seqs are no function; a
              vector throws outside its integer indexes"
      (let [r (run '(fn [f x] (f x)) (for [f fs x xs] [f x]))]
        (is (= [] (:bad r)))
        (is (< 100 (:thr r)))
        (is (< 30 (:ret r)))))
    (testing "two arguments: only keywords, symbols and maps"
      (let [r (run '(fn [f x] (f x nil)) (for [f fs x xs] [f x]))]
        (is (= [] (:bad r)))
        (is (= (* 12 (count xs)) (:thr r)))))
    (testing "no value takes 0 or 3 arguments"
      (is (= [] (:bad (run '(fn [f] (f)) (map vector fs)))))
      (is (= (count fs) (:thr (run '(fn [f] (f)) (map vector fs)))))
      (is (= (count fs) (:thr (run '(fn [f] (f 1 2 3)) (map vector fs))))))
    (testing "a keyword in function position with the wrong arity"
      (is (= 2 (:thr (run '(fn [m] (:k m 1 2)) [[{}] [nil]]))))
      (is (= 1 (:thr (run '(fn [m] (:k)) [[{}]])))))
    (testing "get never throws"
      (let [r (run '(fn [m k] (get m k)) (for [m fs k xs] [m k]))]
        (is (= [] (:bad r)))
        (is (= 0 (:thr r)))))))

(deftest throw-case-and-arity
  (testing "throw: an ex-info whose data cannot be a writ error is a throw"
    (let [r (run '(fn [n] (if (< n 0) (throw (ex-info "negative" {:n n})) n)) (map vector values))]
      (is (= [] (:bad r)))
      (is (= 15 (:thr r)) "three negatives, twelve non-numbers (< throws)")))
  (testing "data that may hold :writ/error: no claim where it does"
    (let [nm (model! '(fn [x] (throw (ex-info "w" {:writ/error x}))))
          ev #(th/evaluate (list (symbol nm) (m/encode %)))]
      (is (= :nc (ev true)))
      (is (= :thr (ev nil)))))
  (testing "a value thrown as it is"
    (is (= [] (:bad (run '(fn [x] (throw x)) (map vector [nil 1 "s"]))))))
  (testing "a seq destructured as a map (keyword arguments) is no claim, not a throw"
    (let [r (run '(fn [v] (let [{:keys [a]} v] a)) [[(list :a 1)] [{:a 2}]])]
      (is (= [] (:bad r)))
      (is (= [1 0 1] [(:ret r) (:thr r) (:nc r)]))))
  (testing "case with no matching clause"
    (let [r (run '(fn [x] (case x 1 :a 2 :b)) (map vector [1 2 3 nil "a"]))]
      (is (= [] (:bad r)))
      (is (= [2 3] [(:ret r) (:thr r)]))))
  (testing "a fn literal called with an arity it lacks"
    (let [r (run '(fn [x] ((fn [a b] a) x)) [[1]])]
      (is (= [] (:bad r)))
      (is (= 1 (:thr r))))))

(deftest throws-q-and-callees
  (testing "throws? is ret true where the model shows a throw, ret false where it returns"
    (let [r (run '(fn [v i] (writ.spec/throws? (writ.spec-demo.ref/at v i)))
                 (for [v [[] [1 2] '(1)] i [-1 0 1 2 2147483648]] [v i]))]
      (is (= [] (:bad r)))
      (is (= 15 (:ret r)) "a callee's twin in throw mode: every case answered")))
  (testing "a callee that throws"
    (let [r (run '(fn [x] (writ.spec/throws? (writ.spec-demo.kernel-throws/non-neg x))) (map vector [-1 0 5 nil]))]
      (is (= [] (:bad r)))
      (is (= 4 (:ret r)) "nil throws in <")))
  (testing "a throw inside a callback of an eager op is a throw"
    (let [r (run '(fn [xs] (mapv inc xs)) [[[1 nil]] [[1 2]]])]
      (is (= [] (:bad r)))
      (is (= [1 1] [(:ret r) (:thr r)]))))
  (testing "a throw inside recursion is a throw"
    (let [r (run '(fn [n] (loop [i n] (if (< i 0) (throw (ex-info "x" {})) (if (zero? i) :done (recur (dec i))))))
                 (map vector [3 -1]))]
      (is (= [] (:bad r)))
      (is (= [1 1] [(:ret r) (:thr r)])))))

(def ^:private colls
  "Collections to call back over: empty, a throw on the first, the last or no element, ordered
   and not, a scalar."
  [[] '() nil [1 2 3] [1 2 -3] [-1 2 3] '(1 -2 3) [1 nil 3] #{1 2} #{1 -2} {:a 1} 5 :k "ab"])

(deftest callbacks-of-eager-ops
  (doseq [form '[(fn [xs] (mapv kt/non-neg xs))
                 (fn [xs] (filterv (fn [x] (pos? (kt/non-neg x))) xs))
                 (fn [xs] (reduce (fn [a x] (+ a (kt/non-neg x))) 0 xs))
                 (fn [xs] (reduce (fn [a x] (+ a (kt/non-neg x))) xs))
                 (fn [xs] (reduce + xs))
                 (fn [xs] (some (fn [x] (> (kt/non-neg x) 1)) xs))
                 (fn [xs] (every? (fn [x] (< (kt/non-neg x) 3)) xs))
                 (fn [xs] (not-any? (fn [x] (> (kt/non-neg x) 1)) xs))
                 (fn [xs] (group-by kt/non-neg xs))
                 (fn [xs] (mapv (fn [x] (if (neg? x) (throw (ex-info "x" {})) (inc x))) xs))]]
    (let [r (run form (map vector colls))]
      (is (= [] (:bad r)) (pr-str form))
      (is (pos? (:thr r)) (pr-str form))
      (is (pos? (:ret r)) (pr-str form))))
  (testing "the edge cases themselves"
    (let [ev (fn [form & args] (th/evaluate (list* (symbol (model! form)) (map m/encode args))))]
      (is (= {:ret []} (ev '(fn [xs] (mapv kt/non-neg xs)) [])) "an empty collection calls nothing")
      (is (= :thr (ev '(fn [xs] (mapv kt/non-neg xs)) [1 2 -3])) "a throw on the last element only")
      (is (= {:ret 2} (ev '(fn [xs] (some (fn [x] (when (> (kt/non-neg x) 1) x)) xs)) [1 2 -3]))
          "some stops before the throwing element")
      (is (= {:ret false} (ev '(fn [xs] (every? (fn [x] (< (kt/non-neg x) 2)) xs)) [1 2 -3]))
          "every? stops before the throwing element")
      (is (= :thr (ev '(fn [xs] (some (fn [x] (when (> (kt/non-neg x) 1) x)) xs)) [1 -2 3])))
      (is (= :nc (ev '(fn [xs] (some (fn [x] (when (> (kt/non-neg x) 1) x)) xs)) #{1 -2}))
          "a hash set: the order Jolt calls in is unknown")
      (is (= :thr (ev '(fn [xs] (reduce (fn [a b] a) xs)) [])) "reduce calls f with no arguments on ()")
      (is (= {:ret 1} (ev '(fn [xs] (reduce (fn [a b] a) xs)) [1])) "and not at all on one element")
      (is (= :thr (ev '(fn [xs] (mapv inc xs)) 5)) "a scalar is no collection"))))

(deftest callbacks-of-lazy-ops
  (testing "realised in full by throws?, a lazy op throws where a callback does"
    (doseq [form '[(fn [xs] (writ.spec/throws? (map kt/non-neg xs)))
                   (fn [xs] (writ.spec/throws? (filter (fn [x] (pos? (kt/non-neg x))) xs)))
                   (fn [xs] (writ.spec/throws? (remove (fn [x] (pos? (kt/non-neg x))) xs)))
                   (fn [xs] (writ.spec/throws? (keep (fn [x] (when (pos? (kt/non-neg x)) x)) xs)))
                   (fn [xs] (writ.spec/throws? (->> xs (map kt/non-neg))))
                   (fn [xs] (writ.spec/throws? (let [n (count xs)] (if (pos? n) (map kt/non-neg xs) []))))]]
      (let [r (run form (map vector colls))]
        (is (= [] (:bad r)) (pr-str form))
        (is (zero? (:thr r)) "throws? answers")
        (is (< 10 (:ret r)) (pr-str form))
        (is (some #(= {:ret true} (th/evaluate (list (symbol (model! form)) (m/encode %)))) colls)))))
  (testing "a lazy result not realised in full: no claim where a callback throws (Jolt realises
            a chunk of 32 from a vector, one element from a list)"
    (let [r (run '(fn [xs] (first (map kt/non-neg xs))) (map vector (concat colls [(vec (range -1 40)) (vec (cons 1 (range -1 -40 -1)))])))]
      (is (= [] (:bad r)))
      (is (zero? (:thr r)))
      (is (pos? (:nc r)))
      (is (pos? (:ret r))))
    (is (= 0 (:thr (run '(fn [xs] (map kt/non-neg xs)) (map vector colls)))))
    (is (= 0 (:thr (run '(fn [xs] (writ.spec/throws? (first (map kt/non-neg xs)))) (map vector colls))))
        "throws? of first realises only the first chunk"))
  (testing "distinct of a scalar throws where its seq is realised, and not before"
    (let [scalars (map vector [5 true 1.5 \a :k 'sy [1 1] nil])
          forced (run '(fn [x] (writ.spec/throws? (distinct x))) scalars)
          unused (run '(fn [x] (writ.spec/throws? (let [y (distinct x)] 1))) scalars)]
      (is (= {:ret 8 :thr 0 :nc 0 :bad []} forced))
      (is (= {:ret 2 :thr 0 :nc 6 :bad []} unused))))
  (testing "a macro that puts the same form in a non-tail and a tail position: only the tail
            one is realised (forced is the position, not the form object)"
    (let [form '(fn [v] (writ.spec/throws? (kt/rebind-then v [1] (map kt/non-neg v))))
          r (run form (map vector [[-1] [1] '(-1) []]))]
      (is (= [] (:bad r)))
      (is (not= {:ret true} (th/evaluate (list (symbol (model! form)) (m/encode [-1]))))
          "the unused binding is never realised: no throw"))))

(deftest recursion-throws
  (testing "loop, a recursive fn literal, letfn and recursive defns (on inputs where Jolt ends)"
    (doseq [[form ins] [['(fn [n] (loop [i n acc 0] (cond (< i 0) (throw (ex-info "x" {})) (zero? i) acc :else (recur (dec i) (+ acc i)))))
                         (concat [0 1 2 3 -1 -5 nil :k] colls)]
                        ['(fn [xs] (loop [s (seq xs)] (if s (if (neg? (kt/non-neg (first s))) :no (recur (next s))) :ok)))
                         colls]
                        ['(fn [n] ((fn f [i] (if (= i 5) (nth [] 0) (if (zero? i) :z (f (dec i))))) n)) [0 1 2 3 7 nil :k [] "ab"]]
                        ['(fn [n] (letfn [(ev? [i] (if (zero? i) true (od? (dec i)))) (od? [i] (if (zero? i) (throw (ex-info "odd" {})) (ev? (dec i))))] (ev? n)))
                         [0 1 2 3 4 nil :k []]]
                        ['(fn [n] (kt/countdown n)) (concat [0 1 2 3 -1 -5 nil :k] colls)]
                        ['(fn [xs] (kt/check-all xs)) colls]]]
      (let [r (run form (map vector ins))]
        (is (= [] (:bad r)) (pr-str form))
        (is (pos? (:thr r)) (pr-str form))
        (is (pos? (:ret r)) (pr-str form)))))
  (testing "a throw deep in the recursion"
    (let [ev (fn [form & args] (th/evaluate (list* (symbol (model! form)) (map m/encode args))))]
      (is (= :thr (ev '(fn [xs] (kt/check-all xs)) [1 2 3 4 5 -6])))
      (is (= {:ret :ok} (ev '(fn [xs] (kt/check-all xs)) [1 2 3 4 5 6])))
      (is (= :thr (ev '(fn [n] (kt/countdown n)) -3)))
      (is (= {:ret :done} (ev '(fn [n] (kt/countdown n)) 7)))))
  (testing "out of fuel is no claim, not a throw"
    (let [ev (fn [form & args] (th/evaluate (list* (symbol (model! form)) (map m/encode args))))
          form '(fn [n] (loop [i 0] (if (< i (* n n)) (recur (inc i)) (throw (ex-info "done" {})))))]
      (is (= :nc (ev form 6)) "36 steps on fuel (1 + 7) + 1")
      (is (= :thr (ev form 1)))
      (is (= [] (:bad (run form [[1] [6]])))))))

(deftest the-option-mode-is-unchanged
  (testing "a translation without :mode is the Option model, no R in it"
    (let [{:keys [body]} (tr/translate '(fn [v i] (if (< i 0) (throw (ex-info "x" {})) (nth v i))) this-ns nil)]
      (is (not (re-find #"CljM\.R\." (pr-str body))))
      (is (re-find #"@Option.none" (pr-str body))))))
