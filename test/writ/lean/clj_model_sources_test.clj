(ns writ.lean.clj-model-sources-test
  "Destructuring, defmodel and source lookup, and the List/Option/Prod/Float boundary codecs
   of the Clojure model. Jolt's clojure.core/destructure differs from the JVM's in its gensyms
   (G__n) and its keyword-argument conversion (apply hash-map, bound to a fresh local); the
   comparison below reads Jolt's shape. Ansatz's structure and Subtype codecs, its Value
   models and the sha256 of a source file are left out with the codecs they test.

  Ported from Ansatz's test/ansatz/clj_model_sources_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.walk]
            [writ.lean.core :as a]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.callees :refer [defmodel]]
            [writ.lean.clj-model.destructure :as destructure]
            [writ.lean.clj-model.proof :as pf]
            [writ.lean.clj-model.translate :as tr]
            [writ.lean.clj-model-support :as s :refer [proves?]]))

;; A plain defn in a source file: the model reads its source at the var's :file/:line.
(defn pair-sum [[a b]] (+ a b))

(defmodel clamp-total
  "Sum of :a and :b, at most 100."
  [{:keys [a b] :or {b 0}}]
  (min 100 (+ a b)))

(def ^:private this-ns 'writ.lean.clj-model-sources-test)

(def ^:private srcs
  '{swap (fn [[a b]] [b a]) incs (fn [xs] (mapv inc xs)) id-list (fn [xs] xs) len-of (fn [xs] (count xs))
    first-of (fn [xs] (first xs)) pos-or-none (fn [x] (when (pos? x) x)) id-float (fn [x] x)})

(defn- define-models! []
  (s/define-model! "src.total" 'clamp-total this-ns)
  (doseq [[f params ret src] [['psum '[p :- (Prod Int Int)] 'Int 'pair-sum]
                              ['swap '[p :- (Prod Int Int)] '(Prod Int Int) (srcs 'swap)]
                              ['incs '[xs :- (List Int)] '(List Int) (srcs 'incs)]
                              ['id-list '[xs :- (List Int)] '(List Int) (srcs 'id-list)]
                              ['len-of '[xs :- (List Int)] 'Nat (srcs 'len-of)]
                              ['first-of '[xs :- (List Int)] '(Option Int) (srcs 'first-of)]
                              ['pos-or-none '[x :- Int] '(Option Int) (srcs 'pos-or-none)]
                              ['id-float '[x :- Float] 'Float (srcs 'id-float)]]]
    (b/define-modelled! f params ret src this-ns)))

(use-fixtures :once (fn [f] (s/setup (fn [] (define-models!) (f)))))

(defn- agrees? [f inputs]
  (let [{:keys [counts]} (s/check-model f (eval (srcs f)) (map vector inputs))]
    (and (zero? (:model-bug counts)) (= (count inputs) (+ (:agree counts) (:throws counts))))))

(deftest destructuring
  (testing "Clojure's destructure, over modelled functions"
    (doseq [form '[(fn [c] (let [[a b & r :as all] c] [a b r all]))
                   (fn [m] (let [{:keys [a b] :or {b 5} :as all} m] [a b all]))
                   (fn [m] (let [{x :a [y z] :b, :strs [s]} m] [x y z s]))
                   (fn [[k v]] [v k])]]
      (is (map? (tr/translate form this-ns 'f)) (pr-str form))))
  (testing "keyword arguments (a seq destructured as a map) are no claim, not a refusal"
    (let [{:keys [counts]} (s/run-model-row {:id :showcase/kwargs :form '(let [{:keys [a]} m] a)
                                             :params '[[m :seqable]]})]
      (is (zero? (:model-bug counts)))
      (is (pos? (:agree counts)))))
  (testing "what Clojure itself rejects is refused"
    (is (= :destructuring (:reason (try (tr/translate '(fn [x] (let [[a & b c] x] a)) this-ns 'f)
                                        (catch clojure.lang.ExceptionInfo ex (ex-data ex))))))))

;; ── CljM's destructuring against Jolt's clojure.core/destructure ──────────────────────

(def ^:private destructure-gensym #"^G__\d+$")

(defn- normalize-gensyms
  "Rename destructure's gensyms in order of first appearance, so two expansions compare."
  [form]
  (let [order (distinct (filter #(and (symbol? %) (re-matches destructure-gensym (name %)))
                                (tree-seq coll? seq form)))
        ren (zipmap order (map #(symbol (str "g" %)) (range)))]
    (clojure.walk/postwalk #(get ren % %) form)))

(defn- kwargs-conversion? [init]
  (and (seq? init) (= 'if (first init)) (= 4 (count init))
       (= (second init) (list 'clojure.core/seq? (last init)))
       (some #{'clojure.core/hash-map} (tree-seq coll? seq init))))

(defn- seq-to-map->no-claim
  "Jolt's clojure.core/destructure output with its keyword-argument conversion as CljM writes it."
  [bv]
  (vec (mapcat (fn [[s init]]
                 [s (if (kwargs-conversion? init)
                      (list 'if (list 'clojure.core/seq? (last init)) '(throw nil) (last init))
                      init)])
               (partition 2 bv))))

(def ^:private binding-cases
  "[binding vector, values for v]: every vector binds `v` to each value."
  (let [vs '[[1 2 3 4] [1] [] nil (1 2 3) [[5 6] {:b 7}]]
        ms '[{:a 1 :b 2 "s" 3 p 4 q 5 :inner {:x 9} :n/a 7 :n/b 8} {:b nil} {} nil (:a 1 :b 2) (:a 1) ({:a 3})]]
    [['[[a b] v] vs]
     ['[[a & r] v] vs]
     ['[[a b & r :as all] v] vs]
     ['[[[a b] c] v] '[[[1 2] 3] [[1] nil] [] nil]]
     ['[[a {:keys [b]}] v] '[[1 {:b 2}] [1] nil]]
     ['[[a & {:keys [b]}] v] '[[1 :b 2] [1] nil (1 :b 3)]]
     ['[{:keys [a b]} v] ms]
     ['[{:keys [a b] :or {b 5} :as all} v] ms]
     ['[{x :a [y z] :b, :strs [s]} v] '[{:a 1 :b [2 3] "s" 4} {} nil (:a 1)]]
     ['[{:syms [p q] :or {q :none}} v] ms]
     ['[{:keys [n/a] :n/keys [b]} v] ms]
     ['[{{:keys [x]} :inner} v] ms]
     ['[{:keys [a b] :or {a 1 b a}} v] ms]
     ['[a 1 [b c] [a 2] {:keys [d]} {:d [b c]}] '[nil]]]))

(defn- locals-of [expanded]
  (vec (distinct (remove #(re-matches destructure-gensym (name %)) (take-nth 2 expanded)))))

(defn- run-let [head bv out val]
  (try {:value (eval (list 'let ['v (list 'quote val)] (list head bv out)))}
       (catch Throwable t
         (if (some #(= "kwargs-marker" (ex-message %)) (take-while some? (iterate ex-cause t)))
           :kwargs
           :threw))))

(deftest destructuring-agrees-with-clojure-core
  (doseq [[bv vals] binding-cases]
    (let [ours (destructure/bindings bv bv tr/refuse!)
          core (destructure bv)]
      (testing (pr-str bv)
        (is (= (normalize-gensyms (seq-to-map->no-claim core)) (normalize-gensyms ours))
            "clojure.core/destructure's expansion, its seq-to-map conversion as no claim")
        (let [out (locals-of core)]
          (doseq [val vals]
            (let [clj (run-let 'let bv out val)
                  cljm (run-let 'let* ours out val)
                  kwargs? (= :kwargs (run-let 'let* (clojure.walk/postwalk-replace
                                                     {'(throw nil) '(throw (ex-info "kwargs-marker" {}))}
                                                     (seq-to-map->no-claim core))
                                              out val))]
              (if kwargs?
                (is (= :threw cljm) (str "a seq as keyword arguments is no claim: " (pr-str val)))
                (is (= clj cljm) (pr-str val)))))))))
  (testing "what clojure.core/destructure rejects, or let* would, is refused"
    (doseq [bv '[[[a & b c] x] [a/b x] [{:keys [a]} x c/d 1] [#{a} x]]]
      (is (= :destructuring (:reason (try (destructure/bindings bv bv tr/refuse!) nil
                                          (catch clojure.lang.ExceptionInfo ex (ex-data ex)))))
          (pr-str bv)))))

(deftest sources
  (testing "defmodel records the source; the model translates it"
    (is (= 30 (clamp-total {:a 10 :b 20})))
    (is (= {:some 30} (m/evaluate (list 'src.total (m/encode {:a 10 :b 20})))))
    (is (= {:some 100} (m/evaluate (list 'src.total (m/encode {:a 99 :b 20})))))
    (is (= {:some 7} (m/evaluate (list 'src.total (m/encode {:a 7})))) ":or default")
    (is (s/faithful? (s/faithfulness "src.total" {:clj-model/fixed 1} clamp-total
                                     (map vector [{:a 1 :b 2} {:a 7} {} {:a Long/MAX_VALUE :b 1} {:a "x"} nil [1 2]])))))
  (testing "a plain defn from a source file, read at the var's :file/:line"
    (let [{:keys [from file]} (:source-info (b/info 'psum))]
      (is (= :source from))
      (is (re-find #"clj_model_sources_test" (str file))))
    (is (= 5 (pair-sum [2 3])))
    (is (proves? '(= Int (psum (Prod.mk 2 3)) 5) '[(rfl)])))
  (testing "a REPL defn has no source: refused"
    (let [data (try (binding [*ns* (the-ns this-ns)]
                      (eval '(defn repl-fn [x] x))
                      (b/define-modelled! 'repl-model '[x :- Int] 'Int 'repl-fn this-ns))
                    nil
                    (catch clojure.lang.ExceptionInfo ex (ex-data ex)))]
      (is (= :no-source (:reason data))))))

(deftest codecs-agree-per-type
  (testing "List"
    (is (proves? '(= (List Int) (incs (List.cons 1 (List.cons 2 List.nil))) (List.cons 2 (List.cons 3 List.nil))) '[(rfl)]))
    (is (agrees? 'incs [[] [1 2] [Long/MAX_VALUE] [-1 0 1]]) "past long range: Jolt promotes, and so does the model")
    (is (agrees? 'id-list [[] [1 2] '(1 2)])))
  (testing "Option: none is nil"
    (is (proves? '(= (Option Int) (pos-or-none -5) Option.none) '[(rfl)]))
    (is (proves? '(= (Option Int) (pos-or-none 5) (Option.some 5)) '[(rfl)]))
    (is (agrees? 'pos-or-none [5 -5 0]))
    (is (= :clj-model/no-codec (:kind (try (b/codec '(Option (List Int))) nil (catch Exception ex (ex-data ex)))))
        "nil would be ambiguous")
    (is (map? (b/codec '(Option Bool))) "false is not nil"))
  (testing "Prod and Float"
    (is (proves? '(= (Prod Int Int) (swap (Prod.mk 1 2)) (Prod.mk 2 1)) '[(rfl)]))
    (is (agrees? 'swap [[1 2] [3 4]]))
    (is (agrees? 'id-float [1.5 -0.0 0.1]) "the kernel computes Init's Float model")))

(deftest default-script-splits-compound-parameters
  (is (= '[(cases p) (cases o)]
         (take 2 (pf/default-script 'g '[[p (Prod Int Int)] [xs (List Int)] [o (Option Int)] [n Int]])))))

(deftest prod-conformance-is-proved
  (is (= :tested (b/status 'swap)))
  (is (= :proved (binding [a/*verbose* false] (b/prove-conforms! 'swap []))))
  (is (some? (s/lookup "swap.spec"))))

(deftest list-conformance-is-proved
  (testing "count over a List codec: the default script (the lists lemmas compute it on the Lean list)"
    (is (= :proved (binding [a/*verbose* false] (b/prove-conforms! 'len-of []))))
    (is (agrees? 'len-of [[] [4 5 6]])))
  (testing "first into an Option codec: the default script"
    (is (= :proved (binding [a/*verbose* false] (b/prove-conforms! 'first-of []))))
    (is (agrees? 'first-of [[4 5] []]))))
