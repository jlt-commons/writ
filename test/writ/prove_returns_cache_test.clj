(ns writ.prove-returns-cache-test
  "What the return check works out of the code is kept and given again, by
  every law of a check.  One cache serves each test here, and what is kept
  for one set of definitions says nothing of another: f calls g, and g is
  redefined to throw."
  (:require [clojure.test :refer [deftest is]]
            [writ.prove :as prover]
            [writ.prove.returns.check :as returns]
            [writ.prove.rewrite :as rw]
            [writ.prove.scheme :as sc]
            [writ.prove.translate :as tr]))

(defn- known
  "What the prover is given of fns that call g, its body g."
  [cache g & [tenv]]
  (let [[defs own] (prover/definitions
                     [['cache.fns (list '(ns cache.fns)
                                        (list 'defn 'g '[v] g)
                                        '(defn f [v] (g v))
                                        '(defn h [v]
                                           (if (empty? v) 0 (if (= 0 (count v)) 1 (+ (g v) (h (rest v))))))
                                        '(defn seven-or-one [v] (if (empty? v) 7 1)))]])]
    {:defs defs :own own :tenv (or tenv {}) :target 'cache.fns :allow-vacuous true :return-cache cache}))

(defn- returns-at?
  "Does the law form return at every value of types, given known k?"
  [{:keys [own] :as k} types form]
  (returns/goal-returns? (rw/context (assoc k :types types)) #{}
                         (first (:goals (sc/goal (tr/context own) (vec (keys types)) form)))))

(def ^:private total '(count v))
(def ^:private throws '(nth v 5))

(deftest an-answer-is-kept
  (let [cache (atom []), k (known cache total)
        answers #(into {} (map (juxt first (comp deref second))) @cache)]
    (is (returns-at? k '{v (Vec Int)} '(= 1 (cache.fns/h v))))
    (let [kept (answers)]
      (is (seq (mapcat val kept)))
      (is (returns-at? k '{v (Vec Int)} '(= 1 (cache.fns/h v))))
      (is (= kept (answers))))))

(deftest a-helper-redefined-to-throw-is-looked-at-again
  (doseq [form '[(= 1 (cache.fns/f v)) (= 1 (cache.fns/h (rest v)))]
          :let [cache (atom [])]]
    (doseq [[g returns] [[total true] [throws false] [total true]]]
      (is (= returns (returns-at? (known cache g) '{v (Vec Int)} form)) (pr-str form g)))))

(deftest a-false-law-is-refused-after-its-helper-is-redefined
  (let [cache (atom [])
        prove (fn [g]
                (prover/prove-law
                  (assoc (known cache g)
                         :prop '(forall [v (Vec Int)] (= 1 (cache.fns/seven-or-one v)))
                         :lemmas [{:name 'l :prop '(forall [v (Vec Int)]
                                                     (= (cache.fns/seven-or-one v) (if (= 0 (cache.fns/f v)) 1 1)))}])))]
    ;; the lemma holds or throws only of the second g: at [] it throws, and
    ;; the law it is used for is false there
    (prove total)
    (is (not (:proved (prove '(nth v 0)))))))

(deftest a-data-type-redefined-is-looked-at-again
  (let [cache (atom [])
        returns-of? (fn [field]
                      (returns-at? (known cache '(inc (nth v 1))
                                          {'Box {:arity 0 :params [] :ctors {'box {:fields [field]}}}})
                                   '{v Box} '(= 1 (cache.fns/f v))))]
    (is (returns-of? 'Int))
    (is (not (returns-of? 'Keyword)))))

(deftest what-was-asked-before-changes-no-answer
  (let [cache (atom [])
        ask (fn [cache]
              (vec (for [form '[(= 1 (cache.fns/f v))
                                (= 1 (cache.fns/h v))
                                (= 1 (count (sort (map (fn [x] (+ x (count v))) v))))
                                (= 1 (reduce (fn [a x] (+ a (* a x))) 0 v))]]
                     (returns-at? (known cache total) '{v (Vec Int)} form))))]
    (is (= [true true true true] (ask cache)))
    (dotimes [_ 20] (is (= [true true true true] (ask cache) (ask (atom [])))))))

(deftest what-an-answer-stands-on-is-noted-from-the-cache-too
  (let [cache (atom [])
        k (assoc (known cache total)
                 :defs '{cache.fns/f {:params [v] :body [:call + [:lit 1] [:app other.ns/size v]] :recursive? false}}
                 :trusted-rets '{other.ns/size Int} :params '{other.ns/size [(Vec Int)]})
        law [:call '= [:lit 1] [:app 'cache.fns/f 'v]]
        ask (fn [types]
              (let [used (atom #{})]
                [(returns/instance-returns? (rw/context (assoc k :types types :trusted-used used)) [:lit true] law)
                 @used]))]
    (dotimes [_ 2] (is (= '[true #{other.ns/size}] (ask '{v (Vec Int)}))))
    (is (= [false #{}] (ask '{v Any})))))

(deftest fns-that-call-each-other-are-judged-alike-in-any-order
  (doseq [order '[[mutual/ev mutual/od] [mutual/od mutual/ev]]
          [end want] [['(nth [] 0) false] [0 true]]
          :let [cache (atom [])
                [defs] (prover/definitions
                         [['mutual (list '(ns mutual) '(declare od)
                                         '(defn ev [n] (if (<= n 0) 1 (od (dec n))))
                                         (list 'defn 'od '[n] (list 'if '(<= n 0) end '(ev (dec n)))))]])
                ask (fn [f] (returns/goal-returns? (rw/context {:defs defs :types '{n Int} :return-cache cache})
                                                   #{} [:call '= [:lit 1] [:app f 'n]]))]]
    (is (= [want want want] (map ask (conj order (first order)))) (pr-str order end))))
