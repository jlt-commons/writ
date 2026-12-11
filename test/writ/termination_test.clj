(ns writ.termination-test
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.bundle :as bundle]
            [writ.canonical :as canonical]
            [writ.lower :as l]
            [writ.prove :as prover]
            [writ.spec :as spec]
            [writ.termination :as t]))

(defn- lower [form locals]
  (binding [l/*locals* (set locals)]
    (l/lower form)))

(deftest renders-supported-lowered-forms
  (is (= 1 (t/form {:op :lit :val 1})))
  (is (= 'n (t/form {:op :ref :name 'n})))
  (is (= '(clojure.core/+ n 1)
         (t/form (lower '(clojure.core/+ n 1) '[n]))))
  (is (= '[n 1] (t/form (lower '[n 1] '[n]))))
  (is (= '{:n n} (t/form (lower '{:n n} '[n]))))
  (is (= '#{n 1} (t/form (lower '#{n 1} '[n]))))
  (is (= '(if (pos? n) (dec n) n)
         (t/form (lower '(if (pos? n) (dec n) n) '[n]))))
  (is (= '(let [x (dec n)] x)
         (t/form (lower '(let [x (dec n)] x) '[n]))))
  (is (= '(do (pos? n) n)
         (t/form (lower '(do (pos? n) n) '[n]))))
  (is (= '(case n 0 :zero 1 :one :other)
         (t/form (lower '(case n 0 :zero 1 :one :other) '[n])))))

(deftest rejects-unsupported-lowered-forms
  (let [e (try
            (t/form (lower '(fn [x] x) '[]))
            nil
            (catch clojure.lang.ExceptionInfo e e))]
    (is (some? e))
    (is (= :fn (:termination/unsupported-node (ex-data e))))))

(def obligation
  {:fn 'f
   :kind :decreases
   :ordinal 1
   :params '[n m]
   :args [(lower '(dec n) '[n m]) (lower 'm '[n m])]
   :path [[(lower '(pos? n) '[n m]) true]]
   :measures '[(* n n) (count m)]
   :requires '(fn [n m] (<= 0 n))
   :nat-index 0})

(def signature
  {:params '[Nat (List Nat)] :ret 'Nat})

(deftest builds-a-lexicographic-decrease-law
  (let [law (t/law obligation signature)]
    (is (= 'f:decreases:1 (:name law)))
    (is (= '(forall [n Nat]
             (forall [m (List Nat)]
               (=> (and (pos? n) (<= 0 n))
                   (or
                     (and (<= 0 (* (dec n) (dec n)))
                          (< (* (dec n) (dec n)) (* n n)))
                     (and (= (* (dec n) (dec n)) (* n n))
                          (<= 0 (count m))
                          (< (count m) (count m)))))))
           (:prop law)))
    (is (:guard-law law))
    (is (:termination law))
    (is (= {:require :proved} (:opts law)))
    (is (re-find #"dec n" (:explain law)))))

(deftest companion-laws-share-the-path-and-call-identity
  (let [requires-law (t/law (assoc obligation :kind :requires) signature)
        nat-law (t/law (assoc obligation :kind :nat) signature)]
    (is (= 'f:requires:1 (:name requires-law)))
    (is (= 'f:nat:1:0 (:name nat-law)))
    (is (= '(forall [n Nat]
             (forall [m (List Nat)]
               (=> (and (pos? n) (<= 0 n)) (<= 0 (dec n)))))
           (:prop requires-law)))
    (is (= (:prop requires-law) (:prop nat-law)))))

(deftest substitution-cannot-capture-temporary-looking-user-names
  (let [p 'termination-temp-0
        o {:fn 'f :kind :decreases :ordinal 2
           :params [p]
           :args [(lower (list 'dec p) [p])]
           :path []
           :measures [(list '* p p)]}
        law (t/law o {:params '[Nat] :ret 'Nat})]
    (is (= (list 'forall [p 'Nat]
                 (list 'and
                       (list '<= 0 (list '* (list 'dec p) (list 'dec p)))
                       (list '< (list '* (list 'dec p) (list 'dec p)) (list '* p p))))
           (:prop law)))))


(defn- via-static [target contract]
  (#'writ.spec.static/static-check
    {:target target
     :data []
     :anns {'walk {:params '[Nat] :ret 'Nat}}
     :contracts {'walk contract}
     :writ.spec/proof {:decreases-via {'walk {}}}}))

(defn- path-form [path]
  (mapv (fn [[ast positive?]] [(t/form ast) positive?]) path))

(deftest collects-every-deferred-call-in-walk-order
  (let [r (via-static 'writ.spec-demo.termination-collection
                      {:requires '(fn [n] (<= 0 n))
                       :decreases '[(* n n)]})
        obligations (:decreases-obligations r)]
    (is (:ok r) (:error r))
    (is (= [1 2 3] (map :ordinal obligations)))
    (is (= [:decreases :decreases :decreases] (map :kind obligations)))
    (is (= '[[(pos? n) true]]
           (path-form (:path (first obligations)))))
    (is (= '[[(pos? n) false] [(neg? n) true]]
           (path-form (:path (second obligations)))))
    (is (= '[[(pos? n) false] [(neg? n) false]]
           (path-form (:path (nth obligations 2)))))
    (is (= '[(dec n) 0]
           (take 2 (map (comp t/form first :args) obligations))))
    (is (= 'n (last (t/form (first (:args (nth obligations 2)))))))
    (is (every? #(= '[(* n n)] (:measures %)) obligations))))

(deftest decreases-via-hints-a-loop-spec-measure
  ;; a linear loop measure decreases-via names is proved as a law too
  (let [r (#'writ.spec.static/static-check
            {:target 'writ.spec-demo.loop-count
             :data []
             :anns {'count-to {:params '[Nat] :ret 'Nat}}
             :contracts {}
             :loop-specs [{:fn 'count-to :bindings '[i sum]
                           :opts {:invariant '(fn [i sum] (and (<= 0 i n) (= sum i)))
                                  :decreases '[(- n i)]}}]
             :writ.spec/proof {:decreases-via {'count-to {}}}})
        [o] (:decreases-obligations r)]
    (is (:ok r) (:error r))
    (is (= 'count-to:loop-decreases:1 (:name o)))
    (is (= '(forall [n Nat] (forall [i Nat] (forall [sum Nat]
              (=> (and (and (<= 0 i n) (= sum i)) (< i n))
                  (and (<= 0 (- n (inc i))) (< (- n (inc i)) (- n i)))))))
           (:prop o)))
    (is (:deferred-termination (get-in r [:loop-evidence 'count-to :spec])))))

(deftest decreases-via-with-a-loop-spec-needs-a-measure
  (let [r (#'writ.spec.static/static-check
            {:target 'writ.spec-demo.loop-count
             :data []
             :anns {'count-to {:params '[Nat] :ret 'Nat}}
             :contracts {}
             :loop-specs [{:fn 'count-to :bindings '[i sum]
                           :opts {:invariant '(fn [i sum] (<= 0 i n))}}]
             :writ.spec/proof {:decreases-via {'count-to {}}}})]
    (is (not (:ok r)))
    (is (re-find #"needs an `ann count-to` :decreases measure, or a :decreases in `loop-spec count-to`"
                 (:error r)))))

(deftest invalid-companions-fail-immediately
  (let [requires (via-static 'writ.spec-demo.termination-bad-requires
                             {:requires '(fn [n] (<= 0 n))
                              :decreases '[(* n n)]})
        nat (via-static 'writ.spec-demo.termination-bad-nat
                        {:decreases '[(* n n)]})]
    (is (re-find #"does not preserve its :requires" (:error requires)))
    (is (re-find #"expects Nat|does not keep Nat" (:error nat)))))

(deftest unsupported-companions-become-proof-obligations
  (let [requires (via-static 'writ.spec-demo.termination-unsupported-requires
                             {:requires '(fn [n] (= n (count [n])))
                              :decreases '[(* n n)]})
        nat (via-static 'writ.spec-demo.termination-unsupported-nat
                        {:decreases '[(* n n)]})]
    (is (:ok requires) (:error requires))
    (is (= [:decreases :requires]
           (map :kind (:decreases-obligations requires))))
    (is (:ok nat) (:error nat))
    (is (= [:decreases :nat]
           (map :kind (:decreases-obligations nat))))
    (is (= 0 (:nat-index (second (:decreases-obligations nat)))))))


(deftest validates-deferred-declarations-against-the-contract-and-calls
  (let [missing (via-static 'writ.spec-demo.termination-collection {})
        no-calls (via-static 'writ.spec-demo.termination-nonrecursive
                             {:decreases '[(* n n)]})]
    (is (re-find #"needs an `ann walk` :decreases" (:error missing)))
    (is (re-find #"no self-call" (:error no-calls)))))


(defn- law-result [report nm]
  (first (filter #(= nm (:law %)) (:laws report))))

(deftest nonlinear-and-collection-measures-are-proved-as-laws
  (let [square (spec/check 'writ.spec-demo.termination-square-spec {:seed 42})
        count-r (spec/check 'writ.spec-demo.termination-count-spec {:seed 42})]
    (is (:ok square) (:message square))
    (is (= :proved (:status (law-result square 'walk:decreases:1))))
    (is (:ok count-r) (:message count-r))
    (is (= :proved (:status (law-result count-r 'walk-list:decreases:1))))))

(deftest deferred-termination-cannot-be-downgraded
  (let [missing (spec/check 'writ.spec-demo.termination-square-no-assumption-spec
                            {:seed 42 :proof 'writ.spec-demo.termination-missing-proof})
        unproved (spec/check 'writ.spec-demo.termination-square-spec
                             {:seed 42 :proof 'writ.spec-demo.termination-unproved-proof})
        no-prover (spec/check 'writ.spec-demo.termination-square-spec {:seed 42 :prove false})
        tested (spec/check 'writ.spec-demo.termination-square-no-assumption-spec
                           {:seed 42 :require :tested :proof 'writ.spec-demo.termination-missing-proof})]
    (is (not (:ok missing)))
    (is (= :unproved (:status (law-result missing 'walk:decreases:1))))
    (is (not (:ok unproved)))
    (is (not (:ok no-prover)))
    (is (= :unproved (:status (law-result no-prover 'walk:decreases:1))))
    (is (not (:ok tested)))
    (is (= :unproved (:status (law-result tested 'walk:decreases:1))))))

(deftest an-unreachable-recursive-path-does-not-need-a-witness
  (let [r (spec/check 'writ.spec-demo.termination-unreachable-spec {:seed 42})
        law (law-result r 'walk:decreases:1)]
    (is (:ok r) (:message r))
    (is (= :proved (:status law)))
    (is (:unreachable-path law))))

(deftest a-concrete-measure-counterexample-still-fails
  (let [r (with-redefs [prover/prove-law (fn [_] {:proved true :summary "stubbed proof"})]
            (spec/check 'writ.spec-demo.termination-false-spec {:seed 42}))]
    (is (not (:ok r)))
    (is (= :failed (:status (law-result r 'walk:decreases:1))))))


(deftest termination-proofs-replay-caches-and-bundles-with-assumptions
  (let [_ (spec/check 'writ.spec-demo.termination-square-spec {:seed 42})
        r (spec/check 'writ.spec-demo.termination-square-spec {:seed 42})
        law (law-result r 'walk:decreases:1)
        evidence (:writ.spec/proof-evidence r)
        entry (first (filter #(= 'walk:decreases:1 (:law %)) (:laws evidence)))]
    (is (:ok r) (:message r))
    (is (:cached (law-result r 'walk:ensures)))
    (is (= ["assume.writ.spec-demo.termination-square-spec/square-step"]
           (:assumptions-used law)))
    (is (= (:assumptions-used law) (:assumptions-used entry)))
    (is (:termination entry))
    (is (:ok (bundle/verify evidence)) (pr-str (bundle/verify evidence)))
    (is (= :alias (:kind entry)))
    (is (= 'square-step (:of entry)))
    (let [tampered (update evidence :laws
                           (fn [entries]
                             (mapv #(if (= 'walk:decreases:1 (:law %))
                                      (assoc % :of 'unknown-lemma)
                                      %)
                                   entries)))
          tampered (assoc tampered :id (canonical/content-id (dissoc tampered :id)))]
      (is (not (:ok (bundle/verify tampered)))))))


(deftest substitution-alpha-renames-capturing-binders
  (let [o {:fn 'f :kind :decreases :ordinal 1
           :params '[n x]
           :args [(lower 'x '[n x]) (lower 'x '[n x])]
           :path []
           :measures '[(let [x 0] (+ x n))]}
        prop (:prop (t/law o {:params '[Nat Nat] :ret 'Nat}))
        lets (filter #(and (seq? %) (= 'let (first %))) (tree-seq coll? seq prop))
        new-let (first lets)
        binder (first (second new-let))]
    (is (not= 'x binder))
    (is (some #{'x} (tree-seq coll? seq new-let)))))

(deftest generated-law-names-cannot-collide-with-user-laws
  (is (thrown-with-msg? Exception #"walk:decreases:1.*more than once"
        (spec/check 'writ.spec-demo.termination-duplicate-spec {:seed 42}))))

(deftest closed-termination-laws-still-require-an-ordinary-proof
  (let [r (spec/check 'writ.spec-demo.termination-zero-spec {:seed 42 :prove false})
        law (law-result r 'walk:decreases:1)]
    (is (not (:ok r)))
    (is (contains? #{:unproved :failed} (:status law)))
    (is (not= :evaluated (:status law)))))

(deftest multiple-nat-companions-have-unique-replayable-identities
  (let [r (spec/check 'writ.spec-demo.termination-two-nat-spec {:seed 42})
        names (set (map :law (:laws r)))
        evidence (:writ.spec/proof-evidence r)]
    (is (contains? names 'walk:nat:1:0))
    (is (contains? names 'walk:nat:1:1))
    (is (= 3 (count (distinct (remove #(str/ends-with? (name %) ":total") (map :law (:laws evidence)))))))
    (is (:ok (bundle/verify evidence)) (pr-str (bundle/verify evidence)))))

(deftest case-default-path-includes-all-previous-clause-negations
  (let [r (via-static 'writ.spec-demo.termination-case {:decreases '[(* n n)]})
        obligation (first (:decreases-obligations r))]
    (is (:ok r) (:error r))
    (is (= '[[(not (= n 0)) true]] (path-form (:path obligation))))))

(deftest target-let-aliases-are-resolved-in-measures
  (let [r (via-static 'writ.spec-demo.termination-measure-alias {:decreases '[d]})
        obligation (first (:decreases-obligations r))]
    (is (:ok r) (:error r))
    (is (= '[(* n n)] (:measures obligation)))))

(deftest unsupported-requires-does-not-mask-an-invalid-nat
  (let [r (via-static 'writ.spec-demo.termination-masked-nat
                      {:requires '(fn [n] (= n (count [n])))
                       :decreases '[(* n n)]})]
    (is (not (:ok r)))
    (is (re-find #"Nat" (:error r)))))


;; --- no decreases-via needed -------------------------------------------------

(deftest a-nonlinear-measure-becomes-laws-without-decreases-via
  (let [r (spec/check 'writ.spec-demo.termination-count-spec {:seed 42 :proof false})]
    (is (:ok r) (:message r))
    (is (= :proved (:status (law-result r 'walk-list:decreases:1)))))
  (let [r (spec/check 'writ.spec-demo.termination-square-no-assumption-spec {:seed 42 :proof false})]
    (is (not (:ok r)))
    (is (= :unproved (:status (law-result r 'walk:decreases:1))))
    (is (re-find #"\(termination\) is not proved" (:message r)))
    (is (re-find #"\(decreases-via walk" (:message r)))
    (is (not (re-find #"walk:decreases:1 \{:require :tested" (:message r))))))

(deftest a-generated-law-takes-its-own-hint
  (let [r (spec/check 'writ.spec-demo.termination-count-spec
                      {:seed 42 :proof 'writ.spec-demo.termination-count-hint-proof})]
    (is (:ok r) (:message r))
    (is (= :proved (:status (law-result r 'walk-list:decreases:1))))))

;; --- quoted literals stay data ------------------------------------------------

(deftest a-quoted-symbol-in-a-path-is-not-read-as-a-variable
  ;; (= k 'xs) rendered as (= k xs) made the path a type contradiction, so
  ;; the decrease law was proved vacuously for a fn that spins on 'xs
  (is (= '(f (quote xs) (quote (1 2)) :k 3)
         (t/form (l/lower '(f 'xs '(1 2) :k 3)))))
  (let [r (spec/check 'writ.spec-demo.termination-quoted-spec {:seed 42})]
    (is (not= :proved (:status (law-result r 'spin:decreases:1))))))


;; --- a loop-spec measure proved as a law ---------------------------------------

(deftest a-loop-measure-is-proved-by-a-termination-lemma
  (let [r (spec/check 'writ.spec-demo.loop-lemma-spec {:seed 42})
        law (law-result r 'steps:loop-decreases:1)]
    (is (:ok r) (:message r))
    (is (= :proved (:status law)))
    (is (= ["assume.writ.spec-demo.loop-lemma-spec/square-shrinks"] (:assumptions-used law)))
    (is (re-find #"its termination is law `steps:loop-decreases:1`" (:message r)))))

(deftest a-loop-over-a-list-needs-no-linear-guard
  (let [r (spec/check 'writ.spec-demo.loop-lemma-count-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= :proved (:status (law-result r 'tally:loop-decreases:1))))
    (is (= :proved (:status (law-result r 'tally:ensures))))))

(deftest a-lemma-that-does-not-give-the-decrease-leaves-the-loop-unproved
  (let [r (spec/check 'writ.spec-demo.loop-lemma-weak-spec {:seed 42})]
    (is (not (:ok r)))
    (is (= :unproved (:status (law-result r 'steps:loop-decreases:1))))
    (is (re-find #"law `steps:loop-decreases:1` \(termination\) is not proved" (:message r)))
    (is (re-find #"\(decreases-via steps" (:message r)))))

(deftest a-loop-that-never-stops-fails-and-is-not-run
  (let [r (spec/check 'writ.spec-demo.loop-lemma-spin-spec {:seed 42})]
    (is (not (:ok r)))
    (is (= :failed (:status (law-result r 'steps:loop-decreases:1))))
    (is (re-find #"must decrease \[\(\* i i\)\] to \[\(\* i i\)\]" (:message r)))
    (is (re-find #"`steps` may not terminate" (:error (law-result r 'steps:total))))))

(deftest a-loop-binding-that-changes-type-is-refused
  (let [r (#'writ.spec.static/static-check
            {:target 'writ.spec-demo.loop-lemma-retype :data []
             :anns {'chars-left {:params '[(List Nat)] :ret 'Nat}}
             :contracts {}
             :loop-specs [{:fn 'chars-left :bindings '[ys k] :opts {:decreases '[(count ys)]}}]})]
    (is (not (:ok r)))
    (is (re-find #"cannot tell that `ys` keeps one type round the loop" (:error r)))))

(deftest a-deferred-loop-measure-replays-in-a-bundle
  (let [r (spec/check 'writ.spec-demo.loop-lemma-spec {:seed 42})
        evidence (:writ.spec/proof-evidence r)
        kinds (into {} (map (juxt :law :kind) (:laws evidence)))]
    (is (:ok r) (:message r))
    (is (= :loop (get kinds 'steps:ensures)))
    (is (contains? kinds 'steps:loop-decreases:1))
    (is (:ok (bundle/verify evidence)) (pr-str (bundle/verify evidence)))
    (let [dropped (update evidence :laws (fn [ls] (vec (remove #(= 'steps:loop-decreases:1 (:law %)) ls))))
          reid #(assoc % :id (canonical/content-id (dissoc % :id)))
          v (bundle/verify (reid dropped))]
      (is (not (:ok v)))
      (is (re-find #"steps:loop-decreases:1.*holds no proof" (pr-str v)) (pr-str v))
      (testing "said to be only tested, the loop's measure stands on nothing"
        (let [v (bundle/verify (reid (assoc-in dropped [:statuses 'steps:loop-decreases:1] :tested)))]
          (is (not (:ok v)))
          (is (re-find #"steps:loop-decreases:1.*does not hold" (pr-str v)) (pr-str v)))))))

(deftest a-loop-binding-that-shadows-a-param-is-not-bound-by-its-requires
  ;; the loop's n climbs for ever; :requires bounds only the param n
  (let [linear (spec/check 'writ.spec-demo.loop-lemma-shadow-spec {:seed 42 :proof false})
        via (spec/check 'writ.spec-demo.loop-lemma-shadow-spec {:seed 42})]
    (is (not (:ok linear)))
    (is (re-find #"recur does not decrease the loop measure" (:message linear)))
    (is (not (:ok via)))
    (is (= :failed (:status (law-result via 'climb:loop-decreases:1))))
    (is (re-find #"n-loop" (:message via)))
    (is (re-find #"`climb` may not terminate" (:error (law-result via 'climb:total))))))

(deftest a-loop-spec-fn-that-calls-itself-gets-both-laws
  ;; the self-call sits past the loop: the negated loop guard reads a
  ;; loop binding the law cannot quantify, so it is left out of the path
  (let [r (spec/check 'writ.spec-demo.loop-lemma-mixed-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= :proved (:status (law-result r 'rounds:decreases:1))))
    (is (= :proved (:status (law-result r 'rounds:loop-decreases:1))))))
