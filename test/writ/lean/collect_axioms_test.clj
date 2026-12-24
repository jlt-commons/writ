(ns writ.lean.collect-axioms-test
  "writ.lean.core/collect-axioms keeps each declaration's axioms once found: its answers are
  the walk of the whole closure's, on Init's declarations and its cycles."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.env :as kenv]
            [writ.kernel.expr :as ke]
            [writ.lean.expr :as e]
            [writ.kernel.init-env :as init]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]))

(defn- names-in [x]
  (let [acc (volatile! #{})]
    (letfn [(go [x]
              (case (e/tag x)
                :const (vswap! acc conj (e/const-name x))
                :app (do (go (e/app-fn x)) (go (e/app-arg x)))
                :lam (do (go (e/lam-type x)) (go (e/lam-body x)))
                :forall (do (go (e/forall-type x)) (go (e/forall-body x)))
                :let (do (go (e/let-type x)) (go (e/let-value x)) (go (e/let-body x)))
                :mdata (go (e/mdata-expr x))
                :proj (go (e/proj-struct x))
                nil))]
      (go x))
    @acc))

(defn- walked
  "The axioms n rests on, by walking its whole closure afresh."
  [environment n]
  (loop [todo [(name/from-string n)] visited #{} axioms #{}]
    (if-let [c (peek todo)]
      (if (visited c)
        (recur (pop todo) visited axioms)
        (let [ci (env/lookup! environment c)
              deps (cond-> (names-in (:type ci))
                     (and (#{:def :thm :opaque} (:kind ci)) (:value ci)) (into (names-in (:value ci)))
                     (= :induct (:kind ci)) (into (:ctors ci)))]
          (recur (into (pop todo) deps) (conj visited c)
                 (cond-> axioms (= :axiom (:kind ci)) (conj (name/->string c))))))
      (vec (sort axioms)))))

(deftest the-kept-answers-are-the-walks
  (let [E @init/env
        ns (->> (keys (:constants E)) (map str) sort (take-nth 37) vec)]
    (is (< 150 (count ns)))
    (doseq [n (concat ["Classical.em" "Quot.sound" "Nat.rec" "List.cons" "Eq.mpr" "funext"] ns)]
      (is (= (walked E n) (a/collect-axioms E n) (a/collect-axioms E n)) n))))

(deftest a-declaration-shared-by-two-environments-gets-each-ones-axioms
  ;; one declaration object, kc.D := kc.T, in two environments: where kc.T is a theorem it
  ;; rests on no axiom, where kc.T is an axiom of the same name and type it rests on kc.T.
  ;; Whichever is asked first, the other's answer is its own
  (let [E @init/env
        nm #(name/from-string %)
        true-t (ke/const (nm "True") [])
        t-thm {:kind :thm :name (nm "kc.T") :level-params [] :type true-t :value (ke/const (nm "True.intro") [])}
        t-ax {:kind :axiom :name (nm "kc.T") :level-params [] :type true-t}
        d {:kind :thm :name (nm "kc.D") :level-params [] :type true-t :value (ke/const (nm "kc.T") [])}
        top {:kind :thm :name (nm "kc.Top") :level-params [] :type true-t :value (ke/const (nm "kc.D") [])}
        e1 (reduce kenv/add-constant E [t-thm d top])
        e2 (reduce kenv/add-constant E [t-ax d top])]
    (testing "the theorem's environment first"
      (is (= [] (a/collect-axioms e1 "kc.Top")))
      (is (= ["kc.T"] (a/collect-axioms e2 "kc.Top")))
      (is (= ["kc.T"] (a/collect-axioms e2 "kc.D"))))
    (testing "and back"
      (is (= [] (a/collect-axioms e1 "kc.Top")))
      (is (= [] (a/collect-axioms e1 "kc.D"))))))

(deftest a-scope-keeps-what-it-does-not-call-stable-to-itself
  ;; a check's own declarations (its models and theorems, their proof terms) are kept for the
  ;; check alone: a process-wide cache that held them kept every check's proofs live, gigabytes
  ;; over a run of specs (writ-c7d.164). What the scope calls stable (Init) stays process-wide
  (let [E @init/env
        nm #(name/from-string %)
        true-t (ke/const (nm "True") [])
        own {:kind :thm :name (nm "kc.Own") :level-params [] :type true-t
             :value (ke/const (nm "Classical.em") [])}
        own2 {:kind :thm :name (nm "kc.Own2") :level-params [] :type true-t :value (ke/const (nm "kc.Own") [])}
        e1 (reduce kenv/add-constant E [own own2])
        stable? #(identical? % (env/lookup E (:name %)))
        scope (a/declaration-scope stable?)
        kept #(set (map :name (a/cached-declarations)))]
    (is (= ["Classical.choice" "Quot.sound" "propext"]
           (binding [a/*declaration-scope* scope] (a/collect-axioms e1 "kc.Own2"))))
    (testing "the check's own declarations are not in the process's caches"
      (is (not-any? #{(nm "kc.Own") (nm "kc.Own2")} (kept))))
    (testing "Init's are"
      (is (contains? (kept) (nm "Classical.em"))))
    (testing "within the scope its answers are kept and the same"
      (is (= ["Classical.choice" "Quot.sound" "propext"]
             (binding [a/*declaration-scope* scope] (a/collect-axioms e1 "kc.Own")))))
    (testing "without a scope the answers are the walk's"
      (is (= (walked e1 "kc.Own2") (a/collect-axioms e1 "kc.Own2"))))))
