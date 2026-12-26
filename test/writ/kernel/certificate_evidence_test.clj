(ns writ.kernel.certificate-evidence-test
  "A model check's certificate in a bundle's kernel evidence (writ-c7d.95): writ.bundle.kernel
  holds G.holds to holds% of the invariant's system and G.mc to the system's assumptions
  from what the laws state, and writ.bundle holds the certificate to the one a check of
  the spec makes. Each forgery is refused."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [writ.bundle :as bundle]
            [writ.canonical :as canonical]
            [writ.hash :as hash]
            [writ.lean.reachable :as reach]
            [writ.spec :as spec]
            [writ.spec-demo.counter-mc-blocks-spec]))

(def ^:private sn 'writ.spec-demo.counter-mc-blocks-spec)

(def ^:private dir
  (str (System/getProperty "java.io.tmpdir") "/writ-certificate-evidence-" (System/nanoTime)))

(defn- checked!
  "The path of the bundle a kernel check of the counter writes, R in blocks of two states
  (two block laws per transition), under name nm, with writ.lean.reachable's fns redefined
  as redefs says ({var f})."
  [nm redefs]
  (let [p (str dir "/" nm "/counter.bundle")]
    (io/make-parents p)
    (with-redefs-fn redefs #(spec/check sn {:seed 1 :adequacy false :cache false :kernel {} :bundle p}))
    p))

(def ^:private built (delay (checked! "built" {})))

(defn- evidence [p] (edn/read-string (slurp (str p ".kernel.edn"))))

(defn- with-evidence!
  "A copy of the bundle at p under name nm, its kernel evidence changed by g, named by its
  sha256 and the bundle's id made again."
  [p nm g]
  (let [b (edn/read-string (slurp p))
        text (hash/pr-full (g (evidence p)))
        b (assoc-in b [:kernel :sha256] (hash/sha256 text))
        b (assoc b :id (canonical/content-id (dissoc b :id)))
        q (str dir "/" nm "/counter.bundle")]
    (io/make-parents q)
    (spit q (hash/pr-full b))
    (spit (str q ".kernel.edn") text)
    q))

(defn- update-cert [g] (fn [ev] (update-in ev [:certificates 0] g)))

(defn- drop-block-law
  "Obligations os with each transition's first block law left out."
  [os]
  (mapv (fn [parts] (mapv #(cond-> % (:blocks %) (update :laws (comp vec rest))) parts)) os))

(defn- refusal [p] (let [r (bundle/verify p)] [(:ok r) (:error r)]))

(deftest the-evidence-records-the-certificate-and-verify-checks-it
  (let [ev (evidence @built)
        [c & more] (:certificates ev)
        r (bundle/verify @built)]
    (is (empty? more))
    (is (= 'non-negative (:invariant c)))
    (is (= (str (:system c) ".holds") (:theorem c)))
    (is (= (str (:system c) ".mc") (:certificate c)))
    (testing "each transition's blocks by their laws, two blocks each"
      (is (= [2 2] (keep #(:blocks (first %)) (:obligations c)))))
    (is (:ok r) (pr-str (select-keys r [:error :detail])))
    (is (= [{:invariant 'non-negative :system (:system c)}] (:kernel-certificates r)))))

(deftest a-certificate-the-check-does-not-make-is-refused
  (testing "of another invariant"
    (is (= [false :kernel-certificate-mismatch]
           (refusal (with-evidence! @built "other-invariant" (update-cert #(assoc % :invariant 'positive)))))))
  (testing "of another spec's system"
    (let [G "WritInd.writ_spec_demo_counter_mc_other_spec_1234abcd"]
      (is (= [false :kernel-certificate-mismatch]
             (refusal (with-evidence! @built "other-system"
                        (update-cert #(assoc % :system G :theorem (str G ".holds") :certificate (str G ".mc")))))))))
  (testing "with a block's law left out of its obligation"
    (is (= [false :kernel-certificate-mismatch]
           (refusal (with-evidence! @built "dropped-law" (update-cert #(update % :obligations drop-block-law)))))))
  (testing "dropped, the bundle claims no certificate"
    (let [r (bundle/verify (with-evidence! @built "no-certificate" #(dissoc % :certificates)))]
      (is (:ok r))
      (is (nil? (:kernel-certificates r))))))

(defn- forged
  "The refusal of the bundle a check writes with writ.lean.reachable redefined so."
  [nm redefs]
  (let [p (checked! nm redefs)
        r (bundle/verify p)]
    ;; the forgery went through the check: its evidence claims the certificate
    (is (seq (:certificates (evidence p))) (str nm ": the forged certificate was not built"))
    [(:ok r) (:error r) (get-in r [:detail :why])]))

(defn- holds-of
  "A theorem form G.holds stating statement, proved by tactics."
  [statement & tactics]
  (fn [G _ts _n] (list* 'a/theorem (symbol (str G ".holds")) [] statement tactics)))

(defn- about-A
  "holds-theorem-form, its statement and its last step of the strengthening A in place of I:
  a theorem as true, of a different invariant."
  [form-of]
  (fn [G ts n]
    (let [form (vec (form-of G ts n))
          A (symbol (str G ".Theory.A")) I (symbol (str G ".Theory.I"))
          ;; (apply (Writ.RTS.Invariant.mono .. p-ia p-i)): p-i of A
          [ap mono] (nth form 4)
          mono (concat (butlast mono) [(walk/postwalk-replace {I A} (last mono))])]
      (-> form
          (update 3 #(walk/postwalk-replace {I A} %))
          (assoc 4 (list ap mono))
          (assoc (dec (count form)) '(exact (And.right h)))
          seq))))

(def ^:private unchecked-holds (fn [_G thm] {:theorem (str thm) :axioms []}))

(defn- certificate-with
  "writ.lean.reachable/certificate! with its hyps changed by g."
  [g]
  (let [build reach/certificate!]
    (fn [G ps ts hyps] (build G ps ts (g hyps)))))

(defn- blocks-at [hyps] (first (keep-indexed (fn [j parts] (when (some :pred parts) j)) hyps)))

(deftest a-certificate-of-another-statement-is-refused
  (testing "G.holds of a weaker invariant: True"
    (let [[ok err why] (forged "weaker" {#'reach/holds-theorem-form (holds-of 'True '(exact True.intro))
                                         #'reach/check-holds! unchecked-holds})]
      (is (= [false :kernel-certificate-rejected] [ok err]))
      (is (re-find #"does not state holds%" (str why)))))
  (testing "G.holds of a different invariant: the strengthening A, which also holds"
    (let [[ok err why]
          (forged "strengthening"
                  {#'reach/holds-theorem-form (about-A @#'reach/holds-theorem-form)
                   #'reach/check-holds! unchecked-holds})]
      (is (= [false :kernel-certificate-rejected] [ok err]))
      (is (re-find #"does not state holds%" (str why))))))

(deftest a-certificate-on-other-assumptions-is-refused
  (testing "a law's obligation assumed outright"
    (let [[ok err] (forged "bare" {#'reach/certificate! (certificate-with #(assoc % 1 []))})]
      (is (= [false :kernel-certificate-rejected] [ok err]))))
  (testing "a law's statement replaced by True"
    (let [[ok err] (forged "true-law" {#'reach/certificate!
                                       (certificate-with #(assoc % 1 [{:statement 'True :theorem "True.intro"}]))})]
      (is (= [false :kernel-certificate-rejected] [ok err]))))
  (testing "a transition's blocks stated of a predicate that always holds"
    (let [[ok err why] (forged "true-blocks"
                               {#'reach/certificate!
                                (certificate-with (fn [hyps]
                                                    (let [j (blocks-at hyps)
                                                          {:keys [n theorems]} (first (hyps j))]
                                                      (assoc hyps j [{:pred '(fn [i :- Nat] True) :n n
                                                                      :theorems (mapv (constantly "True.intro") theorems)}]))))})]
      (is (= [false :kernel-certificate-rejected] [ok err]))
      (is (re-find #"block 0 is not what the law" (str why)))))
  (testing "a transition's blocks stated of one block fewer"
    (let [[ok err] (forged "fewer-blocks"
                           {#'reach/certificate!
                            (certificate-with (fn [hyps]
                                                (let [j (blocks-at hyps)]
                                                  (update-in hyps [j 0] #(-> % (update :n dec) (update :theorems (comp vec butlast)))))))})]
      (is (= [false :kernel-certificate-rejected] [ok err])))))
