(ns writ.kernel.action-certificate-evidence-test
  "An action property's model check certificate (writ-c7d.96): built by the kernel with the
  laws, over the same system as the induction's (writ.lean.action), so the kernel checks
  each transition's laws cover R at its start; recorded in the kernel evidence, and held
  there by writ.bundle.kernel to □[A]_v of its system and to the laws' statements. Each
  forgery is refused."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [writ.bundle :as bundle]
            [writ.bundle.kernel :as bk]
            [writ.lean.action :as action]
            [writ.lean.clj-model.laws :as laws]
            [writ.spec :as spec]
            [writ.spec-demo.action-tally-mc-spec]))

(def ^:private sn 'writ.spec-demo.action-tally-mc-spec)

(def ^:private dir
  (str (System/getProperty "java.io.tmpdir") "/writ-action-certificate-evidence-" (System/nanoTime)))

(def ^:private checked
  ;; the check, its bundle, and what it gave the kernel's laws check (to run it again)
  (delay (let [p (str dir "/tally.bundle")
               args (atom nil)
               check-laws laws/check-laws]
           (io/make-parents p)
           {:report (with-redefs [laws/check-laws (fn [& xs] (reset! args xs) (apply check-laws xs))]
                      (spec/check sn {:seed 42 :adequacy false :cache false :kernel {} :bundle p}))
            :bundle p
            :args @args})))

(defn- temporal [nm] (first (filter #(= nm (:property %)) (:temporals (:report @checked)))))

(defn- kernel-verify [ev] (bk/verify ev (set (map :law (:laws ev)))))

(deftest the-kernel-builds-the-certificate-and-the-bundle-carries-it
  (let [t (temporal 'total-rises)
        ev (edn/read-string (slurp (str (:bundle @checked) ".kernel.edn")))
        [c & more] (:certificates ev)]
    (is (= :proved (:verdict t)) (:text t))
    (testing "the kernel's verdict is the certificate's, G.mc over the laws' theorems"
      (is (= :kernel-checked (get-in t [:kernel :status])))
      (is (re-find #"\.mc$" (str (get-in t [:kernel :certificate])))))
    (is (empty? more))
    (is (= 'total-rises (:property c)))
    (is (= (str (:system c) ".always") (:theorem c)))
    (testing "each transition's laws discharge both its obligations, K_i then O_i"
      (let [os (:obligations c) k (quot (count os) 2)]
        (is (= (take k os) (drop k os)))))
    (let [r (bundle/verify (:bundle @checked))]
      (is (:ok r) (pr-str (select-keys r [:error :detail])))
      (is (= [{:property 'total-rises :system (:system c)}] (:kernel-certificates r))))))

(defn- forged
  "The kernel evidence of the check's laws checked again with writ.lean's fns redefined as
  redefs says, and what writ.bundle.kernel/verify makes of it."
  [redefs]
  (let [[spec-ns results tenv opts] (:args @checked)
        ev (:evidence (with-redefs-fn redefs #(laws/check-laws spec-ns results tenv opts)))]
    (is (seq (:certificates ev)) "the forged certificate was not built")
    (let [r (kernel-verify ev)]
      [(:ok r) (:error r) (get-in r [:detail :why])])))

(defn- certificate-with
  "writ.lean.action/certificate! with its hyps changed by g."
  [g]
  (let [build action/certificate!]
    (fn [G ps ts whole? hyps] (build G ps ts whole? (g hyps)))))

(defn- blocks-at [hyps] (first (keep-indexed (fn [j parts] (when (some :pred parts) j)) hyps)))

(deftest a-forged-action-certificate-is-refused
  (testing "G.always of a weaker statement: True"
    (let [[ok err why] (forged {#'action/always-theorem-form
                                (fn [G _ps _ts _ob _whole?] (list 'a/theorem (symbol (str G ".always")) [] 'True '(exact True.intro)))
                                #'action/check-always! (fn [_G _ps thm] {:theorem (str thm) :axioms []})})]
      (is (= [false :kernel-certificate-rejected] [ok err]))
      (is (re-find #"does not state □\[A\]_v" (str why)))))
  (testing "a transition's laws replaced by True"
    (let [[ok err] (forged {#'action/certificate!
                            (certificate-with #(assoc % 0 [{:statement 'True :theorem "True.intro"}]))})]
      (is (= [false :kernel-certificate-rejected] [ok err]))))
  (testing "a transition's blocks stated of a predicate that always holds"
    (let [[ok err why] (forged {#'action/certificate!
                                (certificate-with (fn [hyps]
                                                    (let [j (blocks-at hyps)
                                                          {:keys [n theorems]} (first (hyps j))]
                                                      (assoc hyps j [{:pred '(fn [i :- Nat] True) :n n
                                                                      :theorems (mapv (constantly "True.intro") theorems)}]))))})]
      (is (= [false :kernel-certificate-rejected] [ok err]))
      (is (re-find #"block 0 is not what the law" (str why))))))

(deftest the-kernel-refuses-a-certificate-that-misses-a-block
  ;; as writ.lean.reachable's: the laws given for each obligation are its own, every block
  (let [[spec-ns results tenv opts] (:args @checked)
        cert (fn [g] (-> (with-redefs [action/certificate! (certificate-with g)]
                           (laws/check-laws spec-ns results tenv opts))
                         :certificates (get [:action 'total-rises])))]
    (testing "as built"
      (is (= :kernel-checked (:status (cert identity)))))
    (testing "a block law dropped"
      (is (= :not-checked (:status (cert (fn [hyps] (update-in hyps [(blocks-at hyps) 0 :theorems] (comp vec rest))))))))))
