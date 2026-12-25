(ns writ.quint-tendermint-validity-kernel-test
  "quint-tendermint-validity-spec's obligations at the kernel (writ-c7d.173): with its
  actions called directly, its maps over processes closed records of string keys and Init a
  constant, none is refused before the kernel; Init's is kernel-checked.  The transitions'
  stop in the script, simp past its recursion depth at about 2M heartbeats (writ-c7d.173's
  notes), so the invariant stays tested, and is not claimed proved."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.lean.clj-model.laws :as laws]
            [writ.spec :as spec]
            [writ.spec-demo.quint-tendermint-validity-spec]))

(def ^:private s 'writ.spec-demo.quint-tendermint-validity-spec)

(def ^:private seen
  (delay (let [seen (atom nil)]
           (with-redefs [laws/check-laws (fn [_ rs tenv _] (reset! seen [rs tenv]) {:laws []})]
             (spec/check s {:seed 1 :adequacy false :cache false :more-trials false
                            :search {:max-heartbeats 20000} :kernel true}))
           @seen)))

(defn- kernel [re hb]
  (let [[rs tenv] @seen
        l (some #(when (re-find re (str (:law %))) %) rs)]
    (laws/ensure-session!)
    (laws/check-law s (:law l) (:prop l) tenv {:max-heartbeats hb :timeout-ms 600000})))

(deftest every-obligation-reaches-the-kernel
  (doseq [l (first @seen)
          :let [n (str (:law l))]
          :when (re-find #"#invariant:validity:system:" n)]
    (testing n
      ;; refused before the kernel would be :unsupported-type or :unsupported-form, at 0 heartbeats
      (is (contains? #{:budget :script-failed} (:reason (kernel (re-pattern (str (java.util.regex.Pattern/quote n) "$")) 2000)))))))

(deftest init-is-kernel-checked
  (testing "Init, a constant of type State, meets Validity, as the kernel checks"
    (is (= :checked (:kernel (kernel #"#invariant:validity:start:init$" 3000000))))))
