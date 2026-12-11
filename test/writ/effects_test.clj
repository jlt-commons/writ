(ns writ.effects-test
  "Effect sets: what a fn does beyond computing its result, inferred from
  its code and what it calls, and pinned by the spec."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.spec :as spec]))

(deftest effects-are-inferred-through-calls
  (is (= {:io ['writ.spec-demo.fx-shell/serve-counted 'writ.spec-demo.fx-shell/serve
               'writ.spec-demo.fx-shell/show 'println]
          :state ['writ.spec-demo.fx-shell/serve-counted 'swap!]}
         (spec/effects-of 'writ.spec-demo.fx-shell/serve-counted)))
  (is (= #{:time} (set (keys (spec/effects-of 'writ.spec-demo.fx-shell/stamp)))))
  (is (= #{:random} (set (keys (spec/effects-of 'writ.spec-demo.fx-shell/pick)))))
  (is (= {} (spec/effects-of 'writ.spec-demo.fx-shell/quiet))))

(deftest a-watch-or-validator-is-state
  ;; it changes what every later update of the reference does
  (is (= {:state ['writ.spec-demo.drawer-mirror/watch! 'add-watch]}
         (spec/effects-of 'writ.spec-demo.drawer-mirror/watch!)))
  (is (= {:state ['writ.spec-demo.drawer-mirror/guard! 'set-validator!]}
         (spec/effects-of 'writ.spec-demo.drawer-mirror/guard!))))

(deftest pinned-effect-sets-that-hold-pass
  (let [r (spec/check 'writ.spec-demo.fx-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (every? #(= :ok (:status %)) (:effects r)))))

(deftest an-effect-set-that-drifts-fails
  (let [r (spec/check 'writ.spec-demo.fx-drift-spec {:seed 42})
        m (:message r)]
    (is (not (:ok r)))
    (testing "an effect the spec does not allow, with how it is reached"
      (is (str/includes? m "`writ.spec-demo.fx-shell/serve-counted` does :state, which its effects do not allow: serve-counted -> swap!") m))
    (testing "an allowed effect the fn does not do"
      (is (str/includes? m "`writ.spec-demo.fx-shell/stamp` is allowed :io, but does none") m))))

(deftest an-unknown-effect-is-refused
  (is (thrown-with-msg? Exception #"effects are among"
        (eval '(do (ns writ.effects-test.bad (:require [writ.spec :refer [spec effects]]))
                   (spec writ.spec-demo.pipeline)
                   (effects handle #{:disk}))))))

(deftest a-widened-or-dropped-effect-set-weakens-the-spec
  (let [old {:ok true :laws [] :effects '{a/f #{:io} a/g #{}}}
        w (:weakened (spec/attest old {:ok true :laws [] :effects '{a/f #{:io :state}}}))]
    (is (= #{['a/f :widened] ['a/g :removed]} (set (map (juxt :effects :what) w))) (pr-str w)))
  (is (:ok (spec/attest {:ok true :laws [] :effects '{a/f #{:io :state}}}
                        {:ok true :laws [] :effects '{a/f #{:io}}}))))
