(ns writ.trigger-test
  (:require [clojure.test :refer [deftest is]]
            [writ.prove.symbolic :as sym]
            [writ.spec :as spec]))

(deftest trigger-returns-the-body-and-preserves-patterns
  (is (= 42 (spec/trigger [[x]] 42)))
  (let [r (sym/formula {:types '{xs (Vec Nat)} :defs {} :tenv {}}
                       []
                       '[:call every? [:fn [x] [:call -trigger [:lit "[[x]]"] [:call pos? x]]] xs])]
    (is (= '[[x]] (:trigger (first (:quants @(:st r))))))))

(deftest trigger-validates-pattern-vectors
  (is (thrown-with-msg? Exception #"no alternatives"
        (macroexpand-1 '(writ.spec/trigger [] true))))
  (is (thrown-with-msg? Exception #"pattern vector"
        (macroexpand-1 '(writ.spec/trigger [x] true))))
  (is (thrown-with-msg? Exception #"nonempty"
        (macroexpand-1 '(writ.spec/trigger [[]] true)))))

(deftest trigger-rejects-nested-annotation-positions
  (is (thrown-with-msg? Exception #"whole predicate body"
        (sym/formula {:types '{xs (Vec Nat)} :defs {} :tenv {}}
                     []
                     '[:call every?
                       [:fn [x]
                        [:call if
                         [:call pos? x]
                         [:call -trigger [:lit "[[x]]"] [:call pos? x]]
                         [:call neg? x]]]
                       xs]))))
