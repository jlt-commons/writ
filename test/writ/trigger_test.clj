(ns writ.trigger-test
  (:require [clojure.test :refer [deftest is]]
            [writ.prove.symbolic :as sym]
            [writ.spec :as spec]
            [writ.trigger :as t]))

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


(deftest matches-variables-and-compound-key-syntax
  (let [env {:vars #{'x} :known-pure #{'f}
             :equal (fn [a b] (when (and (integer? a) (integer? b)) (= a b)))}]
    (is (= {'x 1} (t/match-term 'x 1 env)))
    (is (= {'x 1} (t/match-term '(f x) '(f 1) env)))
    (is (nil? (t/match-term '(f x) '(g 1) env)))
    (is (= {'x 1} (t/match-term 'x 1 (assoc env :bindings {'x 1}))))
    (is (nil? (t/match-term 'x 2 (assoc env :bindings {'x 1}))))
    (is (nil? (t/match-term 'x 2 (assoc env :bindings {'x 1}
                                         :equal (fn [_ _] nil)))))))

(deftest matcher-never-evaluates-compound-patterns
  (let [env {:vars #{'x} :known-pure #{'f}
             :eval (fn [_] (throw (ex-info "pattern evaluated" {})))
             :equal =}]
    (is (= {'x 1} (t/match-term '(f x) '(f 1) env)))))

(deftest matches-tuples-and-alternatives-consistently
  (let [env {:vars #{'x 'y} :known-pure #{'f} :equal =}]
    (is (= {'x 1 'y 2}
           (t/match-pattern '[x y] [1 2] env)))
    (is (nil? (t/match-pattern '[x x] [1 2] env)))
    (is (= {'x 1}
           (some #(t/match-pattern % [1 1] env) '[[y z] [x x]])))
    (is (nil? (t/match-pattern '[x] [1 2] env)))))

(deftest validates-trigger-coverage-and-known-names
  (is (t/covered? '[[x] [(f x)]] '[x]))
  (is (t/covered? '[[x y]] '[x y]))
  (is (not (t/covered? '[[x]] '[x y])))
  (is (not (t/covered? '[[1]] '[x])))
  (is (thrown-with-msg? Exception #"unknown value `g`"
        (t/match-term '(g x) '(g 1) {:vars #{'x} :known-pure #{'f} :equal =}))))
