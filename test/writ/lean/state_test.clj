(ns writ.lean.state-test
  "The namespaces generated declaration forms are evaluated in."
  (:require [clojure.test :refer [deftest is]]
            [writ.lean.state :as state]))

(deftest a-namespace-is-seen-only-once-it-is-set-up
  ;; the first caller is held inside the set-up; a second caller must wait for it, not take
  ;; the namespace create-ns has already made and evaluate in it before its aliases exist
  (let [sym (symbol (str "writ.lean.state-test.made" (System/nanoTime)))
        entered (promise)
        release (promise)
        first-call (future (state/prepared-ns sym (fn [n]
                                                    (deliver entered true)
                                                    @release
                                                    (binding [*ns* n] (require '[clojure.string :as s])))))
        _ @entered
        second-call (future (state/prepared-ns sym (fn [_] (throw (ex-info "set up twice" {})))))]
    (try
      (is (= ::waiting (deref second-call 300 ::waiting)))
      (deliver release true)
      (is (identical? @first-call @second-call))
      (is (= 'clojure.string (ns-name (get (ns-aliases @second-call) 's))))
      (finally (deliver release true) (remove-ns sym)))))
