(ns writ.instrument-wrap-test
  "Wrapping the fns a spec signs and assumes, from more than one thread."
  (:require [clojure.test :refer [deftest is]]
            [writ.spec.instrument :as ins]
            [writ.spec-demo.tally-spec]))

(deftest a-wrap-another-thread-starts-waits-for-the-first
  ;; two checks of one spec at once: the second must not read the var while the first is
  ;; between noting its original fn and installing the wrapper, or it takes the first's
  ;; wrapper for the original and its unwrap! leaves that wrapper installed for good
  (let [e (ins/entry 'writ.spec-demo.tally-spec nil)
        original @#'clojure.core/frequencies
        inside (promise)
        release (promise)
        checked @#'writ.spec.instrument/checked
        holder (promise)
        first-wrap (future
                     (deliver holder (Thread/currentThread))
                     (with-redefs [writ.spec.instrument/checked
                                   (fn [nm & args]
                                     ;; held while wrapping frequencies, on this thread only
                                     (when (and (= 'clojure.core/frequencies nm)
                                                (identical? @holder (Thread/currentThread)))
                                       (deliver inside true)
                                       @release)
                                     (apply checked nm args))]
                       (ins/wrap! e)))
        _ (deref inside 60000 nil)
        second-wrap (future (ins/wrap! e))]
    (try
      (is (= ::waiting (deref second-wrap 300 ::waiting)))
      (deliver release true)
      (is (some #{#'clojure.core/frequencies} @first-wrap))
      (is (not-any? #{#'clojure.core/frequencies} @second-wrap))
      (ins/unwrap! (concat @first-wrap @second-wrap))
      (is (identical? original @#'clojure.core/frequencies))
      (finally (deliver release true)))))
