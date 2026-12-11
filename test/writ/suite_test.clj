(ns writ.suite-test
  "Checks on the test suite itself."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]))

(defn- test-files []
  (->> (file-seq (io/file "test"))
       (map str)
       (filter #(str/ends-with? % "_test.clj"))
       sort))

(defn- reading-ns
  "A namespace to read a file's forms in: its ns form's aliases, so ::alias/kw reads."
  [ns-form]
  (let [n (create-ns (gensym "writ.suite-read-"))]
    (doseq [clause (rest ns-form)
            :when (and (seq? clause) (= :require (first clause)))
            spec (rest clause)
            :when (vector? spec)
            :let [[target & opts] spec
                  as (:as (apply hash-map (if (odd? (count opts)) (butlast opts) opts)))]
            :when as]
      (create-ns target)
      (binding [*ns* n] (alias as target)))
    n))

(defn- top-level-forms [path]
  (with-open [r (java.io.PushbackReader. (io/reader path))]
    (let [ns-form (read r)]
      (binding [*ns* (reading-ns ns-form)]
        (loop [forms [ns-form]]
          (let [form (read {:eof ::eof :read-cond :allow} r)]
            (if (= ::eof form) forms (recur (conj forms form)))))))))

(defn- deftest? [form]
  (and (seq? form) (#{'deftest 'clojure.test/deftest 't/deftest} (first form))))

(deftest every-deftest-is-top-level
  ;; A deftest inside another's body is only defined once the outer one runs, so
  ;; the runner skips it on the first pass and runs it on the next in the same process.
  (doseq [path (test-files)]
    (testing path
      (doseq [form (top-level-forms path)
              :when (seq? form)
              :let [inner (mapv second (filter deftest? (rest (tree-seq coll? seq form))))]]
        (is (empty? inner) (str (second form) " holds " (pr-str inner)))))))
