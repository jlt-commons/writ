(ns writ.trusted-base-test
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.hash :as hash]))

(defn- file-bytes [path]
  (let [out (java.io.ByteArrayOutputStream.)]
    (with-open [in (io/input-stream (io/file path))] (io/copy in out))
    (.toByteArray out)))

(deftest trusted-base-manifest-pins-current-sources
  (let [manifest (edn/read-string (slurp "docs/trusted-base.edn"))
        files (:files manifest)
        paths (mapv :path files)]
    (is (= 1 (:version manifest)))
    (is (= paths (vec (sort paths))))
    (is (= (count paths) (count (distinct paths))))
    (doseq [{:keys [path sha256 bytes?]} files]
      (testing path
        (is (.exists (io/file path)))
        (is (= sha256 (if bytes?
                        (hash/sha256-bytes (file-bytes path))
                        (hash/sha256 (slurp path)))))))))

(deftest trusted-base-documentation-refers-to-the-manifest
  (is (str/includes? (slurp "docs/trusted-base.md") "docs/trusted-base.edn")))

(deftest changed-trusted-content-does-not-match-its-pinned-hash
  (let [{:keys [path sha256]} (first (:files (edn/read-string (slurp "docs/trusted-base.edn"))))
        changed (str (slurp path) "\n;; deliberate trusted-base drift\n")]
    (is (not= sha256 (hash/sha256 changed)))))
