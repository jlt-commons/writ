(ns writ.writ-version-test
  "The writ-version a proof cache is kept by: every source writ loads, and
  the Lean data it reads, read again on each check."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [writ.canonical :as canonical]
            [writ.hash :as hash]
            [writ.spec :as spec]
            [writ.spec.prove :as prove]))

(defn- copy-tree!
  "Copy the files under from (a classpath root) whose path is under writ/
  into to."
  [from to]
  (let [from (io/file from)
        base (count (str (.getPath from) "/"))]
    (doseq [f (file-seq (io/file from "writ")) :when (.isFile f)]
      (let [dst (io/file to (subs (.getPath f) base))]
        (.mkdirs (.getParentFile dst))
        (io/copy f dst)))))

(defn- temp-roots
  "A copy of writ's src and resources roots in a fresh directory, as the
  roots the version reads."
  []
  (let [dir (io/file (str ".target/writ-version-test-" (System/currentTimeMillis) "-" (rand-int 1000000)))
        src (io/file dir "src")
        res (io/file dir "resources")]
    (copy-tree! "src" src)
    (copy-tree! "resources" res)
    [src res]))

(defn- append! [f text]
  (spit f (str (slurp f) text)))

(deftest the-version-follows-an-edit-within-one-process
  (let [roots (temp-roots)
        f (io/file (first roots) "writ/spec/prove.clj")
        v0 (prove/writ-version roots)]
    (is (= v0 (prove/writ-version roots)) "unchanged sources, the same version")
    (append! f "\n;; an edit\n")
    (let [v1 (prove/writ-version roots)]
      (is (not= v0 v1) "an edit changes the version")
      (testing "the same length, new content and mtime"
        (let [text (slurp f)
              same-len (str (subs text 0 (- (count text) 2)) "x\n")]
          (spit f same-len)
          (.setLastModified f (+ 2000 (.lastModified f)))
          (is (not= v1 (prove/writ-version roots))))))))

(deftest every-writ-source-is-in-the-version
  (let [roots (temp-roots)
        files (set (map first (prove/version-files roots)))]
    (testing "files the old hand list left out"
      (doseq [p ["writ/kernel/tc.clj" "writ/kernel/reduce.clj" "writ/lean/core.clj"
                 "writ/spec/behaviour.clj" "writ/spec/action.clj" "writ/bundle.clj"]]
        (is (contains? files p) p)))
    (testing "the Lean data the kernel and the meta layer read"
      (doseq [p ["writ/kernel/init.ndjson.gz" "writ/lean/init-attrs.ndjson.gz"
                 "writ/lean/init-matchers.ndjson.gz" "writ/lean/init-instances.tsv.gz"]]
        (is (contains? files p) p)))
    (testing "an edit to the kernel changes the version"
      (let [v0 (prove/writ-version roots)]
        (append! (io/file (first roots) "writ/kernel/tc.clj") "\n;; a kernel fix\n")
        (is (not= v0 (prove/writ-version roots)))))
    (testing "a change to the bundled Lean data changes the version"
      (let [v0 (prove/writ-version roots)
            f (io/file (second roots) "writ/kernel/init.ndjson.gz")]
        (with-open [out (io/output-stream f :append true)] (.write out (byte-array [0])))
        (is (not= v0 (prove/writ-version roots)))))))

(deftest the-classpath-version-reads-the-whole-source-root
  (let [files (set (map first (prove/version-files (prove/writ-roots))))]
    (is (contains? files "writ/kernel/tc.clj"))
    (is (contains? files "writ/kernel/init.ndjson.gz"))
    (is (< 200 (count files)))))

(deftest a-cached-proof-is-not-reused-after-a-source-change
  (let [roots (temp-roots)
        dir (str ".target/writ-version-cache-" (System/currentTimeMillis))
        check #(binding [prove/*writ-roots* roots]
                 (spec/check 'writ.spec-demo.court-spec {:seed 42 :cache-dir dir :adequacy false}))
        proved #(filter (fn [l] (= :proved (:status l))) (:laws %))
        first-run (check)
        again (check)]
    (is (seq (proved first-run)))
    (is (seq (proved again)))
    (is (every? :cached (proved again)) "the same sources: the cache is read")
    (append! (io/file (first roots) "writ/kernel/tc.clj") "\n;; a kernel fix\n")
    (let [after (check)]
      (is (seq (proved after)))
      (is (not-any? :cached (:laws after)) "a source changed: nothing is taken from the cache"))))

(deftest a-repl-print-limit-truncates-no-key
  (testing "the version, under the limits a REPL sets, still sees every file"
    (let [roots (temp-roots)
          v0 (binding [*print-length* 20 *print-level* 3] (prove/writ-version roots))]
      ;; the last file by name, past the first 20
      (append! (io/file (first roots) "writ/work.clj") "\n;; an edit\n")
      (is (not= v0 (binding [*print-length* 20 *print-level* 3] (prove/writ-version roots))))))
  (testing "pr-full prints whole"
    (is (= "[1 2 3 [4 [5]]]" (binding [*print-length* 2 *print-level* 1] (hash/pr-full [1 2 3 [4 [5]]])))))
  (testing "content ids and canonical text are the same under the limits"
    (let [v {:a (vec (range 50)) :b [[[[[[1]]]]]]}]
      (is (= (canonical/encode v) (binding [*print-length* 5 *print-level* 2] (canonical/encode v))))
      (is (not= (binding [*print-length* 5] (canonical/content-id v))
                (binding [*print-length* 5] (canonical/content-id (assoc v :a (vec (range 51))))))))))

(deftest roots-that-are-not-directories
  (testing "a jar is read whole, by its name and digest"
    (let [dir (io/file (str ".target/writ-version-jar-" (System/currentTimeMillis)))
          jar (io/file dir "writ.jar")]
      (.mkdirs dir)
      (spit jar "one")
      (let [v0 (prove/writ-version [jar])]
        (is (= ["writ.jar"] (map first (prove/version-files [jar]))))
        (spit jar "two")
        (.setLastModified jar (+ 2000 (.lastModified jar)))
        (is (not= v0 (prove/writ-version [jar]))))))
  (testing "resources that are neither are read by content"
    (let [files (prove/version-files [{:resources ["writ/kernel/tc.clj" "writ/kernel/init.ndjson.gz" "writ/no-such.clj"]}])]
      (is (= ["writ/kernel/init.ndjson.gz" "writ/kernel/tc.clj"] (map first files))))))
