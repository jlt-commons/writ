(ns writ.source-test
  "Tests for writ.source: the unified source reader, variadic policy, #59 indexing,
   and explicit source registry shared by book, static, kernel sources, boundary,
   and callees (writ-x9d.7)."
  (:require [clojure.java.io :as io]
            [clojure.set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.book :as book]
            [writ.lean.clj-model.boundary :as boundary]
            [writ.lean.clj-model.callees :as callees]
            [writ.lean.clj-model.sources :as sources]
            [writ.lean.clj-model.translate :as tr]
            [writ.source :as source]
            [writ.spec-demo.account-spec]
            [writ.spec-demo.kernel-arities]
            [writ.spec-demo.kernel-multi]
            [writ.spec :as spec]
            [writ.spec-demo.kernel-shadowed :as shadowed]
            [writ.spec-demo.kernel-unreadable]
            [writ.spec-demo.points]
            [writ.spec.behaviour-vars :as bvars]))

(defn sample-fn [x y] (+ x y))

(defn redefinable-fn [x] (+ x 1))

(defrecord ShadowedRec [x])
(def ->ShadowedRec (fn [x] {:shadowed x}))

(deftest read-forms-and-unreadable
  (testing "reads all forms and switches namespace after an initial ns form"
    (let [fs (source/read-forms (java.io.StringReader.
                                 "(ns writ.source-test)\n(def k ::local)\n(defn f [x] x)"))]
      (is (= 3 (count fs)))
      (is (= :writ.source-test/local (nth (second fs) 2)))))
  (testing "reads reader conditionals (:read-cond :allow)"
    (let [fs (source/read-forms (java.io.StringReader.
                                 "(defn g [x] #?(:clj (+ x 1) :cljs (+ x 2)))"))]
      (is (= '[(defn g [x] (+ x 1))] fs))))
  (testing "try-read-forms returns ::unreadable instead of silently truncating"
    (let [url (source/source-url 'writ.spec-demo.kernel-unreadable)
          res (source/try-read-forms url {:ns 'writ.spec-demo.kernel-unreadable})]
      (is (source/unreadable? res))
      (is (str/includes? (::source/unreadable res) "kernel_unreadable.clj"))
      (is (str/includes? (::source/unreadable res) "line 8"))))
  (testing "read-forms throws on unreadable input"
    (is (thrown? Exception
                 (source/read-forms (java.io.StringReader. "(defn a [x] x)\n(def bad #=(+ 1 2))\n(defn b [x] x)")))))
  (testing "top-level user map containing :writ.source/unreadable is not mistaken for a read failure"
    (let [fs (source/try-read-forms
              (java.io.StringReader. "{:writ.source/unreadable \"data\"}\n(defn after [x] x)"))]
      (is (not (source/unreadable? fs)))
      (is (= [{:writ.source/unreadable "data"} '(defn after [x] x)] fs))))
  (testing "book/read-forms is writ.source/read-forms"
    (is (identical? book/read-forms source/read-forms))))

(deftest unified-variadic-policy
  (testing "fixed and well-formed single-arity variadic params"
    (is (= {:fixed '[x y] :rest nil :rest? false :min 2 :max 2}
           (source/parse-params '[x y])))
    (is (= {:fixed '[x] :rest 'more :rest? true :min 1 :max nil}
           (source/parse-params '[x & more])))
    (is (= {:fixed '[k] :rest '{:as opts} :rest? true :min 1 :max nil}
           (source/parse-params '[k & {:as opts}])))
    (is (= {:min 1 :max nil} (source/param-arity '[x & more])))
    (is (false? (source/variadic? '[x y])))
    (is (true? (source/variadic? '[x & more]))))
  (testing "malformed rest parameters are refused"
    (doseq [bad '[[x &] [& a b] [& &]]]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"rest parameter"
                            (source/parse-params bad))
          (pr-str bad))
      (is (nil? (source/parse-params bad {:strict? false})) (pr-str bad)))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"rest parameter"
                          (source/parse-params '[k & {:as opts}] {:simple-rest? true}))))
  (testing "defn-arities accepts single-arity fixed/variadic and multi-arity fixed, refuses multi-arity variadic"
    (is (= 1 (count (source/defn-arities '(defn f [x y] (+ x y))))))
    (is (= 1 (count (source/defn-arities '(defn f [x & more] (count more))))))
    (is (= [1 3] (mapv :min (source/defn-arities '(defn clamp ([x] (clamp x 0 10)) ([x lo hi] x))))))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"variadic arity"
                          (source/defn-arities '(defn bad ([x] x) ([x & ys] ys)))))
    (is (false? (source/valid-defn? '(defn bad ([x] x) ([x & ys] ys)))))
    (is (false? (source/valid-defn? '(defn bad [x &] x))))
    (is (true? (source/valid-defn? '(defn ok [x & ys] ys)))))
  (testing "allow-multi-variadic? permits multi-arity defns with one variadic clause while refusing malformed &"
    (let [arities (source/defn-arities '(defn u ([] #{}) ([a] a) ([a b] a) ([a b & more] more))
                                       {:allow-multi-variadic? true})]
      (is (= [0 1 2 2] (mapv :min arities)))
      (is (= [0 1 2 nil] (mapv :max arities)))
      (is (= [false false false true] (mapv :rest? arities))))
    (is (true? (source/valid-defn? '(defn ok-mv ([x] x) ([x & ys] ys)) {:allow-multi-variadic? true})))
    (is (false? (source/valid-defn? '(defn bad-rest ([x] x) ([x &] x)) {:allow-multi-variadic? true})))
    (is (false? (source/valid-defn? '(defn bad-extra ([x] x) ([x & a b] a)) {:allow-multi-variadic? true})))
    (is (false? (source/valid-defn? '(defn bad-two-var ([x & a] a) ([x y & b] b)) {:allow-multi-variadic? true})))
    (is (false? (source/valid-defn? '(defn bad-dup-fixed ([x] x) ([y] y)) {:allow-multi-variadic? true})))))

(deftest indexing-and-59-reading
  (testing "index-forms handles closed multimethods, defrecords, multi-arity defns (including variadic), and drops malformed &"
    (let [fs '[(ns demo)
               (defrecord Point [x y])
               (defrecord WithMethods [x] Object (toString [_] "x"))
               (defmulti kind first)
               (defmethod kind :a [_] 1)
               (defmethod kind :default [_] 0)
               (defn ok-single [x & more] (count more))
               (defn ok-multi ([x] (ok-multi x 0)) ([x y] (+ x y)))
               (defn ok-multi-var ([x] x) ([x & ys] ys))
               (defn bad-single [x &] x)
               (defn bad-multi ([x] x) ([x & a b] a))
               (def c 42)]
          idx (source/index-forms fs)]
      (is (contains? idx 'kind))
      (is (= #{:a :default} (get-in idx [::source/methods 'kind])))
      (is (= {:record 'Point :fields '[x y] :kind :ctor} (get-in idx [::source/records '->Point])))
      (is (= {:record 'Point :fields '[x y] :kind :map} (get-in idx [::source/records 'map->Point])))
      (is (nil? (get-in idx [::source/records '->WithMethods])))
      (is (contains? idx 'ok-single))
      (is (contains? idx 'ok-multi))
      (is (contains? idx 'ok-multi-var))
      (is (not (contains? idx 'bad-single)))
      (is (not (contains? idx 'bad-multi)))
      (is (= '(def c 42) (get idx 'c)))))
  (testing "clojure.set/union is indexed, resolved via var-defn and find-source, and exposes its fixed 2-arg arity"
    (let [defns (source/read-ns-defns 'clojure.set)
          u-form (get defns 'union)
          vd (source/var-defn #'clojure.set/union)
          ms (sources/find-source #'clojure.set/union)]
      (is (source/defn-form? u-form))
      (is (= 'clojure.set (:ns vd)))
      (is (= u-form (:form vd)))
      (is (= 'clojure.set (:ns ms)))
      (is (= 'fn (first (:form ms))))
      (let [arities (source/defn-arities u-form {:allow-multi-variadic? true})
            parsed (:arities (tr/parse-fn (:form ms)))]
        (is (some #(and (not (:rest? %)) (= 2 (:min %)) (= 2 (:max %))) arities))
        (is (some #(and (:rest? %) (= 2 (:min %)) (nil? (:max %))) arities))
        (is (some #(and (nil? (:rest %)) (= 2 (count (:params %)))) parsed))
        (is (some #(and (some? (:rest %)) (= 2 (count (:params %)))) parsed)))))
  (testing "expand-forms applies #59 reading (records, multimethods, arities)"
    (let [fs (source/expand-forms '[(defrecord Pt [x])
                                    (defmulti tag first)
                                    (defmethod tag :a [_] 1)
                                    (defn f ([x] (f x 0)) ([x y] (+ x y)))])]
      (is (some #(= '->Pt (second %)) fs))
      (is (some #(= 'map->Pt (second %)) fs))
      (is (some #(= 'tag (second %)) fs))
      (is (some #(= 'f%1 (second %)) fs))
      (is (some #(= 'f%2 (second %)) fs)))))

(deftest shared-registry-and-cache
  (testing "callees/model-source-registry shares writ.source/registry"
    (is (identical? callees/model-source-registry source/registry))
    (let [k "writ.source-test/fake-registered"]
      (try
        (source/register! 'writ.source-test 'fake-registered '(fn fake-registered [x] x))
        (is (= {:form '(fn fake-registered [x] x) :ns 'writ.source-test}
               (get @callees/model-source-registry k)))
        (finally
          (swap! source/registry dissoc k)))))
  (testing "forget-sources! and read-namespaces share writ.source/ns-cache"
    (source/forget-sources!)
    (is (= [] (source/read-namespaces)))
    (is (some? (sources/find-source #'writ.spec-demo.kernel-arities/clamp)))
    (is (some? (sources/find-source #'writ.spec-demo.points/->Point)))
    (is (some? (sources/find-source #'clojure.set/union)))
    (is (= ['clojure.set 'writ.spec-demo.kernel-arities 'writ.spec-demo.points]
           (sources/read-namespaces)))
    (is (nil? (sources/find-source #'clojure.core/set)))
    (is (nil? (sources/find-source #'clojure.string/join)))
    (sources/forget-sources!)
    (is (= [] (source/read-namespaces))))
  (testing "absolute filesystem :file metadata still hits ns-cache and read-namespaces when matching source-url"
    (let [v #'sample-fn
          orig-meta (meta v)
          abs-path (.getAbsolutePath (io/file (source/source-url 'writ.source-test)))]
      (try
        (source/forget-sources!)
        (alter-meta! v assoc :file abs-path)
        (is (= '(fn sample-fn [x y] (+ x y)) (:form (sources/find-source v))))
        (is (= ['writ.source-test] (sources/read-namespaces)))
        (finally
          (reset-meta! v orig-meta)
          (source/forget-sources!))))))

(deftest boundary-model-source-uses-writ-source
  (testing "resolves plain defns, closed multimethods, and defrecord constructors"
    (let [s (boundary/model-source 'sample-fn 'writ.source-test)]
      (is (= :source (:from s)))
      (is (= 'writ.source-test (:ns s)))
      (is (= '(fn sample-fn [x y] (+ x y)) (:form s))))
    (let [m (boundary/model-source 'kind 'writ.spec-demo.kernel-multi)]
      (is (= :source (:from m)))
      (is (= 'fn (first (:form m))))
      (is (= 'kind (second (:form m)))))
    (let [r (boundary/model-source '->Point 'writ.spec-demo.points)
          rm (boundary/model-source 'map->Point 'writ.spec-demo.points)]
      (is (= :source (:from r)))
      (is (= '->Point (second (:form r))))
      (is (= :source (:from rm)))
      (is (= 'map->Point (second (:form rm))))))
  (testing "refuses REPL-defined vars and never truncates unreadable files"
    (binding [*ns* (the-ns 'writ.source-test)]
      (eval '(defn repl-only-fn [x] x)))
    (is (= :no-source
           (:reason (try (boundary/model-source 'repl-only-fn 'writ.source-test) nil
                         (catch clojure.lang.ExceptionInfo ex (ex-data ex))))))
    (let [ex (try (boundary/model-source 'before 'writ.spec-demo.kernel-unreadable) nil
                  (catch clojure.lang.ExceptionInfo e e))]
      (is (some? ex))
      (is (str/includes? (ex-message ex) "kernel_unreadable.clj"))
      (is (str/includes? (ex-message ex) "line 8"))))
  (testing "def shadowing a record constructor is refused identically by var-defn and find-source"
    (is (nil? (source/var-defn #'->ShadowedRec)))
    (is (nil? (sources/find-source #'->ShadowedRec)))
    (is (= :no-source
           (:reason (try (boundary/model-source '->ShadowedRec 'writ.source-test) nil
                         (catch clojure.lang.ExceptionInfo ex (ex-data ex)))))))
  (testing "same-name REPL redefinition and missing/unresolvable :file metadata are refused without falling back to source-url"
    (let [v #'redefinable-fn
          orig-val @v
          orig-meta (meta v)]
      (try
        (is (= '(defn redefinable-fn [x] (+ x 1)) (:form (source/var-defn v))))
        (is (= '(fn redefinable-fn [x] (+ x 1)) (:form (sources/find-source v))))
        (binding [*ns* (the-ns 'writ.source-test)]
          (eval '(defn redefinable-fn [x] (* x 10))))
        (is (nil? (source/var-defn v)))
        (is (nil? (sources/find-source v)))
        (is (= :no-source
               (:reason (try (boundary/model-source 'redefinable-fn 'writ.source-test) nil
                             (catch clojure.lang.ExceptionInfo ex (ex-data ex))))))
        (alter-meta! v dissoc :file)
        (is (nil? (source/var-defn v)))
        (is (nil? (sources/find-source v)))
        (is (= :no-source
               (:reason (try (boundary/model-source 'redefinable-fn 'writ.source-test) nil
                             (catch clojure.lang.ExceptionInfo ex (ex-data ex))))))
        (alter-meta! v assoc :file "nonexistent/repl_redef.clj")
        (is (nil? (source/var-defn v)))
        (is (nil? (sources/find-source v)))
        (is (= :no-source
               (:reason (try (boundary/model-source 'redefinable-fn 'writ.source-test) nil
                             (catch clojure.lang.ExceptionInfo ex (ex-data ex))))))
        (finally
          (alter-var-root v (constantly orig-val))
          (reset-meta! v orig-meta)))))
  (testing "reads a file loaded from disk outside the classpath"
    (let [p (io/file (System/getProperty "java.io.tmpdir") (str "writ-source-disk-" (System/nanoTime) ".clj"))]
      (spit p "(ns writ.source-test)\n(defn disk-only-fn [x] (* x 2))\n")
      (try
        (load-file (.getPath p))
        (let [s (boundary/model-source 'disk-only-fn 'writ.source-test)]
          (is (= :source (:from s)))
          (is (= '(fn disk-only-fn [x] (* x 2)) (:form s))))
        (finally
          (io/delete-file p true)))))
  (testing "find-source refuses non-classpath disk-loaded files so kernel cache cannot go stale"
    (let [fresh-ns (symbol (str "writ.disk-temp-" (System/nanoTime)))
          p-fresh (io/file (System/getProperty "java.io.tmpdir")
                           (str "writ-source-fresh-" (System/nanoTime) ".clj"))]
      (spit p-fresh (str "(ns " fresh-ns ")\n(defn fresh-disk-fn [x] (+ x 3))\n"))
      (try
        (source/forget-sources!)
        (load-file (.getPath p-fresh))
        (let [v (ns-resolve fresh-ns 'fresh-disk-fn)]
          (is (nil? (source/source-url fresh-ns)))
          (is (= '(defn fresh-disk-fn [x] (+ x 3)) (:form (source/var-defn v))))
          (is (nil? (source/var-defn v {:classpath-only? true})))
          (is (nil? (sources/find-source v)))
          (is (= [] (sources/read-namespaces))))
        (finally
          (remove-ns fresh-ns)
          (io/delete-file p-fresh true)
          (source/forget-sources!))))
    (let [v #'redefinable-fn
          orig-val @v
          orig-meta (meta v)
          p-over (io/file (System/getProperty "java.io.tmpdir")
                          (str "writ-source-over-" (System/nanoTime) ".clj"))]
      (spit p-over "(ns writ.source-test)\n(defn redefinable-fn [x] (+ x 99))\n")
      (try
        (source/forget-sources!)
        (load-file (.getPath p-over))
        (is (= '(defn redefinable-fn [x] (+ x 99)) (:form (source/var-defn v))))
        (is (nil? (source/var-defn v {:classpath-only? true})))
        (is (nil? (sources/find-source v)))
        (is (= [] (sources/read-namespaces)))
        (finally
          (alter-var-root v (constantly orig-val))
          (reset-meta! v orig-meta)
          (io/delete-file p-over true)
          (source/forget-sources!))))))

(deftest a-definition-that-is-not-the-one-that-runs-is-refused
  (testing "a var defined inside another form, or by the same name after an in-ns, is not modelled from the last top-level defn"
    (is (= [15 6] [(shadowed/twice 5) (shadowed/bump 5)]))
    (source/forget-sources!)
    (doseq [v [#'shadowed/twice #'shadowed/bump]]
      (is (source/unreadable? (source/var-defn v)) (str v))
      (is (= :error (try (sources/find-source v) nil
                         (catch clojure.lang.ExceptionInfo ex
                           (:writ.lean.clj-model.laws/reason (ex-data ex)))))
          (str v))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"last top-level definition"
                            (boundary/model-source (:name (meta v)) 'writ.spec-demo.kernel-shadowed))
          (str v))))
  (testing "one defined once is read, a declare after it or not"
    (is (= '(fn plain [x] (+ x 7)) (:form (sources/find-source #'shadowed/plain))))
    (is (= '(fn redeclared [x] (+ x 9)) (:form (sources/find-source #'shadowed/redeclared))))
    (is (some? (sources/find-source #'shadowed/->Pair)))
    (is (some? (sources/find-source #'shadowed/kind))))
  (testing "a method put in place of the source's from another namespace"
    (let [f (get (methods shadowed/kind) :a)
          other (create-ns 'writ.source-test.other)]
      (try
        (binding [*ns* other]
          (eval '(clojure.core/defmethod writ.spec-demo.kernel-shadowed/kind :a [_] 99)))
        (is (= 99 (shadowed/kind [:a])))
        (is (nil? (sources/find-source #'shadowed/kind)))
        (finally (.addMethod shadowed/kind :a f)
                 (remove-ns 'writ.source-test.other)))
      (is (some? (sources/find-source #'shadowed/kind)))))
  (testing "the prover does not unfold it either: the law is false only where no trial goes"
    (let [r (spec/check 'writ.spec-demo.shadowed-spec {:seed 1 :cache false :adequacy false :coverage false :more-trials false})
          l (first (filter #(= 'four-times (:law %)) (:laws r)))]
      (is (= :tested (:status l)) (:message r))
      (is (= #{:test} (:evidence l))))))

(deftest a-registered-source-stands-while-the-var-holds-its-fn
  (let [v (binding [*ns* (the-ns 'writ.source-test)]
            (eval '(writ.lean.clj-model.callees/defmodel remodelled [x] (+ x 1))))]
    (is (= {:form '(fn remodelled [x] (+ x 1)) :ns 'writ.source-test} (source/registered-source v)))
    (is (= {:form '(fn remodelled [x] (+ x 1)) :ns 'writ.source-test}
           (get (source/registered) "writ.source-test/remodelled")))
    (binding [*ns* (the-ns 'writ.source-test)] (eval '(defn remodelled [x] (+ x 2))))
    (is (nil? (source/registered-source v)))
    (is (= :no-source
           (:reason (try (boundary/model-source 'remodelled 'writ.source-test) nil
                         (catch clojure.lang.ExceptionInfo ex (ex-data ex))))))))

(deftest a-vars-initial-value-is-read-in-its-namespace
  (is (= {'state {::shadowed/mode :idle}}
         (binding [*ns* (the-ns 'user)]
           (bvars/init-values {:target 'writ.spec-demo.kernel-shadowed :behaviour-vars '[[state Any]]})))))

(deftest of-two-definitions-of-a-name-the-later-is-indexed
  (let [index (fn [s] (source/index-forms (source/read-forms (java.io.StringReader. s))))
        fn-then-record (index "(defn ->P [x] x)\n(defrecord P [x])")
        record-then-fn (index "(defrecord P [x])\n(defn ->P [x] x)")
        fn-then-refine (index "(defn Even? [n] true)\n(refine Even [n Int] (even? n))")
        refine-then-fn (index "(s/refine Even [n Int] (even? n))\n(defn Even? [n] true)")]
    (is (nil? (get fn-then-record '->P)))
    (is (= 'P (get-in fn-then-record [::source/records '->P :record])))
    (is (= '(defn ->P [x] x) (get record-then-fn '->P)))
    (is (= '#{map->P} (set (keys (::source/records record-then-fn)))))
    (is (nil? (get fn-then-refine 'Even?)))
    (is (= '{Even? (refine Even [n Int] (even? n))} (::source/refines fn-then-refine)))
    (is (= #{2} (get-in fn-then-refine [::source/lines 'Even?])))
    (is (= '(defn Even? [n] true) (get refine-then-fn 'Even?)))
    (is (= {} (::source/refines refine-then-fn)))))

(deftest a-refinements-predicate-is-read-from-its-refine-form
  (let [v (resolve 'writ.spec-demo.account-spec/Closed?)
        form '(fn Closed? [a] (and (= :Closed (first a)) (zero? (second a))))]
    (is (= form (:form (sources/find-source v))))
    (is (= {:form form :ns 'writ.spec-demo.account-spec}
           (select-keys (boundary/model-source 'writ.spec-demo.account-spec/Closed? 'writ.source-test) [:form :ns])))
    (testing "a refine that is not writ.spec's defines no predicate writ knows"
      (is (nil? (sources/found-defn {:refine '(refine Closed [a Int] (pos? a)) :ns 'writ.source-test} 'Closed?))))))
