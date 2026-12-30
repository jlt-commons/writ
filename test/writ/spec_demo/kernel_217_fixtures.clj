(ns writ.spec-demo.kernel-217-fixtures
  "Fixtures for `writ.lean.clj-model-217-test` placed outside `writ.lean.*` so
   `writ.lean.clj-model.sources/find-source` and `find-constant` genuinely read them.")

(defrecord R [a])

(defn build-r [m] (map->R m))

(def r-const (->R 1))

(defn build-r-const [_] r-const)

(defn build-r-interop [_] (java.util.HashMap.))

(defn build-safe-map [m] (assoc m :a (+ 1 (:a m))))

(defn build-entry [_] (first {1 2}))

(defn bad-vec-builder [_] "wrong")

(defn bad-vec-pred [_] true)

(defn alias-abs [x] (+ x 1))

(def map-entry-const (first {1 2}))
(def bad-kw-a (keyword nil "foo/bar"))
(def bad-kw-b (keyword "foo" "bar"))
(def bad-sym-a (symbol nil "foo/bar"))
(def bad-sym-b (symbol "foo" "bar"))
(def bad-sym-vec-a [bad-sym-a])
(def bad-sym-vec-b [bad-sym-b])
(def good-sym-slash '/)
(def good-sym-core-slash 'clojure.core//)
(def const-num 42)
(def const-computed (+ 20 22))
(def zero-char (char 0))
(def good-char \a)
(def surrogate-char (char 55296))
(def surrogate-char-hi (char 57343))
