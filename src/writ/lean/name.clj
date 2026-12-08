(ns writ.lean.name
  "The name API the meta layer is written against: Ansatz's
  ansatz.kernel.name over writ.kernel.name.

  Ported from Ansatz's src/ansatz/kernel/name.clj (Apache 2.0).  See
  NOTICE."
  (:require [clojure.string]
            [writ.kernel.name :as n]))

(defn anonymous [] n/anonymous)
(defn mk-str "parent.s" [parent s] (n/mk-str (or parent n/anonymous) s))
(defn mk-num "parent.k" [parent k] (n/mk-num (or parent n/anonymous) (long k)))
(defn anonymous? [x] (or (nil? x) (n/anonymous? x)))
(defn str-name? [x] (and (some? x) (n/str? x)))
(defn num-name? [x] (and (some? x) (n/num? x)))
(defn name-prefix [x] (when (some? x) (n/prefix x)))
(defn name-component [x]
  (when (some? x)
    (cond (n/str? x) (n/string x)
          (n/num? x) (n/number x))))

(defn binder
  "A binder or local user name as Lean has it: a Name is kept, a string
  or symbol is the atomic name of that one component, nil is anonymous."
  [x]
  (cond (instance? writ.kernel.name.Name x) x
        (nil? x) n/anonymous
        (symbol? x) (n/mk-str n/anonymous (str x))
        (string? x) (n/mk-str n/anonymous x)
        :else (throw (ex-info "a binder name must be a Name, a string or a symbol" {:name x}))))

(defn ->string
  "x's components joined with dots, as Ansatz's Name.toString: no escaping,
  so an atomic binder name `MsTree.cnt` prints as the symbol that wrote it
  (the kernel name's own printing writes «MsTree.cnt»)."
  [x]
  (if (anonymous? x)
    "[anonymous]"
    (loop [x x parts ()]
      (if (anonymous? x)
        (clojure.string/join "." parts)
        (recur (n/prefix x) (conj parts (str (name-component x))))))))

(defn from-string [s] (n/from-string s))

(defn append-core
  "Lean's Name.appendCore: b's components after a's, scopes uninterpreted."
  [a b]
  (loop [x b parts ()]
    (if (anonymous? x)
      (reduce (fn [p part]
                (if (str-name? part) (mk-str p (name-component part)) (mk-num p (name-component part))))
              a parts)
      (recur (name-prefix x) (conj parts x)))))

(defn has-macro-scopes?
  "Lean's Name.hasMacroScopes: trailing numbers preceded by _hyg."
  [x]
  (loop [x x]
    (cond (num-name? x) (recur (name-prefix x))
          (str-name? x) (= "_hyg" (name-component x))
          :else false)))

(defn erase-macro-scopes
  "Lean's Name.eraseMacroScopes."
  [x]
  (if-not (has-macro-scopes? x)
    x
    (loop [x x]
      (cond (anonymous? x) (anonymous)
            (and (str-name? x) (= "_@" (name-component x))) (name-prefix x)
            :else (recur (name-prefix x))))))

(defn append-after
  "Lean's Name.appendAfter: suffix after the base name (h -> h'), macro
  scopes kept."
  [x suffix]
  (n/append-after x suffix))
