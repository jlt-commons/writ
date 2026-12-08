(ns writ.kernel.name
  "Hierarchical names, as Lean's kernel has them: anonymous, or a prefix
  followed by a string or a number.  Nat.succ is (str (str anon \"Nat\")
  \"succ\").

  Ported from Ansatz's kernel (src-java/ansatz/kernel/Name.java,
  Apache 2.0), itself a reimplementation of Lean 4's kernel
  (Apache 2.0, Microsoft Corporation).  See NOTICE.")

(set! *warn-on-reflection* true)

(defn- escape-part
  "A string part as it is written in a dotted name: as is, or as «part»,
  as Lean writes it, when it is empty, holds a dot, is all digits (it
  would read back as a number) or starts with «."
  [^String s]
  (if (or (= "" s)
          (clojure.string/includes? s ".")
          (every? #(Character/isDigit ^char %) s)
          (clojure.string/starts-with? s "\u00ab"))
    (clojure.core/str "\u00ab" s "\u00bb")
    s))

(deftype Name [^long tag ^long hash prefix str ^long num]
  Object
  (equals [this o]
    (or (identical? this o)
        (and (instance? Name o)
             (let [^Name o o]
               (and (== tag (.-tag o)) (== hash (.-hash o))
                    (case tag
                      0 true
                      1 (and (= str (.-str o)) (= prefix (.-prefix o)))
                      2 (and (== num (.-num o)) (= prefix (.-prefix o)))))))))
  (hashCode [_] hash)
  (toString [this]
    (if (zero? tag)
      "[anonymous]"
      (let [s (if (== tag 1) (escape-part str) (clojure.core/str num))
            ^Name p prefix]
        (if (and p (not (zero? (.-tag p))))
          (clojure.core/str (.toString p) "." s)
          s)))))

(def anonymous (Name. 0 0 nil nil 0))

(defn anonymous? [^Name n] (zero? (.-tag n)))
(defn str? [^Name n] (== 1 (.-tag n)))
(defn num? [^Name n] (== 2 (.-tag n)))
(defn prefix [^Name n] (.-prefix n))
(defn string [^Name n] (.-str n))
(defn number [^Name n] (.-num n))

(defn- h [^Name p x]
  (unchecked-add-int (unchecked-multiply-int (if p (.-hash p) 0) 31) (hash x)))

(defn mk-str [p s] (Name. 1 (h p s) p s 0))
(defn mk-num [p i] (Name. 2 (h p i) p nil i))

(defn- parts
  "The parts of dotted string s, a «part» kept whole, dots and all."
  [^String s]
  (loop [i 0, cur (StringBuilder.), out []]
    (if (>= i (count s))
      (conj out [(.toString cur) false])
      (let [c (.charAt s i)]
        (cond
          (and (= c \u00ab) (zero? (.length cur)))
          (let [j (clojure.string/index-of s "\u00bb" (inc i))]
            (if (and j (or (= (inc j) (count s)) (= \. (.charAt s (inc j)))))
              (let [out (conj out [(subs s (inc i) j) true])]
                (if (= (inc j) (count s)) out (recur (+ j 2) (StringBuilder.) out)))
              (recur (inc i) (.append cur c) out)))
          (= c \.) (recur (inc i) (StringBuilder.) (conj out [(.toString cur) false]))
          :else (recur (inc i) (.append cur c) out))))))

(defn from-string
  "The name of dotted string s: \"Nat.succ\"; an all-digit part is a
  number, and «part» is the string part, as toString writes it."
  [^String s]
  (reduce (fn [n [part escaped?]]
            (if (and (not escaped?) (seq part) (every? #(Character/isDigit ^char %) part))
              (mk-num n (parse-long part))
              (mk-str n part)))
          anonymous
          (parts s)))

(defn- limbs [n]
  (loop [p n, out ()]
    (if (or (nil? p) (anonymous? p)) (vec out) (recur (prefix p) (conj out p)))))

(defn compare-names
  "Lean's name::cmp_core: component-wise from the root, a number before a
  string, a proper prefix first."
  [a b]
  (let [la (limbs a), lb (limbs b)]
    (or (first (for [[x y] (map vector la lb)
                     :let [c (cond (not= (.-tag ^Name x) (.-tag ^Name y)) (if (str? x) 1 -1)
                                   (str? x) (compare (string x) (string y))
                                   :else (compare (number x) (number y)))]
                     :when (not (zero? c))]
                 c))
        (compare (count la) (count lb)))))

(defn- macro-scopes? [n]
  (let [n (loop [n n] (if (and n (num? n)) (recur (prefix n)) n))]
    (boolean (and n (str? n) (= "_hyg" (string n))))))

(defn- append-base [n suffix]
  (if (str? n) (mk-str (prefix n) (str (string n) suffix)) (mk-str n suffix)))

(defn append-after
  "Lean's Name.appendAfter: suffix after the base name, macro scopes kept;
  an integer i appends _i."
  [n suffix]
  (let [suffix (if (integer? suffix) (str "_" suffix) suffix)]
    (or (when (macro-scopes? n)
          (loop [at n, scopes []]
            (cond
              (nil? at) nil
              (and (str? at) (= "_@" (string at)))
              (when (prefix at)
                (reduce (fn [out c] (if (str? c) (mk-str out (string c)) (mk-num out (number c))))
                        (mk-str (append-base (prefix at) suffix) "_@")
                        (rseq scopes)))
              :else (recur (prefix at) (conj scopes at)))))
        (append-base n suffix))))

(defn replace-prefix
  "n with prefix p replaced by q, when p is a prefix of n; Lean's
  name::replace_prefix."
  [n p q]
  (cond
    (or (nil? p) (anonymous? p)) n
    (= n p) q
    (anonymous? n) n
    :else (let [np (when (prefix n) (replace-prefix (prefix n) p q))]
            (cond (identical? np (prefix n)) n
                  (str? n) (mk-str np (string n))
                  :else (mk-num np (number n))))))

(def nat (from-string "Nat"))
(def nat-zero (from-string "Nat.zero"))
(def nat-succ (from-string "Nat.succ"))
(def nat-add (from-string "Nat.add"))
(def nat-sub (from-string "Nat.sub"))
(def nat-mul (from-string "Nat.mul"))
(def nat-div (from-string "Nat.div"))
(def nat-mod (from-string "Nat.mod"))
(def nat-pow (from-string "Nat.pow"))
(def nat-gcd (from-string "Nat.gcd"))
(def nat-beq (from-string "Nat.beq"))
(def nat-ble (from-string "Nat.ble"))
(def nat-land (from-string "Nat.land"))
(def nat-lor (from-string "Nat.lor"))
(def nat-xor (from-string "Nat.xor"))
(def nat-shift-left (from-string "Nat.shiftLeft"))
(def nat-shift-right (from-string "Nat.shiftRight"))
(def nat-rec (from-string "Nat.rec"))
(def eq-name (from-string "Eq"))
(def bool-true (from-string "Bool.true"))
(def bool-false (from-string "Bool.false"))
(def string-name (from-string "String"))
(def string-mk (from-string "String.mk"))
(def string-of-list (from-string "String.ofList"))
(def list-cons (from-string "List.cons"))
(def list-nil (from-string "List.nil"))
(def char-name (from-string "Char"))
(def char-of-nat (from-string "Char.ofNat"))
(def out-param (from-string "outParam"))
(def semi-out-param (from-string "semiOutParam"))
(def eager-reduce (from-string "eagerReduce"))
(def quot-name (from-string "Quot"))
(def quot-mk (from-string "Quot.mk"))
(def quot-lift (from-string "Quot.lift"))
(def quot-ind (from-string "Quot.ind"))
