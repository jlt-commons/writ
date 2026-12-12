(ns writ.quint-itf-conformance-test
  "Quint's ITF tests as conformance tests of writ's EDN trace format (writ.trace): the cases
  of quint/test/itf.test.ts and the Rust evaluator's src/itf.rs tests (Copyright 2022
  Informal Systems, Apache-2.0), each Quint trace written as the writ trace that carries
  the same states and values.

  ITF is JSON, so it encodes what JSON lacks: an integer as {\"#bigint\": \"2\"}, a set as
  {\"#set\": [...]}, a tuple as {\"#tup\": [...]}, a map as {\"#map\": [[k v] ...]}, a
  variant as a record {tag, value}, the unit as {tag: \"UNIT\"}, and each state's position
  as \"#meta\": {index: i}.  A writ trace is EDN, whose values are Clojure's own: an
  integer is a number of any size, a set a set, a tuple a vector, a map a map (any keys), a
  record a map of keyword keys, a variant a vector tagged by a keyword, [:A 2], the unit [],
  and a state's position its index in :states.  So where ITF's tests check an encoding,
  these check that the value comes back as it went out, of the same type.

  Not ported: evaluator/tests/deserialization_tests.rs reads Quint's IR (QuintOutput JSON),
  not ITF, and writ reads no Quint IR; listed in bd writ-c7d.15."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.trace :as trace]))

(defn- states-trace
  "A writ trace over vars whose states are the maps of var values ms, each a step a entered."
  [vars ms]
  (trace/trace {:source :quint-itf-test} (for [m ms] (merge {:kind :step :step 'a} m)) {:vars vars}))

(defn- round-trip [t] (first (trace/read-traces (pr-str t))))

(defn- types-of [x] (map type (tree-seq coll? seq x)))

(deftest converts-two-states
  ;; toItf(['x', 'y'], [{ x: 2, y: true }, { x: 3, y: false }])
  (let [t (states-trace '[x y] '[{x 2, y true} {x 3, y false}])]
    (is (= [] (trace/problems t)))
    (is (= '[x y] (:vars t)))
    (testing "each state carries every var, in order; its index is its place in :states"
      (is (= '[[2 true] [3 false]] (mapv (juxt 'x 'y) (:states t)))))
    (testing "and it comes back from its text as it was"
      (is (= t (round-trip t))))))

(def ^:private all-kinds
  ;; { a: 2, b: "hello", c: 1000000000000000000, d: Set(5, 6), e: { foo: 3, bar: true },
  ;;   f: (7, "myStr"), g: Map(1 -> "a", 2 -> "b", 3 -> "c"), h: Map(), i: Map(1 -> "a"),
  ;;   j: variant("A", 2) }
  '{a 2, b "hello", c 1000000000000000000, d #{5 6}, e {:foo 3, :bar true}, f [7 "myStr"],
    g {1 "a", 2 "b", 3 "c"}, h {}, i {1 "a"}, j [:A 2]})

(deftest converts-all-kinds
  (let [vars '[a b c d e f g h i j]
        t (states-trace vars [all-kinds])
        back (round-trip t)]
    (is (= [] (trace/problems t)))
    (is (= t back))
    (testing "each value comes back of its own type, not an encoding of it"
      (is (= (types-of (:states t)) (types-of (:states back))))
      (is (set? ('d (first (:states back)))))
      (is (vector? ('f (first (:states back)))))
      (is (map? ('g (first (:states back))))))
    (testing "integers past a long, which ITF writes as #bigint, are EDN's own"
      (let [big (states-trace '[c] '[{c 100000000000000000000N}])]
        (is (= big (round-trip big)))
        (is (= 100000000000000000000N ('c (first (:states (round-trip big))))))))))

(deftest ints-are-written-as-themselves
  ;; src/itf.rs ints_are_written_as_bigint: -1, 0 and 1 go out as {"#bigint": "n"} and come
  ;; back equal; in EDN they go out as -1, 0 and 1
  (doseq [n [-1 0 1]]
    (let [t (states-trace '[x] [{'x n}])]
      (is (str/includes? (pr-str t) (str "x " n)))
      (is (= n ('x (first (:states (round-trip t)))))))))

(deftest converts-unit-type-from-apalache
  ;; Apalache's { a: () } is { tag: "UNIT" }; writ's unit, the empty tuple, is []
  (let [t (states-trace '[a] '[{a []}])]
    (is (= t (round-trip t)))
    (is (= [] ('a (first (:states (round-trip t))))))))

(deftest does-not-confuse-records-with-a-tag-field-for-variants
  ;; { ledger: [{ tag: "pay", amount: 100, dir: variant("D", { from_p: "A", to_p: "B" }) }] }:
  ;; ITF encodes a variant as a record {tag, value}, so a record with a tag field could be
  ;; read as one; EDN needs no encoding, so neither is read as the other
  (let [ledger [{:tag "pay" :amount 100 :dir [:D {:from_p "A" :to_p "B"}]}]
        t (states-trace '[ledger] [{'ledger ledger}])]
    (is (= t (round-trip t)))
    (is (= ledger ('ledger (first (:states (round-trip t))))))))

(deftest values-read-normalized
  ;; ofItfNormalized: Set(3, 2, 1), { c: 3, b: 2, a: 1 } and Map("c" -> 3, "b" -> 2, "a" -> 1)
  ;; read as the same values as written in order
  (let [unordered "{:writ/trace 1 :meta {} :vars [a b c]
                    :states [{:kind :step :step s, a #{3 2 1}, b {:c 3 :b 2 :a 1}, c {\"c\" 3 \"b\" 2 \"a\" 1}}]
                    :loop nil}"
        ordered (states-trace '[a b c] '[{a #{1 2 3}, b {:a 1 :b 2 :c 3}, c {"a" 1 "b" 2 "c" 3}}])]
    (is (= (:states ordered)
           (mapv #(assoc % :step 'a) (:states (first (trace/read-traces unordered))))))))

(deftest a-trace-is-checked-as-itf-checks-one
  (testing "a state may carry only the vars the trace names"
    (is (some #(str/includes? % "neither a field of a state nor one of :vars")
              (trace/problems (states-trace '[x] '[{x 1, y 2}])))))
  (testing "a lasso's loop is the index of a state"
    (is (= [] (trace/problems (assoc (states-trace '[x] '[{x 1} {x 2}]) :loop 1))))
    (is (some #(str/includes? % ":loop") (trace/problems (assoc (states-trace '[x] '[{x 1}]) :loop 1))))
    (is (some #(str/includes? % ":loop") (trace/problems (assoc (states-trace '[x] '[{x 1}]) :loop -1)))))
  (testing "a lasso comes back with its loop"
    (let [t (assoc (states-trace '[x] '[{x 1} {x 2}]) :loop 1)]
      (is (= t (round-trip t)))))
  (testing "meta is kept, and keys a reader does not know are kept as they are"
    (let [t (assoc (states-trace '[x] '[{x 1}]) :meta {:source :walk :status :violation :description "x"})]
      (is (= t (round-trip t)))))
  (testing "a value no text can carry, as ITF's #unserializable and a Quint lambda, is named"
    ;; Quint's to_itf panics on a lambda; writ names it, before it writes text no reader takes
    (let [t (states-trace '[f] [{'f inc}])]
      (is (some #(re-find #"state 1's `f` holds .* which EDN cannot carry" %) (trace/problems t))))
    (is (some #(re-find #"state 1's :value holds" %)
              (trace/problems (trace/trace {} [{:kind :step :step 'a :value {:k (atom 1)}}]))))
    (is (some #(re-find #":meta holds" %)
              (trace/problems (trace/trace {:in (Object.)} [{:kind :step :step 'a}]))))))
