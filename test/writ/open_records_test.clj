(ns writ.open-records-test
  "A record type is open (README, Records): a map with keys the record does not name is
  one of its values.  The kernel route reads it so, its named entries and any others
  (`CljM.openRec`), so it never checks a law that holds of closed records alone; a
  refinement of (Closed {...}) is the record with no other keys, which it reads closed.
  The tester draws a record now and then with a key it does not name."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.walk :as walk]
            [writ.bundle.kernel :as bk]
            [writ.lean.clj-model :as m]
            [writ.lean.config :as config]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model.split :as split]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.fit :as fit]
            [writ.spec.gen :as wgen]
            [writ.spec.prop :as prop]
            [writ.spec.surface :as surface]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as tcp]
            writ.spec-demo.bin-search-open-spec
            writ.spec-demo.bin-search-spec
            writ.spec-demo.drawer-spec
            writ.spec-demo.points
            writ.spec-demo.family-nan-broken
            writ.spec-demo.kernel-laws
            writ.spec-demo.open-records-spec
            writ.spec-demo.points-open-spec))

(use-fixtures :once core-support/isolated-session)

(def ^:private K 'writ.spec-demo.kernel-laws)

(def ^:private ab
  {:writ.spec/refines {'AB {:var 'x :base '{:a Int :b Int} :pred-form '(writ.spec/closed? x #{:a :b})}
                       'ABPos {:var 'x :base '{:a Int :b Int} :pred-form '(and (writ.spec/closed? x #{:a :b}) (pos? (:a x)))}}})

(defn- kernel [law prop & [tenv]]
  (kl/ensure-session!)
  (:kernel (kl/check-law K law prop (or tenv {}) {})))

(deftest a-law-of-closed-records-alone-is-not-checked
  (testing "true of {:a .. :b ..} but not of {:a .. :b .. :c ..}"
    (doseq [[law prop] [['count-two '(forall [m {:a Int :b Int}] (= 2 (count m)))]
                        ['keys-two '(forall [m {:a Int :b Int}] (= #{:a :b} (set (keys m))))]
                        ['eq-built '(forall [m {:a Int :b Int}] (= m {:a (:a m) :b (:b m)}))]
                        ['no-c '(forall [m {:a Int :b Int}] (not (contains? m :c)))]
                        ['nested '(forall [s {:in {:a Int}}] (= 1 (count (:in s))))]
                        ['in-a-list '(forall [ms (List {:a Int})] (= (count ms) (count (filter #(= 1 (count %)) ms))))]
                        ['nine-keys '(forall [m {:a Int :b Int :c Int :d Int :e Int :f Int :g Int :h Int :i Int}]
                                       (= 9 (count m)))]]]
      (is (= :not-checked (kernel law prop)) (str law))))
  (testing "nor one that reads the order of a record's keys, which code may build in any"
    (is (= :not-checked (kernel 'first-a '(forall [m {:a Int :b Int}] (= :a (first (keys m))))))))
  (testing "nor of a closed one"
    (is (= :not-checked (kernel 'closed-first-a '(forall [m AB] (= :a (first (keys m)))) ab)))))

(deftest a-law-of-the-named-keys-is-checked
  (doseq [[law prop] [['in-a-list '(forall [xs (List {:id Nat :tag Keyword})] (= (count xs) (count (map :id xs))))]
                      ['get-assoc '(forall [m {:a Int :b Int}, x Int] (= x (:a (assoc m :a x))))]
                      ['get-other '(forall [m {:a Int :b Int}, x Int] (= (:b m) (:b (assoc m :a x))))]
                      ['update '(forall [m {:a Int :b Int}] (= (inc (:a m)) (:a (update m :a inc))))]
                      ['destructure '(forall [m {:a Int :b Int}] (let [{:keys [a b]} m] (= (+ a b) (+ (:a m) (:b m)))))]
                      ['has-a '(forall [m {:a Int :b Int}] (contains? m :a))]
                      ['nested '(forall [s {:in {:a Int}}, x Int] (= x (get-in (assoc-in s [:in :a] x) [:in :a])))]
                      ['opt-read '(forall [m {:a (Opt Int) :b Int}, x Int] (= x (:b (assoc m :b x))))]
                      ['nine-keys '(forall [m {:a Int :b Int :c Int :d Int :e Int :f Int :g Int :h Int :i Int}, x Int]
                                     (= x (:i (assoc m :i x))))]]]
    (is (= :checked (kernel law prop)) (str law)))
  (testing "and one that reads or changes an optional key the record lacks: its other entries hold
            none of its keys (writ.lean.clj-model.open)"
    (doseq [[law prop] [['opt-absent '(forall [m {:a (Opt Int) :b Int}] (= (:b m) (:b (assoc m :a 1))))]
                        ['opt-absent-get '(forall [m {:a (Opt Int) :b Int}, x Int] (= x (:a (assoc m :a x))))]
                        ['opt-absent-twice '(forall [m {:a (Opt Int) :b Int}, x Int] (= x (:a (assoc (assoc m :a 1) :a x))))]
                        ['opt-absent-read '(forall [m {:a (Opt Int) :b Int}] (or (nil? (:a m)) (integer? (:a m))))]
                        ['opt-absent-dissoc '(forall [m {:a (Opt Int) :b Int}] (= (:b m) (:b (dissoc m :a))))]
                        ['opt-absent-gone '(forall [m {:a (Opt Int) :b Int}] (not (contains? (dissoc m :a) :a)))]]]
      (is (= :checked (kernel law prop)) (str law))))
  (testing "a count of the named entries and the others: true of every record"
    (is (= :checked (kernel 'count-at-least '(forall [m {:a Int :b Int}] (<= 2 (count m)))))))
  (testing "but not one that holds only when the record lacks a key it does not name"
    (doseq [[law prop] [['opt-absent-c '(forall [m {:a (Opt Int) :b Int}] (nil? (:c (assoc m :a 1))))]
                        ['opt-absent-nil '(forall [m {:a (Opt Int) :b Int}] (nil? (:a m)))]
                        ['dissoc-c '(forall [m {:a Int :b Int}] (= 2 (count (dissoc m :c))))]
                        ['assoc-count '(forall [m {:a (Opt Int) :b Int}] (= 2 (count (assoc m :a 1))))]]]
      (let [r (kl/check-law K law prop {} {})]
        (is (= :not-checked (:kernel r)) (str law))))))

(deftest a-record-held-in-a-record-is-walked-by-reduction
  ;; regression: a lookup on a closed map whose values are open records was left folded
  ;; and stepped by lemmas, as though it walked their other entries; quint's lock ran
  ;; out of its budget so
  (let [tenv {:writ.spec/refines {'S {:var 'x :base '{:x {:at Int} :y {:at Int}}
                                      :pred-form '(writ.spec/closed? x #{:x :y})}}}
        rest-folded? @#'split/rest-folded?
        folded (atom 0)]
    (with-redefs [split/rest-folded? (fn [st x] (let [r (rest-folded? st x)] (when r (swap! folded inc)) r))]
      (is (= :checked (kernel 'nested-at '(forall [s S, p (Or :x :y), v Int]
                                             (= v (get-in (assoc-in s [p :at] v) [p :at])))
                              tenv))))
    (is (zero? @folded))))

(deftest an-absent-opt-key-is-in-no-part-of-the-record
  ;; why the open record's other entries drop every key the record names: writ's check of
  ;; the type takes an Opt key nil or absent, and refuses it holding another value
  (is (prop/conforms? '{:a (Opt Int)} {:a nil} {}))
  (is (prop/conforms? '{:a (Opt Int)} {} {}))
  (is (prop/conforms? '{:a (Opt Int)} {:b "x"} {}))
  (is (not (prop/conforms? '{:a (Opt Int)} {:a "x"} {}))))

(deftest an-open-record's-other-entries-hold-none-of-its-keys
  (kl/ensure-session!)
  (let [ks '(CljM.V.vcons (CljM.V.vkw "a") (CljM.V.vcons (CljM.V.vkw "b") CljM.V.vnil))]
    (testing "the rest's entries of the record's keys are dropped, an absent one's too"
      (is (= {:some {:a 1 :c 3}} (m/evaluate (list 'CljM.openRec (m/encode {:a 1}) ks (m/encode {:a 5 :b 4 :c 3})))))
      (is (= {:some {:c 3}} (m/evaluate (list 'CljM.openRec (m/encode nil) ks (m/encode {:b 4 :c 3}))))))
    (testing "a key that compares with none of them is kept"
      (is (= {:some {:a 1 "a" 2 ['a] 3}}
             (m/evaluate (list 'CljM.openRec (m/encode {:a 1}) ks (m/encode {"a" 2 ['a] 3}))))))))

(deftest a-record-equals-itself
  (testing "one local on both sides of = is one object, equal to itself whatever its other entries"
    (is (= :checked (kernel 'eq-self '(forall [m {:a Int :b Int}] (= m m)))))
    (is (= :checked (kernel 'eq-self-let '(forall [m {:a Int :b Int}] (let [n m] (= n n)))))))
  (testing "in the model: true of any value but a number, which is compared"
    (kl/ensure-session!)
    (doseq [v [{:a 1} [1.5] nil "s" 2 1.5]]
      (is (= {:some true} (m/evaluate (list 'CljM.eqSelf (m/encode v)))) (pr-str v))))
  (testing "its negation is not"
    (is (= :not-checked (kernel 'neq-self '(forall [m {:a Int :b Int}] (not= m m)))))))

(deftest a-law-stuck-on-the-other-keys-is-refused-at-once
  (testing "the proof stops where it needs the other entries, without spending its budget"
    ;; counted in heartbeats, not timed: :ms also holds the work done off the clock (the
    ;; session, the model's lemmas), and a loaded machine stretches both. A law refused at
    ;; once beats a few ten thousand times; its budget runs to hundreds of millions.
    (kl/ensure-session!)
    (doseq [[law prop] [['count-two '(forall [m {:a Int :b Int}] (= 2 (count m)))]
                        ['eq-built '(forall [m {:a Int :b Int}] (= m {:a (:a m) :b (:b m)}))]
                        ['no-c '(forall [m {:a Int :b Int}] (not (contains? m :c)))]
                        ['keys-two '(forall [m {:a Int :b Int}] (= #{:a :b} (set (keys m))))]]]
      (let [r (kl/check-law K law prop {} {})
            beats (:heartbeats r)]
        (is (= :open-record (:reason r)) (str law))
        (is (< beats 100000) (str law " took " beats " heartbeats")))))
  (testing "an assoc of the same key twice equals itself only if the other entries do: a NaN among
            them is unequal to itself on Jolt, so the law is false and is not checked"
    (is (false? (let [n ##NaN m {:a 1 :z n}] (= (assoc m :a 2) (assoc m :a 2)))))
    (is (= :not-checked (kernel 'assoc-eq '(forall [m {:a Int :b Int}, x Int] (= (assoc m :a x) (assoc m :a x))))))))

(deftest a-keyword-the-record-does-not-name-is-read-whatever-the-others-hold
  ;; writ-c7d.77, writ-c7d.92: the other entries may hold :c or not, but a keyword compares
  ;; with any key, so an assoc, dissoc or lookup of it answers (writ.lean.clj-model.open's
  ;; findKw, assocKw, dissocKw), and a law that holds either way is checked
  (doseq [[law prop] [['assoc-other-map '(forall [m {:a Int :b Int}, x Int] (map? (assoc m :c x)))]
                      ['assoc-other-get '(forall [m {:a Int :b Int}, x Int] (= x (:c (assoc m :c x))))]
                      ['assoc-other-keeps '(forall [m {:a Int :b Int}, x Int] (= (:a m) (:a (assoc m :c x))))]
                      ['assoc-other-opt '(forall [m {:a (Opt Int) :b Int}, x Int] (= (:a m) (:a (assoc m :c x))))]
                      ['lookup-other '(forall [m {:a Int}] (or (nil? (:c m)) (some? (:c m))))]
                      ['contains-other '(forall [m {:a Int}] (boolean? (contains? m :c)))]
                      ['dissoc-other-keeps '(forall [m {:a Int}] (= (:a m) (:a (dissoc m :c))))]
                      ['count-after-assoc '(forall [m {:a Int :b Int}, x Int] (<= 2 (count (assoc m :c x))))]]]
    (is (= :checked (kernel law prop)) (str law)))
  (testing "but not one that holds only of some of the values they may hold there, refused at once"
    (kl/ensure-session!)
    (doseq [[law prop] [['nil-c '(forall [m {:a Int}] (nil? (:c m)))]
                        ['int-c '(forall [m {:a Int}] (or (nil? (:c m)) (integer? (:c m))))]
                        ['count-dissoc '(forall [m {:a Int :b Int}] (= 2 (count (dissoc m :c))))]
                        ['size '(forall [m {:a Int}] (= 1 (count m)))]]]
      (let [r (kl/check-law K law prop {} {})]
        (is (= :open-record (:reason r)) (str law))
        (is (< (:heartbeats r) 100000) (str law " took " (:heartbeats r) " heartbeats")))))
  (testing "nor a round trip compared whole: a NaN among the other entries is unequal to itself"
    (is (false? (let [m {:a 1 :z ##NaN}] (= (dissoc (assoc m :c 1) :c) (dissoc m :c)))))
    (is (= :not-checked (kernel 'assoc-dissoc '(forall [m {:a Int}, x Int] (= (dissoc (assoc m :c x) :c) (dissoc m :c))))))))

(deftest find-of-a-keyword-the-record-does-not-name
  ;; writ-c7d.104: find walks the entries with CljM.findEC, stepped past the other entries by
  ;; CljM.findEC_kw (a keyword) and CljM.findEC_absent (a key the record names)
  (testing "on Jolt: the entry's key is the keyword looked up"
    (is (= [:c 1] (find {:a 1 :c 1} :c)))
    (is (nil? (find {:a 1} :c))))
  (doseq [[law prop] [['find-kw '(forall [m {:a Int}] (or (nil? (find m :c)) (= :c (key (find m :c)))))]
                      ['find-opt '(forall [m {:a (Opt Int) :b Int}] (or (nil? (find m :a)) (= :a (key (find m :a)))))]
                      ['find-assoc '(forall [m {:a Int}, x Int] (= [:c x] (find (assoc m :c x) :c)))]]]
    (is (= :checked (kernel law prop)) (str law)))
  (testing "a law true only of some other entries is refused"
    (is (some? (find {:a 1 :c 2} :c)))
    (doseq [[law prop] [['find-nil '(forall [m {:a Int}] (nil? (find m :c)))]
                        ['find-some '(forall [m {:a Int}] (some? (find m :c)))]
                        ['find-assoc-0 '(forall [m {:a Int}, x Int] (= [:c 0] (find (assoc m :c x) :c)))]
                        ['find-opt-nil '(forall [m {:a (Opt Int) :b Int}] (nil? (find m :a)))]]]
      (is (= :not-checked (kernel law prop)) (str law)))))

(deftest dissoc-of-a-keyword-the-record-does-not-name
  ;; #250: CljM.restOf deduplicates duplicate keyword keys via CljM.dedupKw (identity on
  ;; every Clojure map, whose keys are distinct), giving CljM.distinctKw_restOf and
  ;; CljM.findKw_dissocKw_self without an extra assumption
  (kl/ensure-session!)
  (testing "CljM.dedupKw drops duplicate keyword entries and leaves real maps and non-keyword keys intact"
    (let [dup '(CljM.V.vmap
                (CljM.V.ventry (CljM.V.vkw "c") (CljM.V.vlong 1)
                               (CljM.V.ventry (CljM.V.vkw "c") (CljM.V.vlong 2)
                                              (CljM.V.ventry (CljM.V.vstr "c") (CljM.V.vlong 3)
                                                             CljM.V.vnil))))
          ks '(CljM.V.vcons (CljM.V.vkw "a") CljM.V.vnil)]
      (is (= {:some {:a 0 :c 1 "c" 3}}
             (m/evaluate (list 'CljM.openRec (m/encode {:a 0}) ks dup))))
      (is (= {:some {:a 0 "c" 3}}
             (m/evaluate (list 'Option.bind (list 'CljM.openRec (m/encode {:a 0}) ks dup)
                               '(fn [v :- CljM.V] (CljM.dissoc v (CljM.V.vkw "c")))))))))
  (testing "lookup, find, get, keyword call and contains? after dissoc of :c are checked unconditionally"
    (let [nine-opt '{:a (Opt Int) :b (Opt Int) :c (Opt Int) :d (Opt Int) :e Int :f Int :g Int :h Int :i Int}]
      (doseq [[law prop] [['find-dissoc '(forall [m {:a Int}] (nil? (find (dissoc m :c) :c)))]
                          ['get-dissoc '(forall [m {:a Int}] (nil? (get (dissoc m :c) :c)))]
                          ['kw-dissoc '(forall [m {:a Int}] (nil? (:c (dissoc m :c))))]
                          ['contains-dissoc '(forall [m {:a Int}] (not (contains? (dissoc m :c) :c)))]
                          ['find-dissoc-assoc-c '(forall [m {:a Int}] (nil? (find (dissoc (assoc m :c 1) :c) :c)))]
                          ['find-dissoc-assoc-d '(forall [m {:a Int}] (nil? (find (dissoc (assoc m :d 1) :c) :c)))]
                          ['find-dissoc-opt '(forall [m {:a (Opt Int) :b Int}] (nil? (find (dissoc m :c) :c)))]
                          ['find-dissoc-opt-assoc-a '(forall [m {:a (Opt Int) :b Int}] (nil? (find (dissoc (assoc m :a 1) :c) :c)))]
                          ['find-dissoc-nine-opt (list 'forall ['m nine-opt] '(nil? (find (dissoc m :z) :z)))]]]
        (let [r (kl/check-law K law prop {} {})]
          (is (= :checked (:kernel r)) (str law " " (:detail r)))
          (is (nil? (:assumes r)) (str law " assumed: " (:assumes r)))
          (is (every? kl/allowed-axioms (:axioms r)) (str law " axioms: " (:axioms r)))))))
  (testing "unsound twins remain refused"
    (is (some? (find (dissoc {:a 1 :c 2} :d) :c)))
    (is (nil? (find (dissoc {:a 1 :c 2} :c) :c)))
    (doseq [[law prop] [['find-dissoc-other '(forall [m {:a Int}] (nil? (find (dissoc m :d) :c)))]
                        ['find-without-dissoc '(forall [m {:a Int}] (nil? (find m :c)))]
                        ['some-find-dissoc '(forall [m {:a Int}] (some? (find (dissoc m :c) :c)))]]]
      (let [r (kl/check-law K law prop {} {})]
        (is (= [:not-checked :open-record] [(:kernel r) (:reason r)]) (str law))
        (is (< (:heartbeats r) 100000) (str law " took " (:heartbeats r) " heartbeats"))))))

(deftest get-and-val-of-find-on-an-open-record
  ;; #250: (val (find m :c)) throws on absent :c, and (= (get m :c) (val (find m :c))) is false
  ;; on Jolt when :c holds ##NaN; guarded writ.spec/same checks under plain-rest via CljM.plain_findKw,
  ;; and typed guards like integer? check with = directly
  (kl/ensure-session!)
  (testing "on Jolt: absent :c throws in val, ##NaN breaks =, and writ.spec/same holds"
    (is (= :threw (try (val (find {:a 1} :c)) (catch Exception _ :threw))))
    (let [m-nan {:a 1 :c ##NaN}
          m-int {:a 1 :c 2}]
      (is (false? (= (get m-nan :c) (val (find m-nan :c)))))
      (is (true? (spec/same (get m-nan :c) (val (find m-nan :c)))))
      (is (true? (= (get m-int :c) (val (find m-int :c)))))))
  (testing "guarded writ.spec/same checks under the plain-rest assumption"
    (doseq [[law prop] [['same-some-find '(forall [m {:a Int}] (=> (some? (find m :c)) (writ.spec/same (get m :c) (val (find m :c)))))]
                        ['same-or-nil-find '(forall [m {:a Int}] (or (nil? (find m :c)) (writ.spec/same (get m :c) (val (find m :c)))))]
                        ['same-contains '(forall [m {:a Int}] (=> (contains? m :c) (writ.spec/same (get m :c) (val (find m :c)))))]
                        ['same-opt-some-find '(forall [m {:a (Opt Int) :b Int}] (=> (some? (find m :c)) (writ.spec/same (get m :c) (val (find m :c)))))]]]
      (let [r (kl/check-law K law prop {} {})]
        (is (= [:checked kl/plain-rest-assumption] [(:kernel r) (:assumes r)]) (str law " " (:detail r)))
        (is (every? kl/allowed-axioms (:axioms r)) (str law " axioms: " (:axioms r))))))
  (testing "named keys and integer-guarded rest keys check with = without extra assumptions"
    (doseq [[law prop] [['eq-rest-int '(forall [m {:a Int}] (=> (and (some? (find m :c)) (integer? (get m :c))) (= (get m :c) (val (find m :c)))))]
                        ['eq-named-a '(forall [m {:a Int}] (= (get m :a) (val (find m :a))))]
                        ['eq-named-opt-a '(forall [m {:a (Opt Int)}] (=> (some? (find m :a)) (= (get m :a) (val (find m :a)))))]]]
      (let [r (kl/check-law K law prop {} {})]
        (is (= :checked (:kernel r)) (str law " " (:detail r)))
        (is (nil? (:assumes r)) (str law " assumed: " (:assumes r)))
        (is (every? kl/allowed-axioms (:axioms r)) (str law " axioms: " (:axioms r))))))
  (testing "unguarded and unrestricted = laws remain refused for soundness"
    (doseq [[law prop] [['eq-unguarded '(forall [m {:a Int}] (= (get m :c) (val (find m :c))))]
                        ['eq-guarded-nan '(forall [m {:a Int}] (=> (some? (find m :c)) (= (get m :c) (val (find m :c)))))]
                        ['eq-guarded-number-nan '(forall [m {:a Int}] (=> (and (some? (find m :c)) (number? (get m :c))) (= (get m :c) (val (find m :c)))))]
                        ['same-unguarded '(forall [m {:a Int}] (writ.spec/same (get m :c) (val (find m :c))))]
                        ['same-wrong-key '(forall [m {:a Int}] (=> (some? (find m :c)) (writ.spec/same (get m :d) (val (find m :c)))))]]]
      (let [r (kl/check-law K law prop {} {})]
        (is (= [:not-checked :open-record] [(:kernel r) (:reason r)]) (str law))
        (is (< (:heartbeats r) 100000) (str law " took " (:heartbeats r) " heartbeats")))))
  (testing "exported theorems using CljM.dedupKw, findKw_dissocKw_self and plain_findKw replay cleanly in the kernel"
    (let [laws [{:law 'find-dissoc-export
                 :status :proved
                 :prop '(forall [m {:a Int}] (nil? (find (dissoc m :c) :c)))}
                {:law 'same-get-val-find-export
                 :status :proved
                 :prop '(forall [m {:a Int}] (=> (some? (find m :c)) (writ.spec/same (get m :c) (val (find m :c)))))}]
          out (kl/check-laws K laws {} {})
          verified (bk/verify (:evidence out) #{'find-dissoc-export 'same-get-val-find-export})]
      (is (:ok verified) (pr-str verified))
      (is (= ['find-dissoc-export 'same-get-val-find-export] (:kernel-checked verified)))
      (is (= {'same-get-val-find-export kl/plain-rest-assumption} (:kernel-assumes verified))))))

(deftest an-open-record's-other-entries-may-have-record-keys
  ;; a keyword is never a record: `=` of the two is false, so dropping a record's keys from
  ;; the other entries keeps a key that is a record, and a law over an open record ranges
  ;; over maps with one
  (kl/ensure-session!)
  (let [rk '(CljM.V.vrec "R" CljM.V.vnil)
        ks '(CljM.V.vcons (CljM.V.vkw "a") CljM.V.vnil)]
    (is (false? (= :a (writ.spec-demo.points/->Point 1 2))))
    (is (= {:some false} (m/evaluate (list 'CljM.eq '(CljM.V.vkw "a") rk))))
    (is (= {:some 2} (m/evaluate (list 'Option.bind (list 'CljM.openRec (m/encode {:a 1}) ks
                                                          (list 'CljM.V.vmap (list 'CljM.V.ventry rk '(CljM.V.vlong 2) 'CljM.V.vnil)))
                                       'CljM.count)))))
  (is (= :not-checked (kernel 'no-record-key '(forall [m {:a Int}] (every? (fn [[k v]] (not (record? k))) m))))))

(defn- drawer-law
  "The drawer's behaviour law nm, its fns qualified."
  [nm]
  (let [sn 'writ.spec-demo.drawer-spec
        l (first (filter #(= nm (:name %)) (bh/behaviour-laws sn (get @spec/registry sn))))
        fns (ns-interns 'writ.spec-demo.drawer)]
    (walk/postwalk #(if (and (symbol? %) (nil? (namespace %)) (contains? fns %)) (symbol "writ.spec-demo.drawer" (name %)) %)
                   (:prop l))))

(deftest the-drawer's-steps-are-checked-over-any-order
  ;; writ-c7d.92: an order may hold keys :in does not name, :drawer among them; a step that
  ;; assocs :drawer is checked whatever they are
  (kl/ensure-session!)
  (doseq [nm '[drawer:take-cash drawer:take-cash:vars drawer:take-cash:paid:ensures drawer:give-cash drawer:give-cash:vars]]
    (is (= :checked (:kernel (kl/check-law 'writ.spec-demo.drawer-spec nm (drawer-law nm) {} {}))) (str nm)))
  (testing "but not its :changes compared with =, false of an order that holds a NaN under another key"
    (is (false? (let [o {:kind :sale :amount 5 :z ##NaN}] (= (dissoc (assoc o :drawer 1) :drawer) (dissoc o :drawer)))))
    (let [by-= (walk/postwalk-replace {'writ.spec/same 'clojure.core/=} (drawer-law 'drawer:take-cash:paid:changes))
          r (kl/check-law 'writ.spec-demo.drawer-spec 'drawer:take-cash:paid:changes by-= {} {})]
      (is (= :open-record (:reason r)))))
  (testing "its :changes, compared with same, are checked, the other entries plain (writ-c7d.126)"
    (doseq [nm '[drawer:take-cash:paid:changes drawer:give-cash:refunded:changes drawer:give-cash:short:changes]]
      (let [r (kl/check-law 'writ.spec-demo.drawer-spec nm (drawer-law nm) {} {})]
        (is (= [:checked kl/plain-rest-assumption] [(:kernel r) (:assumes r)]) (str nm " " (:detail r)))))))

(deftest same-is-checked-by-the-model's-same
  ;; writ-c7d.112: writ.spec/same is the model's CljM.sameV, = with a NaN the same as a NaN
  (is (= :checked (kernel 'same-literal '(forall [x Int] (writ.spec/same {:a x} (assoc {:a 0} :a x))))))
  (is (= :checked (kernel 'same-in-if '(forall [x Int] (if (pos? x) (writ.spec/same [x] [x]) true)))))
  (testing "where it is denied or tested, the model's same (CljM.sameV, writ-c7d.112) checks it"
    (is (= :checked (kernel 'same-denied '(forall [x Int] (not (writ.spec/same [x] [(inc x)]))))))
    (is (= :checked (kernel 'same-tested '(forall [x Int] (if (writ.spec/same [x] [x]) true false)))))
    (is (= :checked (kernel 'same-double '(forall [x Double!] (writ.spec/same [x] [x]))))))
  (testing "and a false law with same is not checked"
    (is (= :not-checked (kernel 'same-denied-false '(forall [x Int] (not (writ.spec/same [x] [x]))))))
    (is (= :not-checked (kernel 'same-false '(forall [x Int] (writ.spec/same [x] [(inc x)])))))
    (is (= :not-checked (kernel 'same-double-false '(forall [x Double!] (writ.spec/same [x] [1.0])))))
    (is (= :not-checked (kernel 'same-scrubbed-false
                                '(forall [x Double!] (writ.spec/same x (writ.spec-demo.family-nan-broken/unbox
                                                                        (writ.spec-demo.family-nan-broken/box-scrubbed x)))))))
    (is (= :not-checked (kernel 'same-assoc-false '(forall [m {:a Int}, x Int] (writ.spec/same (assoc m :c x) m))))))
  (testing "an open record's other entries, compared with themselves (writ-c7d.126): below"
    (is (= :checked (kernel 'same-open '(forall [m {:a Int}, x Int] (writ.spec/same (dissoc (assoc m :c x) :c) (dissoc m :c))))))))

(def ^:private plain-rest kl/plain-rest-assumption)

(deftest same-over-an-open-record's-other-entries
  ;; writ-c7d.126: two records built from one compare its other entries with themselves,
  ;; same of one term (CljM.sameId_self), over other entries taken plain: no seq of unknown
  ;; order and no infinite seq, which the model can tell no order or end of
  (kl/ensure-session!)
  (testing "a lens, a frame, an assoc twice: checked, assuming the other entries plain"
    (doseq [[law prop] [['get-put '(forall [m {:a Int}] (writ.spec/same m (assoc m :a (:a m))))]
                        ['put-put '(forall [m {:a Int}, x Int, y Int] (writ.spec/same (assoc (assoc m :a x) :a y) (assoc m :a y)))]
                        ['frame '(forall [m {:a Int}, x Int] (writ.spec/same (dissoc (assoc m :c x) :c) (dissoc m :c)))]
                        ['assoc-other-twice '(forall [m {:a Int}, x Int, y Int]
                                               (writ.spec/same (assoc (assoc m :c x) :c y) (assoc m :c y)))]
                        ['self '(forall [m {:a Int}] (writ.spec/same m m))]]]
      (let [r (kl/check-law K law prop {} {})]
        (is (= [:checked plain-rest] [(:kernel r) (:assumes r)]) (str law " " (:detail r))))))
  (testing "on Jolt, with a NaN among the other entries, a key of them, or a set of one"
    (doseq [m [{:a 1 :z ##NaN} {:a 1 ##NaN 2} {:a 1 :z #{##NaN}} {:a 1 :z {[##NaN] 1}}]]
      (is (spec/same m (assoc m :a (:a m))) (pr-str m))
      (is (spec/same (assoc (assoc m :a 2) :a 3) (assoc m :a 3)) (pr-str m))
      (is (spec/same (dissoc (assoc m :c 1) :c) (dissoc m :c)) (pr-str m))))
  (testing "a law that needs no assumption is checked without one"
    (let [r (kl/check-law K 'put-get '(forall [m {:a Int}, x Int] (writ.spec/same x (:a (assoc m :a x)))) {} {})]
      (is (= :checked (:kernel r)))
      (is (nil? (:assumes r)))))
  (testing "a false one is refused, at once: each is false on Jolt of the record shown"
    (doseq [[law prop m] [['drops-other '(forall [m {:a Int}] (writ.spec/same m (assoc (dissoc m :c) :a (:a m))))
                           #(spec/same % (assoc (dissoc % :c) :a (:a %)))]
                          ['assoc-other '(forall [m {:a Int}, x Int] (writ.spec/same m (assoc m :c x)))
                           #(spec/same % (assoc % :c 1))]
                          ['two-records '(forall [m {:a Int}, n {:a Int}] (=> (= (:a m) (:a n)) (writ.spec/same m n)))
                           #(spec/same % (dissoc % :c))]
                          ['frame-wrong '(forall [m {:a Int}, x Int] (writ.spec/same (dissoc (assoc m :c x) :c) m))
                           #(spec/same (dissoc (assoc % :c 1) :c) %)]
                          ['assoc-other-twice-wrong '(forall [m {:a Int}, x Int] (writ.spec/same (assoc (assoc m :c x) :c 1) (assoc m :c x)))
                           #(spec/same (assoc (assoc % :c 2) :c 1) (assoc % :c 2))]
                          ['not-self '(forall [m {:a Int}] (not (writ.spec/same m m)))
                           #(not (spec/same % %))]]]
      (is (false? (m {:a 1 :c 0})) (str law))
      (let [r (kl/check-law K law prop {} {})]
        (is (= [:not-checked :open-record] [(:kernel r) (:reason r)]) (str law))
        (is (< (:heartbeats r) 100000) (str law " took " (:heartbeats r) " heartbeats"))))))

(deftest contains?-of-a-set-of-a-record's-keys
  ;; writ-c7d.79: membership by key equality (CljM.memSet), so the other entries' keys need
  ;; not be told apart for a key the record names
  (doseq [[law prop] [['has-a '(forall [m {:a Int}] (contains? (set (keys m)) :a))]
                      ['has-b '(forall [m {:a Int :b Int}] (contains? (set (keys m)) :b))]]]
    (is (= :checked (kernel law prop)) (str law)))
  (testing "but not a key it does not name, which they may hold or not"
    (is (contains? (set (keys {:a 1 :c 2})) :c))
    (doseq [[law prop] [['has-c '(forall [m {:a Int}] (contains? (set (keys m)) :c))]
                        ['lacks-c '(forall [m {:a Int}] (not (contains? (set (keys m)) :c)))]
                        ['a-value '(forall [m {:a Int}] (contains? (set (vals m)) :a))]]]
      (is (= :not-checked (kernel law prop)) (str law)))))

(def ^:private nine '{:a Int :b Int :c Int :d Int :e Int :f Int :g Int :h Int :i Int})

(deftest same-over-a-nine-key-record's-other-entries
  ;; writ-c7d.134: a record of 9+ keys whose fields have few cases is an open record as a
  ;; smaller one is, its other entries a parameter of their own, so the same laws check
  (doseq [[law prop] [['get-put (list 'forall ['m nine] '(writ.spec/same m (assoc m :a (:a m))))]
                      ['frame (list 'forall ['m nine 'x 'Int] '(writ.spec/same (dissoc (assoc m :z x) :z) (dissoc m :z)))]
                      ['self (list 'forall ['m nine] '(writ.spec/same m m))]]]
    (let [r (kl/check-law K law prop {} {})]
      (is (= [:checked plain-rest] [(:kernel r) (:assumes r)]) (str law " " (:detail r)))))
  (is (= :checked (kernel 'count-nine (list 'forall ['m nine] '(<= 9 (count m))))))
  (testing "false ones are refused"
    (let [m (zipmap [:a :b :c :d :e :f :g :h :i :z] (range))]
      (is (false? (spec/same m (assoc m :z 99))))
      (is (false? (spec/same (assoc m :a 99) m)))
      (is (not= 9 (count m))))
    (doseq [[law prop] [['assoc-other (list 'forall ['m nine 'x 'Int] '(writ.spec/same m (assoc m :z x)))]
                        ['assoc-named (list 'forall ['m nine 'x 'Int] '(writ.spec/same (assoc m :a x) m))]
                        ['count-is-nine (list 'forall ['m nine] '(= 9 (count m)))]]]
      (is (= :not-checked (kernel law prop)) (str law)))))

(deftest a-closed-record-is-read-closed
  (doseq [[law prop] [['count-two '(forall [m AB] (= 2 (count m)))]
                      ['keys-two '(forall [m AB] (= #{:a :b} (set (keys m))))]
                      ['eq-built '(forall [m AB] (= m {:a (:a m) :b (:b m)}))]
                      ['rest-of-pred '(forall [m ABPos] (and (= 2 (count m)) (pos? (:a m))))]]]
    (is (= :checked (kernel law prop ab)) (str law)))
  (testing "its predicate is writ's check of it: no other keys"
    (let [tenv {:writ.spec/refines {'AB {:var 'x :base '{:a Int :b Int} :pred #(prop/closed? % #{:a :b})}}}]
      (is (prop/conforms? 'AB {:a 1 :b 2} tenv))
      (is (not (prop/conforms? 'AB {:a 1 :b 2 :c 3} tenv)))
      (is (prop/conforms? '{:a Int :b Int} {:a 1 :b 2 :c 3} tenv))))
  (testing "refine reads (Closed {...}) as the record and that predicate"
    (let [r (some #(when (= 'AB (:name %)) %) (:refines (get @surface/registry 'writ.spec-demo.open-records-spec)))]
      (is (= '{:a Int :b Int} (:base r)))
      (is (= (list 'writ.spec/closed? (:var r) #{:a :b}) (:pred r))))))

(deftest the-tester-draws-other-keys
  (testing "a law's records hold a key they do not name now and then"
    (let [g (binding [wgen/*other-keys* true] (wgen/type->gen '{:a Int} {}))
          ms (gen/sample g 200)]
      (is (some #(contains? % wgen/other-key) ms))
      (is (every? #(contains? % :a) ms)))
    (is (every? #(= #{:a} (set (keys %))) (gen/sample (wgen/type->gen '{:a Int} {}) 200))
        "other values, a behaviour's inputs say, are drawn as before"))
  (let [r (spec/check 'writ.spec-demo.open-records-spec {:seed 42 :adequacy false :cache false :kernel true})
        by (into {} (map (juxt :law identity) (:laws r)))]
    (testing "and so refutes one that counts a record's keys"
      (is (= :failed (get-in by ['size-is-two :status])))
      (is (contains? (get-in by ['size-is-two :counterexample 'm]) wgen/other-key)))
    (testing "the laws of its named keys are proved and checked"
      (doseq [l '[bump-adds-one bump-keeps-b]]
        (is (= :proved (get-in by [l :status])) (str l))
        (is (= :kernel-checked (get-in by [l :kernel :status])) (str l))))
    (testing "a closed record's count holds, proved by writ's prover (writ-c7d.68), and is checked"
      (is (= :proved (get-in by ['closed-size-is-two :status])))
      (is (= :kernel-checked (get-in by ['closed-size-is-two :kernel :status])))))
  (testing "a refined record, a record-type's say, holds one too"
    ;; regression: a refinement's generator is built with the spec's types, outside the
    ;; law's draws, so a Point never held another key and (= p (mirror (mirror p))),
    ;; false of (assoc p :z 1), was tested, and kernel-checked over the closed reading
    (let [r (spec/check 'writ.spec-demo.points-open-spec {:seed 42 :adequacy false :cache false})
          l (first (filter #(= 'mirror-twice-is-the-point (:law %)) (:laws r)))]
      (is (= :failed (:status l)) (:message r))
      (is (contains? (get-in l [:counterexample 'p]) wgen/other-key))
      (is (record? (get-in l [:counterexample 'p])) "drawn as a Point, by map->Point"))))

(defn- other-keys-sample
  "200 values of type t a law draws."
  [t tenv]
  (gen/sample (binding [wgen/*other-keys* true] (wgen/type->gen t tenv)) 200))

(defn- nan? [x] (and (number? x) (not= x x)))

(defn- holds?
  "Does x, at any depth, hold a value p is true of?"
  [p x]
  (boolean (some p (tree-seq coll? #(if (map? %) (mapcat identity %) (seq %)) x))))

(deftest the-other-keys-hold-any-value
  ;; writ-c7d.102: the other keys held only small integers, so a law false only when one
  ;; holds a NaN, the drawer's frames, was tested
  (let [ms (gen/sample (binding [wgen/*other-keys* true] (wgen/type->gen '{:a Int} {})) 3000)
        others (mapcat #(dissoc % :a) ms)
        ks (map key others)
        vs (map val others)]
    (testing "every record still has its named keys, as drawn"
      (is (every? #(int? (:a %)) ms)))
    (testing "keys of every kind"
      (is (some keyword? ks))
      (is (some string? ks))
      (is (some int? ks)))
    (testing "values of every kind, the edges among them often"
      (is (< 50 (count (filter nan? vs))) (str (count (filter nan? vs)) " NaNs"))
      (is (some #(and (number? %) (infinite? %) (pos? %)) vs))
      (is (some #(and (number? %) (infinite? %) (neg? %)) vs))
      (is (some nil? vs))
      (is (some boolean? vs))
      (is (some keyword? vs))
      (is (some string? vs))
      (is (some #(and (map? %) (seq %) (not (record? %))) vs))
      (is (some #(and (vector? %) (seq %)) vs))
      (is (some #(and (set? %) (seq %)) vs))
      (is (some #(and (coll? %) (empty? %)) vs))
      (is (some record? vs))
      (is (not-any? #(holds? fn? %) vs) "no fns: the kernel's CljM.V has none")
      (is (some #(and (coll? %) (holds? nan? %)) vs) "a NaN deeper in"))
    (testing "and shrink toward none, and toward the plainest"
      (let [r (tc/quick-check 200 (tcp/for-all* [(binding [wgen/*other-keys* true] (wgen/type->gen '{:a Int} {}))]
                                                  #(not (holds? nan? %)))
                              :seed 7)]
        (is (false? (:pass? r)))
        (is (= "[{:a 0, :writ.spec/other ##NaN}]" (pr-str (:smallest (:shrunk r)))))))))

(deftest a-destructured-key-is-tested-as-its-field
  ;; the drawer's classify reads :kind by {:keys [kind]}, so :sale was one keyword among
  ;; the code's thirty and a sale reached take-cash in about one trial in a hundred
  (is (= {:kind #{:sale}} (fit/field-literals '[(defn classify [{:keys [kind amount] :as o}]
                                                  (cond (= kind :sale) [:sale o] :else [:refund o]))])))
  (is (= {:name #{"Bob"}} (fit/field-strings '[(fn [{:keys [name]}] (= "Bob" name))])))
  (testing "and the keywords of Clojure's syntax are no values the code tests (writ-c7d.113)"
    (let [kws (get (fit/code-seeds 'writ.spec-demo.drawer) 'Keyword)]
      (is (contains? kws :sale))
      (is (contains? kws :refunded))
      (is (not-any? kws [:keys :as :else]) (pr-str kws)))))

(deftest a-law-that-searches-runs-draws-few-other-keys
  ;; each start a search is made from costs a search: lock-few's deadlock law went from one
  ;; search to its budget's worth per trial, and a CI shard past its hour
  (is (true? (#'writ.spec.laws/searches? '(writ.spec.behaviour-run/no-deadlock? "s" in 50 nil))))
  (is (false? (#'writ.spec.laws/searches? '(= (dissoc (nth out 1) :drawer) (dissoc in :drawer)))))
  (testing "but a few other keys, fixed by the law's seed, of every kind, a NaN among them (writ-c7d.125)"
    (let [pool (wgen/search-pool 42)
          ms (gen/sample (binding [wgen/*other-keys* pool] (wgen/type->gen '{:a Int} {})) 3000)
          others (map #(dissoc % :a) ms)]
      (is (= (pr-str pool) (pr-str (wgen/search-pool 42))) "the same for the same seed")
      (is (not= (pr-str pool) (pr-str (wgen/search-pool 43))))
      (is (<= 5 (count pool) 5))
      (is (every? #(int? (:a %)) ms))
      (is (< 200 (count (filter seq others)) 1000))
      (is (<= (count (distinct (map pr-str (filter seq others)))) (count pool)) "few distinct other keys")
      (is (some #(nan? (get % wgen/other-key)) ms) "a NaN")
      (is (some (fn [sd] (some (fn [e] (some (comp coll? second) e)) (wgen/search-pool sd))) (range 20))
          "a collection, for some seed")
      (is (not-any? #(holds? fn? %) others))))
  (testing "action-concurrent-transitions' halt reads every machine, so one more is a deadlock"
    (let [r (spec/check 'writ.spec-demo.action-concurrent-transitions-spec {:seed 42 :adequacy false :cache false})
          l (first (filter #(= 'action-props#deadlock (:law %)) (:laws r)))]
      (is (= :failed (:status l))))))

(deftest a-search-from-a-start-met-again-is-not-made-again
  ;; writ-c7d.125: a start that holds a NaN is not = to itself, so the cache of searches by
  ;; start never found it again, and action-credits-unguarded's deadlock law ran 4x longer
  (let [k #'writ.spec.state-search/exact-key]
    (testing "a start's key: a NaN the same as a NaN"
      (is (= (k {:a [1 ##NaN]}) (k {:a [1 ##NaN]}))))
    (testing "and what = takes for one value but code tells apart kept apart"
      (is (not= (k [1 2]) (k '(1 2))))
      (is (not= (k '(1 2)) (k (map identity [1 2]))))
      (is (not= (k 0.0) (k -0.0)))
      (is (not= (k {:a 1 :b 2}) (k (wgen/->Drawn 1 2))))
      (is (not= (k {:a 1 :b 2}) (k {:a 1 :b 2.0})))
      (is (= (k #{[1] {:x '(2)}}) (k #{{:x '(2)} [1]})))))
  (testing "a search's states keyed a NaN the same as a NaN, in one pass that keeps what holds none"
    (let [nf writ.spec.state-search/nan-free
          v {:a [1 ##NaN] :b {:c 2} ##NaN #{##NaN 3} :d (list ##NaN)}]
      (is (= (nf v) (nf {:a [1 ##NaN] :b {:c 2} ##NaN #{##NaN 3} :d (list ##NaN)})))
      (is (identical? (:b v) (:b (nf v))))
      (let [w {:b {:c 2} :e [1 #{2}] :f '(3)}] (is (identical? w (nf w)) "a value that holds none is itself"))
      (is (= (wgen/->Drawn :writ.spec.state-search/nan 1) (nf (wgen/->Drawn ##NaN 1))))))
  (let [s "writ.spec-demo.action-props"
        _ (require 'writ.spec-demo.action-credits-unguarded-spec)
        r1 (brun/env-search s {:owner {1 "a" 2 "b"} wgen/other-key ##NaN} 50 nil nil)
        r2 (brun/env-search s {:owner {1 "a" 2 "b"} wgen/other-key ##NaN} 50 nil nil)]
    (is (identical? r1 r2) "the second start, equal but for a NaN's identity, reuses the search")))

(deftest the-tester-finds-a-nan-among-the-other-keys
  ;; the drawer's frames compared two maps with =, false on Jolt when the order holds a NaN
  ;; under a key it does not name; the kernel refuses them for that (writ-c7d.92), and the
  ;; tester, whose other keys held small integers, passed them
  (let [r (spec/check 'writ.spec-demo.open-records-spec {:seed 42 :adequacy false :cache false})
        by (into {} (map (juxt :law identity) (:laws r)))]
    (is (= :failed (get-in by ['bump-keeps-the-rest :status])))
    (is (= "{:a 0, :b 0, :writ.spec/other ##NaN}" (pr-str (get-in by ['bump-keeps-the-rest :counterexample 'm]))))
    (testing "and same, which takes a NaN to be itself, holds"
      (is (contains? #{:proved :tested} (get-in by ['bump-keeps-the-same-rest :status])))))
  (testing "so a frame compares with same: the drawer's steps keep what they do not change"
    (let [r (spec/check 'writ.spec-demo.drawer-spec {:seed 42 :adequacy false :cache false})]
      (is (:ok r) (:message r))
      (doseq [nm '[drawer:take-cash:paid:changes drawer:give-cash:refunded:changes]
              :let [l (first (filter #(= nm (:law %)) (:laws r)))]]
        (is (= :tested (:status l)) (str nm " " (:status l))))))
  (testing "and a step that changes another key still breaks its frame"
    (let [o {:kind :sale :amount 1 :z ##NaN}]
      (is (true? (spec/same (dissoc (assoc o :drawer 1) :drawer) (dissoc o :drawer))))
      (is (false? (spec/same (dissoc (assoc o :drawer 1 :z 0) :drawer) (dissoc o :drawer)))))))

(deftest the-tester-draws-other-keys-at-every-depth
  ;; writ-c7d.69: a refinement's generator is built at type-env time, so records nested in
  ;; its fields never drew a key they do not name
  (let [has? #(and (map? %) (some (complement #{:a :b :in}) (keys %)))
        tenv (fit/type-env-of (get @surface/registry 'writ.spec-demo.open-records-spec)
                              'writ.spec-demo.open-records-spec)]
    (testing "in a record's field, a collection's elements, an Opt's or an Or's value"
      (is (some (comp has? :in) (other-keys-sample '{:in {:a Int}} {})))
      (is (some #(some has? %) (other-keys-sample '(Vec {:a Int}) {})))
      (is (some #(some has? %) (other-keys-sample '(List {:a Int}) {})))
      (is (some #(some has? %) (other-keys-sample '(Set {:a Int}) {})))
      (is (some #(some has? (vals %)) (other-keys-sample '(Map Int {:a Int}) {})))
      (is (some #(some has? %) (other-keys-sample '(Tuple Int {:a Int}) {})))
      (is (some has? (other-keys-sample '(Opt {:a Int}) {})))
      (is (some has? (other-keys-sample '(Or Int {:a Int}) {})))
      (is (some #(has? (% 1)) (other-keys-sample '(-> Int {:a Int}) {})) "a fn's results"))
    (testing "inside a refinement, at its top and deeper"
      (let [os (other-keys-sample 'Outer tenv)]
        (is (some has? os))
        (is (some (comp has? :in) os))
        (is (every? #(prop/conforms? 'Outer % tenv) os))))
    (testing "a Closed record never gets one, at any depth"
      (is (not-any? has? (other-keys-sample 'Inner tenv)))
      (is (not-any? has? (other-keys-sample 'AB tenv)))
      (let [os (other-keys-sample 'OuterClosed tenv)]
        (is (some has? os) "the open record around it does")
        (is (not-any? (comp has? :in) os))
        (is (every? #(prop/conforms? 'OuterClosed % tenv) os)))
      (is (not-any? #(some (comp has? :in) %) (other-keys-sample '(Vec OuterClosed) tenv))))
    (testing "about one record in five"
      (let [ms (other-keys-sample '{:a Int} {})
            n (count (filter has? ms))]
        (is (< 20 n 65) (str n " of 200")))))
  (let [r (spec/check 'writ.spec-demo.open-records-spec {:seed 42 :adequacy false :cache false})
        by (into {} (map (juxt :law identity) (:laws r)))]
    (testing "so a law true only of closed nested records is refuted"
      (is (= :failed (get-in by ['outer-in-size-is-one :status])))
      (is (contains? (get-in by ['outer-in-size-is-one :counterexample 'o :in]) wgen/other-key))
      (is (= :failed (get-in by ['outers-in-size-is-one :status]))))
    (testing "and one of a Closed nested record holds, proved (writ-c7d.74)"
      (is (= :proved (get-in by ['outer-closed-in-size-is-one :status]))
          (str (get by 'outer-closed-in-size-is-one))))))

(defn- temporal [r nm] (first (filter #(= nm (:property %)) (:temporals r))))

(deftest a-certificate's-first-law-is-of-every-input
  (testing "over an open input, the first step's law is false: refuted, and not checked"
    (let [s 'writ.spec-demo.bin-search-open-spec
          r (spec/check s {:seed 42 :adequacy false :cache false :kernel true})
          p (temporal r 'progress)
          l (first (filter #(re-find #"#model:temporal:progress:init:begin" (str (:law %))) (:laws r)))]
      (is (not= :proved (:verdict p)))
      (is (= :failed (:status l)))
      (is (contains? (get-in l [:counterexample 'in]) wgen/other-key))
      (is (not= :kernel-checked (get-in p [:kernel :status])))
      (testing "and the kernel does not prove it either"
        (is (= :not-checked (:kernel (kl/check-law s (:law l) (:prop l)
                                                   (fit/type-env-of (get @surface/registry s) s)
                                                   {})))))))
  (testing "over quint's closed initial state it holds, and Progress is proved"
    (let [p (temporal (spec/check 'writ.spec-demo.bin-search-spec {:seed 42 :adequacy false :cache false :kernel true})
                      'progress)]
      (is (= :proved (:verdict p)))
      (is (= :kernel-checked (get-in p [:kernel :status]))))))

(def ^:private nine-opt
  ;; four Opt fields, 81 cases: past max-cases, so it keeps its value codec (writ-c7d.134)
  '{:a (Opt Int) :b (Opt Int) :c (Opt Int) :d (Opt Int) :e Int :f Int :g Int :h Int :i Int})

(deftest an-absent-opt-key-of-a-record-crossing-by-its-value-codec-is-checked
  ;; writ-c7d.72: a record of 9+ keys, or one inside a collection, crosses by its value codec,
  ;; whose Opt fields are a match on an Option parameter: the split cases it
  (doseq [[law prop] [['nine-opt-get (list 'forall ['m nine-opt 'x 'Int] '(= x (:a (assoc m :a x))))]
                      ['nine-opt-other (list 'forall ['m nine-opt] '(= (:b m) (:b (assoc m :a 1))))]
                      ['nine-opt-read (list 'forall ['m nine-opt] '(or (nil? (:a m)) (integer? (:a m))))]
                      ['nine-opt-gone (list 'forall ['m nine-opt] '(not (contains? (dissoc m :a) :a)))]
                      ['in-a-tuple '(forall [p (Tuple Int {:a (Opt Int) :b Int}), x Int]
                                      (= x (:a (assoc (second p) :a x))))]
                      ['in-a-vec '(forall [ms (Vec {:a (Opt Int) :b Int}), x Int]
                                    (= x (:a (assoc (first ms) :a x))))]]]
    (is (= :checked (kernel law prop)) (str law)))
  (testing "but not one that holds only when the record lacks a key it does not name"
    (doseq [[law prop] [['nine-opt-nil (list 'forall ['m nine-opt] '(nil? (:a m)))]
                        ['nine-opt-c (list 'forall ['m nine-opt] '(nil? (:z (assoc m :a 1))))]
                        ['nine-opt-count (list 'forall ['m nine-opt] '(= 9 (count (assoc m :a 1))))]]]
      (is (= :not-checked (kernel law prop)) (str law)))))

(deftest the-keys-and-vals-of-an-open-record-count-its-entries
  ;; writ-c7d.73: keys, vals and seq of an open record have one element for each of its
  ;; entries, the named ones and the others (writ.lean.clj-model.open, CljM.clen_keysC_dropK)
  (doseq [[law prop] [['count-keys '(forall [m {:a Int :b Int}] (= (count m) (count (keys m))))]
                      ['keys-vals '(forall [m {:a Int :b Int}] (= (count (keys m)) (count (vals m))))]
                      ['count-seq '(forall [m {:a Int :b Int}] (= (count m) (count (seq m))))]
                      ['keys-at-least '(forall [m {:a Int :b Int}] (<= 2 (count (keys m))))]
                      ['keys-dissoc '(forall [m {:a Int :b Int}] (= (count (keys m)) (inc (count (keys (dissoc m :a))))))]
                      ['opt-keys '(forall [m {:a (Opt Int) :b Int}] (= (count m) (count (keys m))))]
                      ['nine-vals (list 'forall ['m '{:a (Opt Int) :b Int :c Int :d Int :e Int :f Int :g Int :h Int :i Int}]
                                          '(= (count m) (count (vals m))))]]]
    (is (= :checked (kernel law prop)) (str law)))
  (testing "not one that holds only of some other entries, refused at once"
    (doseq [[law prop] [['keys-two '(forall [m {:a Int :b Int}] (= 2 (count (keys m))))]
                        ['keys-assoc-c '(forall [m {:a Int :b Int}] (= (count (keys m)) (count (keys (assoc m :c 5)))))]
                        ['keys-no-c '(forall [m {:a Int :b Int}] (not (contains? (set (keys m)) :c)))]]]
      (let [r (kl/check-law K law prop {} {})]
        (is (= :not-checked (:kernel r)) (str law))
        (is (< (:ms r) 60000) (str law " took " (:ms r) " ms")))))
  (testing "nor a set of its keys: the model makes no claim of one when two other keys are
            ones whose hashed equality it does not decide (two doubles), so a law over it is
            not true of the model for every record"
    (kl/ensure-session!)
    (let [ks '(CljM.V.vcons (CljM.V.vkw "a") (CljM.V.vcons (CljM.V.vkw "b") CljM.V.vnil))
          set-of-keys (fn [r] (m/evaluate (list 'Option.bind (list 'CljM.openRec (m/encode {:a 1 :b 2}) ks (m/encode r))
                                                '(fn [v :- CljM.V] (Option.bind (CljM.keys v) (fn [k :- CljM.V] (CljM.set k)))))))]
      (is (= {:some #{:a :b 1.5}} (set-of-keys {1.5 :x})))
      (is (nil? (set-of-keys {1.5 :x 2.5 :y}))))
    (testing "but contains? of it is membership (CljM.memSet, writ-c7d.79), which needs no set"
      (is (= :checked (kernel 'keys-has-a '(forall [m {:a Int :b Int}] (contains? (set (keys m)) :a))))))))
