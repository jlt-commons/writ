(ns writ.families-test
  "Law families (lawful, inverse) and declared failures (fails)."
  (:require [clojure.edn]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]))

(defn- law-result [report nm]
  (first (filter #(= nm (:law %)) (:laws report))))

(defn- status [r nm] (:status (law-result r nm)))

(def ^:private family-laws
  '[order:by-desc:reflexive order:by-desc:antisymmetric order:by-desc:transitive
    equivalence:same-parity?:reflexive equivalence:same-parity?:symmetric
    equivalence:same-parity?:transitive
    monoid:add-counts:associative monoid:add-counts:left-identity
    monoid:add-counts:right-identity monoid:add-counts:commutative
    idempotent:normalize
    lens:get-name:set-name:get-put lens:get-name:set-name:put-get
    lens:get-name:set-name:put-put
    inverse:rle-decode:rle-encode])

(deftest a-family-expands-to-its-laws
  (require 'writ.spec-demo.algebra-spec)
  (let [names (set (map :name (:laws (get @spec/registry 'writ.spec-demo.algebra-spec))))]
    (doseq [n family-laws]
      (is (contains? names n) (str n " missing from " names)))))

(deftest lawful-code-meets-its-families
  (let [r (spec/check 'writ.spec-demo.algebra-spec {:seed 42 :adequacy false})]
    (is (:ok r) (:message r))
    (doseq [n family-laws]
      (is (#{:proved :tested} (status r n)) (str n)))))

(deftest a-family-law-is-no-note-but-the-fn-is-still-a-gap
  (let [r (spec/check 'writ.spec-demo.algebra-spec {:seed 42})]
    (is (not (re-find #"law `(order|equivalence):[^`]*` tells none" (:message r))) (:message r))
    (is (re-find #"does not pin down `by-desc`" (:message r))
        "an order law holds of any order: which order is still the spec's to say")))

(deftest broken-code-fails-the-law-it-breaks
  (let [r (spec/check 'writ.spec-demo.algebra-spec
                      {:seed 42 :adequacy false :target 'writ.spec-demo.algebra-broken})]
    (is (not (:ok r)))
    (doseq [n '[order:by-desc:reflexive equivalence:same-parity?:transitive
                monoid:add-counts:associative idempotent:normalize
                lens:get-name:set-name:get-put inverse:rle-decode:rle-encode]]
      (is (= :failed (status r n)) (str n)))))

(deftest family-laws-compare-with-same
  ;; writ-c7d.123: two rebuilt values are compared with writ.spec/same, so a NaN under an open
  ;; record's other key, or a Double!, is the same as itself
  (let [r (spec/check 'writ.spec-demo.family-nan-spec {:seed 42 :adequacy false})]
    (is (:ok r) (:message r))
    (doseq [n '[lens:get-name:set-name:get-put lens:get-name:set-name:put-get
                lens:get-name:set-name:put-put semigroup:pick:associative idempotent:keep-it
                inverse:unbox:box]]
      (is (#{:proved :tested} (status r n)) (str n " " (pr-str (law-result r n))))))
  (is (= 'writ.spec/same
         (-> (filter #(= 'lens:get-name:set-name:put-put (:name %))
                     (:laws (get @spec/registry 'writ.spec-demo.family-nan-spec)))
             first :prop (nth 2) first))))

(deftest a-lens-over-an-open-record-is-kernel-checked
  ;; writ-c7d.126: get-put and put-put compare a record with one built from it, its other
  ;; entries with themselves: checked, the other entries taken plain (no seq of unknown order
  ;; nor infinite seq), and the check says so
  (doseq [sn '[writ.spec-demo.family-nan-spec writ.spec-demo.algebra-spec]]
    (let [r (spec/check sn {:seed 42 :adequacy false :cache false :kernel true})
          k #(:kernel (law-result r %))]
      (doseq [n '[lens:get-name:set-name:get-put lens:get-name:set-name:put-put]]
        (is (= :kernel-checked (:status (k n))) (str sn " " n " " (pr-str (k n))))
        (is (string? (:assumes (k n))) (str n)))
      (is (= :kernel-checked (:status (k 'lens:get-name:set-name:put-get))))
      (is (nil? (:assumes (k 'lens:get-name:set-name:put-get))) "put-get reads only the named key")
      (is (re-find #"checked assuming an open record's other entries hold no seq of unknown order and no infinite seq \(2\)"
                   (:message r))
          (:message r))))
  (testing "the bundle's kernel evidence says so too, and its check again"
    (let [r (spec/check 'writ.spec-demo.family-nan-spec {:seed 42 :adequacy false :cache false :kernel true})
          ev (clojure.edn/read-string (:writ.spec/kernel-evidence r))
          k ((requiring-resolve 'writ.bundle.kernel/verify) ev (set (map :law (:laws ev))))]
      (is (:ok k))
      (is (= '#{lens:get-name:set-name:get-put lens:get-name:set-name:put-put} (set (keys (:kernel-assumes k))))))))

(deftest a-false-family-law-still-fails-with-same
  (let [r (spec/check 'writ.spec-demo.family-nan-broken-spec {:seed 42 :adequacy false})]
    (doseq [n '[lens:get-name:set-name-appending:get-put lens:get-name:set-name-appending:put-put
                inverse:unbox:box-scrubbed]]
      (is (= :failed (status r n)) (str n " " (pr-str (law-result r n)))))))

(deftest a-family-needs-its-signatures
  (is (thrown-with-msg? Exception #"needs \(ann nope"
        (eval '(do (ns writ.families-test.scratch (:require [writ.spec :refer [spec lawful]]))
                   (spec writ.spec-demo.algebra {:test false})
                   (lawful nope :order)))))
  (is (thrown-with-msg? Exception #":monoid needs \{:identity"
        (eval '(do (ns writ.families-test.scratch2 (:require [writ.spec :refer [spec ann lawful]]))
                   (spec writ.spec-demo.algebra {:test false})
                   (ann plus [Nat Nat -> Nat])
                   (lawful plus :monoid)))))
  (is (thrown-with-msg? Exception #"unknown kind :ring"
        (eval '(do (ns writ.families-test.scratch3 (:require [writ.spec :refer [spec ann lawful]]))
                   (spec writ.spec-demo.algebra {:test false})
                   (ann by-desc [Nat Nat -> Int])
                   (lawful by-desc :ring))))))

;; --- fails ------------------------------------------------------------------

(deftest declared-failures-hold-of-the-code
  (let [r (spec/check 'writ.spec-demo.withdraw-spec {:seed 42 :adequacy false})]
    (is (:ok r) (:message r))
    (doseq [n '[withdraw:fails:Zero withdraw:fails:Empty withdraw:fails:Insufficient]]
      (is (#{:proved :tested} (status r n)) (str n)))
    (doseq [n '[withdraw:fails:Zero:reachable withdraw:fails:Empty:reachable
                withdraw:fails:Insufficient:reachable]]
      (is (= :witnessed (status r n)) (str n)))))

(deftest a-guard-one-off-fails-its-failure
  (let [r (spec/check 'writ.spec-demo.withdraw-spec
                      {:seed 42 :adequacy false :target 'writ.spec-demo.withdraw-lenient})]
    (is (= :failed (status r 'withdraw:fails:Insufficient)) (:message r))))

(deftest an-earlier-failure-wins
  (let [r (spec/check 'writ.spec-demo.withdraw-spec
                      {:seed 42 :adequacy false :target 'writ.spec-demo.withdraw-reordered})]
    (is (= :failed (status r 'withdraw:fails:Empty)) (:message r))))

(deftest a-failure-no-input-reaches-fails
  (let [r (spec/check 'writ.spec-demo.withdraw-never-spec {:seed 42 :adequacy false})]
    (is (= :failed (status r 'withdraw:fails:Broke:reachable)) (:message r))
    (is (#{:proved :tested} (status r 'withdraw:fails:Broke)) "the iff holds: neither side ever does")))

(deftest a-failure-must-be-a-constructor-of-the-return-type
  (is (thrown-with-msg? Exception #"has no constructor :Overdrawn"
        (eval '(do (ns writ.families-test.scratch4 (:require [writ.spec :refer [spec ann data fails]]))
                   (spec writ.spec-demo.withdraw {:test false})
                   (data Result (Ok Int) (Zero))
                   (ann withdraw [Nat Nat -> Result])
                   (fails withdraw :Overdrawn (fn [b a] (< b a))))))))
