(ns writ.assume-test
  "Assumptions: what a spec takes as given about code writ does not
  check.  An assumed signature types the calls and is checked where the
  fn returns; an assumed law is tested against the real fns on every
  check, and the prover may cite it.  Every report names them."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.spec :as spec]))

(defn- has? [r s] (str/includes? (:message r) s))

(defn- law-result [report nm]
  (first (filter #(= nm (:law %)) (:laws report))))

(deftest laws-that-rest-on-assumptions-are-proved
  (let [r (spec/check 'writ.spec-demo.slug-spec {:seed 42})]
    (is (:ok r) (:message r))
    (doseq [l '[cleaning-twice-is-cleaning-once padding-is-ignored a-string-has-its-own-slug
                padded-strings-share-a-slug slugging:raw:clean]]
      (is (= :proved (:status (law-result r l))) (str l ": " (:unproved (law-result r l)))))
    (testing "the report names every assumption and says each held"
      (is (= #{'trim-is-idempotent 'lower-case-is-idempotent 'trim-and-lower-case-commute
               'trim-drops-padding}
             (set (keep :assumption (:assumptions r)))))
      (is (every? #(= :held (:status %)) (:assumptions r)))
      (is (= '#{clojure.string/trim clojure.string/lower-case}
             (set (keep :fn (:assumptions r)))))
      (is (has? r "assumes, tested but not proved"))
      (is (has? r "trim-and-lower-case-commute")))
    (testing "an assumption is not a law of the spec"
      (is (nil? (law-result r 'trim-is-idempotent)))
      (is (not-any? #(contains? #{'trim-is-idempotent 'trim-drops-padding} (:law %)) (:laws r))))))

(deftest without-the-assumptions-the-laws-are-only-tested
  (let [r (spec/check 'writ.spec-demo.slug-bare-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= :tested (:status (law-result r 'cleaning-twice-is-cleaning-once))))))

(deftest an-assumption-that-does-not-hold-fails
  (let [r (spec/check 'writ.spec-demo.slug-false-spec {:seed 42})]
    (is (not (:ok r)))
    (is (= :failed (:status (first (filter #(= 'trim-empties (:assumption %)) (:assumptions r))))))
    (is (has? r "assumption `trim-empties` does not hold"))))

(deftest an-assumption-may-not-be-about-the-target
  (let [r (spec/check 'writ.spec-demo.slug-cheat-spec {:seed 42})]
    (is (not (:ok r)))
    (is (has? r "assumption `clean-is-idempotent` calls `clean`, a fn of writ.spec-demo.slug"))))

(deftest an-assumed-signature-is-checked-where-the-fn-returns
  (let [r (spec/check 'writ.spec-demo.slug-liar-spec {:seed 42})]
    (is (not (:ok r)))
    (is (has? r "`clojure.string/trim` returns Nat, but returned"))))

(deftest an-assumed-signature-types-the-calls
  (let [r (spec/check 'writ.spec-demo.slug-spec {:seed 42 :target 'writ.spec-demo.slug-badcall})]
    (is (not (:ok r)))
    (is (has? r "`clojure.string/trim` expects String for argument 1 but is passed Nat"))))

(deftest assumptions-are-obligations-and-in-the-plan
  (let [ids (set (map :id (spec/obligations 'writ.spec-demo.slug-spec)))]
    (is (contains? ids "assume.trim-is-idempotent"))
    (is (contains? ids "assume.clojure.string/trim")))
  (let [p (spec/plan 'writ.spec-demo.slug-spec)]
    (is (str/includes? p "assumes"))
    (is (str/includes? p "clojure.string/trim  [String -> String]"))
    (is (str/includes? p "trim-is-idempotent"))))

(deftest a-new-assumption-weakens-the-spec
  (let [now (::spec/record (spec/check 'writ.spec-demo.slug-spec {:seed 42}))
        before (-> now
                   (update :assumptions (fn [as] (vec (remove #(= 'trim-drops-padding (:assumption %)) as))))
                   (update :obligations (fn [os] (vec (remove #(= "assume.trim-drops-padding" (:id %)) os)))))
        a (spec/attest before now)]
    (is (not (:ok a)))
    (is (some #(and (= 'trim-drops-padding (:assumption %)) (= :added (:what %))) (:weakened a)))
    (is (:ok (spec/attest now now)))))

(deftest an-assumption-names-a-fn-that-exists
  (is (thrown-with-msg? Exception #"`assume` names a fn by its qualified name"
        (macroexpand '(writ.spec/assume trim [String -> String]))))
  (is (thrown-with-msg? Exception #"`assume` takes"
        (macroexpand '(writ.spec/assume str/trim 5)))))

(deftest a-core-fn-outside-the-prover-can-be-assumed
  (let [r (spec/check 'writ.spec-demo.tally-spec {:seed 42 :cache false :require :tested})]
    (is (:ok r) (:message r))
    (is (= :proved (:status (law-result r 'every-value-is-counted))) (str (:unproved (law-result r 'every-value-is-counted))))
    (is (has? r "citing the-counts-add-up"))))

(deftest an-assumed-core-fn-does-not-take-a-name-the-code-refers-elsewhere
  (testing "the code's replace is clojure.string's, so the assumed core one does not type it"
    (let [r (spec/check 'writ.spec-demo.dashes-spec {:seed 42})]
      (is (:ok (:static r)) (:message r))))
  (testing "the prover reads a referred or excluded name as the code means it"
    (let [names #'writ.spec.fit/assumed-names]
      (is (= 'clojure.core/frequencies
             (get (names {:aliases {} :refers {}} #{'clojure.core/frequencies}) 'frequencies)))
      (is (nil? (get (names {:aliases {} :refers {'replace 'clojure.string/replace}} #{'clojure.core/replace})
                     'replace)))
      (is (nil? (get (names {:aliases {} :refers {} :excludes #{'replace}} #{'clojure.core/replace})
                     'replace))))))

(deftest an-assumption-may-not-reach-the-target-through-a-helper
  (let [r (spec/check 'writ.spec-demo.slug-indirect-spec {:seed 42})]
    (is (not (:ok r)))
    (is (has? r "assumption `cl-is-idempotent` calls `clean`, a fn of writ.spec-demo.slug") (:message r))
    (is (has? r "cl -> writ.spec-demo.slug/clean") (:message r))))

(deftest an-assumed-signature-types-the-code-and-the-laws-not-writ
  (testing "writ's own calls to an assumed fn are not checked against it"
    (let [r (spec/check 'writ.spec-demo.slug-unused-spec {:seed 42 :adequacy false})]
      (is (:ok r) (:message r))))
  (testing "a law's call is"
    (let [r (spec/check 'writ.spec-demo.slug-law-misuse-spec {:seed 42})]
      (is (not (:ok r)))
      (is (has? r "`clojure.string/upper-case` argument 1") (:message r)))))

(deftest a-host-member-is-interop-until-the-spec-assumes-it
  (let [r (spec/check 'writ.spec-demo.hypot-bare-spec {:seed 42})]
    (is (not (:ok r)))
    (is (has? r "`Math/abs` is host interop") (:message r))
    (is (has? r "(assume Math/abs [A -> R])") (:message r))))

(deftest an-assumed-host-member-may-be-called
  (let [r (spec/check 'writ.spec-demo.hypot-spec {:seed 42 :cache false})]
    (is (:ok r) (:message r))
    (testing "Math/abs and java.lang.Math/abs are one member"
      (is (= '#{Math/sqrt Math/abs} (set (keep :fn (:assumptions r))))))
    (is (every? #(= :held (:status %)) (:assumptions r)) (:message r))
    (is (has? r "assumes, tested but not proved"))))

(deftest an-assumed-host-member-is-typed-and-must-exist
  (let [r (spec/check 'writ.spec-demo.hypot-wrong-spec {:seed 42 :cache false})]
    (is (not (:ok r)))
    (is (has? r "`Math/sqrt` expects String for argument 1") (:message r)))
  (let [r (spec/check 'writ.spec-demo.hypot-missing-spec {:seed 42 :cache false})]
    (is (not (:ok r)))
    (is (= :failed (:status (first (filter #(= 'Math/cubert (:fn %)) (:assumptions r))))))
    (is (has? r "`Math/cubert`, which does not resolve") (:message r))))

(deftest an-effectful-host-member-cannot-be-assumed
  (doseq [m '[System/currentTimeMillis java.lang.System/getenv Math/random Thread/sleep]]
    (is (thrown-with-msg? Exception #"is effect code"
          (macroexpand (list 'writ.spec/assume m '[-> Int]))))))

;; --- the prelude: pure library fns writ knows the signatures of ---------------

(deftest the-prelude-types-library-calls-with-no-assume
  (let [r (spec/check 'writ.spec-demo.slug-bare-spec {:seed 42 :target 'writ.spec-demo.slug-badcall})]
    (is (not (:ok r)))
    (is (has? r "`clojure.string/trim` expects String for argument 1 but is passed Nat") (:message r))))

(deftest the-prelude-names-only-what-the-code-calls
  (let [r (spec/check 'writ.spec-demo.slug-bare-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= '#{clojure.string/trim clojure.string/lower-case}
           (set (keep :fn (:assumptions r)))))
    (is (every? :prelude (filter :fn (:assumptions r))))))

(deftest a-prelude-host-member-may-be-called
  (let [r (spec/check 'writ.spec-demo.hypot-bare-spec {:seed 42})]
    (is (not (:ok r)))
    (is (not (has? r "`Math/sqrt` is host interop")) (:message r))
    (is (has? r "`Math/abs` is host interop") (:message r))))

(deftest a-spec-assume-stands-over-the-prelude
  (let [r (spec/check 'writ.spec-demo.slug-spec {:seed 42})]
    (is (not-any? :prelude (filter #(= 'clojure.string/trim (:fn %)) (:assumptions r))))))

(deftest a-lie-the-prelude-types-is-caught-statically
  (let [r (spec/check 'writ.spec-demo.slug-liar-static-spec {:seed 42})]
    (is (not (:ok r)))
    (is (has? r "`clojure.string/lower-case` expects String for argument 1 but is passed Nat") (:message r))))
