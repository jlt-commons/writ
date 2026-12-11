(ns writ.readable-paths-test
  "The code paths writ's behaviour-spec messages name read in the source's
  own names: a destructured binding by its name, never by what the
  destructuring macro expands it to."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.returns :as returns]
            [writ.spec.routing :as routing]))

(def ^:private artifact
  "What a destructuring's expansion leaves in a message: its fresh
  names, its nth with a nil default, and its seq-as-map conversion."
  #"p__\d|vec__|map__|seq__|first__|G__\d|loop__|\bnth\b.* \d+ nil\)|seq read as a map|hash-map")

(defn- readable? [s] (and (string? s) (not (re-find artifact s))))

(defn- static-error [spec-ns]
  (let [r (spec/check spec-ns {:seed 42 :adequacy false :prove false :trials 5})]
    (when-not (:ok (:static r)) (:error (:static r)))))

(defn- report [spec-ns]
  (:message (spec/check spec-ns {:seed 42 :adequacy false})))

;; --- the demos ------------------------------------------------------------------------

(deftest a-clash-names-the-source
  (let [err (static-error 'writ.spec-demo.ticket-clash-spec)]
    (is (readable? err) err)
    (is (str/includes? (str err) "(pay order), when (not (contains? taken seat)) and (pos? paid)") err)
    (is (str/includes? (str err) "[:booked t], when (= o :held)") err)
    (is (str/includes? (str err) "where [o v] is (reserve order)") err)
    (is (str/includes? (str err) "[_ t] is (issue v)") err)))

(deftest a-detour-names-the-source
  (let [err (static-error 'writ.spec-demo.ticket-detour-spec)]
    (is (readable? err) err)
    (is (str/includes? (str err) "[:booked t], when (= o2 :paid)") err)
    (is (str/includes? (str err) "[o2 p] is (pay v)") err)))

(deftest a-gap-and-an-outcome-error-name-the-source
  (is (readable? (static-error 'writ.spec-demo.ticket-gap-spec)))
  (let [err (static-error 'writ.spec-demo.checkin-spec)]
    (is (readable? err) err)
    (is (str/includes? (str err) "[:waitlist guest] in `room-for`") err)))

(deftest a-composed-law-names-the-source
  (testing "a step law over steps that destructure their input"
    (let [msg (report 'writ.spec-demo.ticket-chain-slip-spec)]
      (is (str/includes? msg "law `ticket-chain:pay:paid:when` fails") msg)
      (is (readable? msg) msg)
      (is (str/includes? msg "(let [{:keys [seat], :as order} in]") msg)
      (is (str/includes? msg "(not (contains? taken seat))") msg)
      (is (str/includes? msg "(>= paid 50)") msg)))
  (testing "the step laws of #77 stay as they read"
    (doseq [s '[writ.spec-demo.signup-slip-at-spec writ.spec-demo.signup-slip-changes-spec
                writ.spec-demo.signup-slip-ensures-spec writ.spec-demo.signup-slip-when-spec]]
      (let [msg (report s)]
        (is (str/includes? msg "fails for") msg)
        (is (readable? msg) msg)))))

;; --- each kind of destructuring -------------------------------------------------------

(defn- shown
  "Each return path of fn form f as routing shows it, and as an outcome
  error shows it."
  [f]
  (mapv (juxt routing/show returns/show-path) (returns/returns-of f)))

(defn- all-readable [f]
  (let [ss (shown f)]
    (is (seq ss))
    (doseq [[a b] ss]
      (is (readable? a) a)
      (is (readable? b) b))
    ss))

(deftest vector-destructuring
  (testing "in a let"
    (let [ss (all-readable '(fn [x] (let [[o v] (f x)] (if (= o :ok) [:ok v] [:no x]))))]
      (is (some #(= "[:ok v], when (= o :ok), where [o v] is (f x)" (first %)) ss) (pr-str ss))))
  (testing "in a fn's params"
    (let [ss (all-readable '(fn [[o v]] (if (= o :ok) [:ok v] [:no o])))]
      (is (some #(= "[:ok v], when (= o :ok)" (first %)) ss) (pr-str ss))))
  (testing "with :as"
    (let [ss (all-readable '(fn [x] (let [[o :as all] (f x)] (if o [:ok all] [:no x]))))]
      (is (some #(= "[:ok all], when o, where [o :as all] is (f x)" (first %)) ss) (pr-str ss)))))

(deftest map-destructuring
  (testing ":keys, :or and :as in a fn's params"
    (let [ss (all-readable '(fn [{:keys [a b] :or {b 1} :as m}] (if (pos? b) [:ok m] [:no a])))]
      (is (some #(= "[:ok m], when (pos? b)" (first %)) ss) (pr-str ss))
      (is (some #(= "[:no a], when (not (pos? b))" (first %)) ss) (pr-str ss))))
  (testing "in a let, nested"
    (let [ss (all-readable '(fn [x] (let [{a :a {:keys [c]} :n} (f x)] (if c [:ok a] [:no x]))))]
      (is (some #(= "[:ok a], when c, where {a :a, {:keys [c]} :n} is (f x)" (first %)) ss) (pr-str ss)))))

(deftest rest-destructuring
  (testing "in a let"
    (let [ss (all-readable '(fn [xs] (let [[x & more] (seq xs)] (if more [:more more] [:one x]))))]
      (is (some #(= "[:more more], when more, where [x & more] is (seq xs)" (first %)) ss) (pr-str ss))))
  (testing "in a fn's params"
    (all-readable '(fn [[x & more]] (if (seq more) [:more more] [:one x])))))

(deftest loop-destructuring
  (let [ss (all-readable '(fn [xs] (loop [[x & more] xs, n 0]
                                     (if x (recur more (inc n)) [:done n]))))]
    (is (some #(= "[:done n], when (not x)" (second %)) ss) (pr-str ss))))

(deftest a-destructured-local-returned-is-one-path
  (testing "an :as name returned is the value it names, not each case of a seq read as a map"
    (let [ps (returns/returns-of '(fn [{:keys [a] :as m}] (if a [:x a] m)))]
      (is (= 2 (count ps)) (pr-str ps))
      (is (= "it is m, a value the code is given" (:open (second ps))) (pr-str ps))))
  (testing "a destructured item returned is named by its name"
    (let [[p] (returns/returns-of '(fn [x] (let [[o v] (f x)] v)))]
      (is (= 'v (:form p)) (pr-str p))
      (is (readable? (:open p)) (:open p)))))
