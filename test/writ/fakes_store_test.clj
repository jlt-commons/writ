(ns writ.fakes-store-test
  "A fake's store as state (writ-3pl.3): a shell with an atom of its own saves to a store
  a fake keeps, and a shell law about what it saved, which sets the store and the atom with
  with-vars, is run against the fakes and, taken to the kernel, checked over the shell's
  source with the faked fn read as its fake."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.string :as str]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model.state :as kst]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec.fakes]
            [writ.spec.instrument :as instrument]))

(use-fixtures :once core-support/isolated-session)

(def ^:private budget
  "Verdicts, not speed: no wall-clock limit of the default's, which CI's slower runners
  would make depend on the machine."
  {})

(def ^:private n (atom 0))

(defn- load-spec
  "A fresh spec namespace over writ.spec-demo.orderbook holding forms; its name."
  [& forms]
  (let [nm (symbol (str "writ.fakes-store-test.s" (swap! n inc) "-" (System/nanoTime) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec-demo.orderbook-shell :as ~'shell]
                                   [writ.spec :refer [~'spec ~'ann ~'fake ~'store ~'shell-law]]
                                   [writ.spec.vars :refer [~'with-vars ~'vars-now]]))
                 (~'spec writ.spec-demo.orderbook {:test false})
                 (~'ann ~'order [~'String ~'Nat ~'-> {:sku ~'String :qty ~'Nat}])
                 ~@forms)))
    nm))

(def ^:private saved-law
  '(forall [sku String qty Nat n Int saved (Map Int {:sku String :qty Nat})]
     (with-vars [shell/next-id n orders saved]
       (let [[_ id] (shell/place! sku qty)]
         (and (= (inc n) id)
              (= {:sku sku :qty qty} (get (:orders (vars-now [orders])) id)))))))

(defn- fakes-of
  "The fake sources of spec s, as writ.spec.fakes hands them to the kernel route."
  [s]
  (#'writ.spec.fakes/fake-sources (instrument/entry s nil) s))

(defn- shell-of
  "The shell results of spec s, which has no source file for spec/check to read: its
  store errors are found before any run."
  [s]
  (writ.spec.fakes/check-shell {:e (instrument/entry s nil) :opts {}}))

(defn- kernel [s prop & [fakes]]
  (kl/ensure-session!)
  (binding [kst/*fakes* fakes]
    (:kernel (first (:results (kl/check-laws s [{:law 'x :status :tested :prop prop}] {} budget))))))

(deftest a-law-about-what-the-shell-saved-runs-against-the-fakes
  (let [r (spec/check 'writ.spec-demo.orderbook-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= [{:name 'saves-the-order-under-its-number :status :ok}] (:shell r)))))

(deftest a-law-about-what-the-shell-saved-is-kernel-checked
  (let [r (spec/check 'writ.spec-demo.orderbook-spec {:seed 42 :kernel budget})
        [sl] (:shell r)]
    (is (:ok r) (:message r))
    (is (= :ok (:status sl)))
    (is (= :kernel-checked (get-in sl [:kernel :status])) (pr-str sl))
    (is (= ["Classical.choice" "Quot.sound" "propext"] (get-in sl [:kernel :axioms])))
    (is (str/includes? (:message r) "shell law `saves-the-order-under-its-number` checked by writ's kernel for every input")
        (:message r))))

(deftest the-kernel-reads-the-fake-not-the-fn-it-replaces
  (testing "with no fakes the shell's save! is its own, which writes a file"
    (let [k (kernel 'writ.spec-demo.orderbook-spec saved-law)]
      (is (= :not-checked (:status k)))
      (is (re-find #"side-effect: \(spit" (str (:detail k))) (pr-str k))))
  (testing "a fake that names no fn form is not read for the fn"
    (is (= {} (fakes-of (load-spec '(fake shell/save! (constantly nil))))))))

(deftest a-broken-shell-fails-with-a-counterexample
  (let [r (spec/check 'writ.spec-demo.orderbook-bad-spec {:seed 42 :kernel budget})
        m (:message r)
        [sl] (:shell r)]
    (is (not (:ok r)))
    (is (= :failed (:status sl)))
    (is (re-find #"shell law `saves-the-order-under-its-number` fails for \[sku \"[^\"]*\" qty \d+ n -?\d+ saved \{" m) m)
    (testing "a law the runs refute is not taken to the kernel"
      (is (nil? (:kernel sl)))))
  (testing "taken to the kernel anyway, it is not checked"
    (let [k (kernel 'writ.spec-demo.orderbook-bad-spec saved-law (fakes-of 'writ.spec-demo.orderbook-bad-spec))]
      (is (not= :kernel-checked (:status k)) (pr-str k))))
  (testing "nor is a false law about the good shell: the order is not under the old number"
    (let [prop '(forall [sku String qty Nat n Int saved (Map Int {:sku String :qty Nat})]
                  (with-vars [shell/next-id n orders saved]
                    (shell/place! sku qty)
                    (= {:sku sku :qty qty} (get (:orders (vars-now [orders])) n))))
          k (kernel 'writ.spec-demo.orderbook-spec prop (fakes-of 'writ.spec-demo.orderbook-spec))]
      (is (not= :kernel-checked (:status k)) (pr-str k)))))

(deftest a-store-is-set-by-each-law-that-reads-it
  (testing "a law that reads the store without setting it sees what a run before it left"
    (let [s (load-spec '(store orders (Map Int {:sku String :qty Nat}))
                       '(fake shell/save! (fn [id o] (swap! orders assoc id o)))
                       '(shell-law peeks
                          (forall [sku String qty Nat]
                            (with-vars [shell/next-id 0]
                              (shell/place! sku qty)
                              (some? (get @orders 1))))))
          [r] (shell-of s)]
      (is (= :failed (:status r)))
      (is (str/includes? (first (:errors r)) "shell law `peeks` reads store `orders` without setting it") (pr-str r))))
  (testing "a law that sets it to a binder of another shape"
    (let [s (load-spec '(store orders (Map Int {:sku String :qty Nat}))
                       '(fake shell/save! (fn [id o] (swap! orders assoc id o)))
                       '(shell-law sets-a-number
                          (forall [sku String qty Nat k Nat]
                            (with-vars [shell/next-id 0 orders k]
                              (vector? (shell/place! sku qty))))))
          [r] (shell-of s)]
      (is (= :failed (:status r)))
      (is (str/includes? (first (:errors r)) "shell law `sets-a-number` sets store `orders`, of shape (Map Int {:sku String, :qty Nat}), to `k`, a Nat")
          (pr-str r)))))

(deftest malformed-stores-are-refused
  (is (thrown-with-msg? Exception #"`store` takes a name and a shape"
        (macroexpand '(writ.spec/store writ/orders (Map Int Nat))))))
