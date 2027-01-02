(ns writ.fakes-store-test
  "A fake's store as state (writ-3pl.3): a shell with an atom of its own saves to a store
  a fake keeps, and a shell law about what it saved, which sets the store and the atom with
  with-vars, is run against the fakes and, taken to the kernel, checked over the shell's
  source with the faked fn read as its fake."
  (:require [clojure.data.json :as json]
            [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.string :as str]
            [writ.bundle :as bundle]
            [writ.bundle.kernel :as bk]
            [writ.canonical :as canonical]
            [writ.hash :as hash]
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

;; ── Shell kernel evidence in bundle, summary, and writ.bundle.kernel ────────────────────

(def ^:private bundle-dir
  (str (System/getProperty "java.io.tmpdir") "/writ-shell-kernel-evidence-" (System/nanoTime)))

(defn- reid [b] (assoc b :id (canonical/content-id (dissoc b :id))))

(defn- rebind [b ev]
  (reid (assoc-in b [:kernel :sha256] (hash/sha256 ev))))

(defn- edit-ev [ev g] (pr-str (g (edn/read-string ev))))

(defn- write-bundle-copy! [nm b ev]
  (let [p (str bundle-dir "/" nm)]
    (io/make-parents p)
    (spit p (pr-str b))
    (let [kf (bundle/kernel-evidence-file p (:kernel b))]
      (.delete kf)
      (when ev (spit kf ev)))
    p))

(defn- verify-copy [nm b ev]
  (bundle/verify (write-bundle-copy! nm b ev)))

(defn- tamper-shell-theorem [ev g]
  (edit-ev ev (fn [m]
                (let [lines (vec (str/split-lines (get-in m [:shell :export])))
                      i (last (keep-indexed (fn [i l] (when (str/starts-with? l "{\"thm\"") i)) lines))]
                  (assoc-in m [:shell :export]
                            (str/join "\n" (update lines i #(json/write-str (g (json/read-str %))))))))))

(deftest shell-kernel-evidence-round-trips-and-rejects-tampering
  (let [p (str bundle-dir "/orderbook.bundle")
        _ (io/make-parents p)
        r (spec/check 'writ.spec-demo.orderbook-spec {:seed 42 :cache false :kernel budget :bundle p})
        b (edn/read-string (slurp p))
        kf (bundle/kernel-evidence-file p (:kernel b))
        ev (slurp kf)
        evm (edn/read-string ev)
        v (bundle/verify p)]
    (is (:ok r) (:message r))
    (testing "kernel summary counts regular, totality, and shell laws accurately"
      (is (= {:checked 1 :tested-checked 0 :laws 1 :not-checked {}
              :total {:checked 1 :tested-checked 0 :fns 1 :not-checked {}}
              :shell {:checked 1 :laws 1 :not-checked {}}}
             (:kernel r)))
      (is (str/includes? (:message r) "1 of 1 shell laws checked by writ's kernel") (:message r)))
    (testing "bundle reference and evidence file carry shell laws covered by the bundle id"
      (is (= ['an-order-holds-its-sku-and-qty 'order:total] (get-in b [:kernel :laws])))
      (is (= ['saves-the-order-under-its-number] (get-in b [:kernel :shell-laws])))
      (is (= (hash/sha256 ev) (get-in b [:kernel :sha256])))
      (is (= ['saves-the-order-under-its-number] (mapv :law (get-in evm [:shell :laws]))))
      (is (string? (get-in evm [:shell :export]))))
    (testing "bundle/verify re-admits both regular and shell theorems"
      (is (:ok v) (pr-str (select-keys v [:error :detail])))
      (is (= ['an-order-holds-its-sku-and-qty 'order:total] (:kernel-checked v)))
      (is (= [] (:kernel-tested v)))
      (is (= ['saves-the-order-under-its-number] (:kernel-shell-checked v)))
      (let [vb (bundle/verify b {:kernel-file kf})]
        (is (:ok vb) (pr-str vb))
        (is (= ['saves-the-order-under-its-number] (:kernel-shell-checked vb)))))
    (testing "missing evidence file reports shell laws unverified"
      (let [m (verify-copy "orderbook-missing.bundle" b nil)]
        (is (:ok m))
        (is (= [] (:kernel-checked m)))
        (is (= [] (:kernel-shell-checked m)))
        (is (= :evidence-missing (get-in m [:kernel-unverified :reason])))
        (is (= ['saves-the-order-under-its-number] (get-in m [:kernel-unverified :shell-laws]))))
      (let [m (bundle/verify b)]
        (is (:ok m))
        (is (= :no-evidence-file (get-in m [:kernel-unverified :reason])))
        (is (= ['saves-the-order-under-its-number] (get-in m [:kernel-unverified :shell-laws])))))
    (testing "editing :shell-laws without updating the bundle id is refused"
      (is (= :invalid-bundle (:error (verify-copy "bad-id.bundle" (assoc-in b [:kernel :shell-laws] ['other]) ev)))))
    (testing "tampered shell evidence is refused by bundle/verify and writ.bundle.kernel"
      (let [forged (fn [nm ev'] (:error (verify-copy nm (rebind b ev') ev')))
            shell-thms (keep (fn [l] (when (str/starts-with? l "{\"thm\"") (json/read-str l)))
                             (str/split-lines (get-in evm [:shell :export])))
            first-thm (first shell-thms)]
        (is (= :kernel-evidence-mismatch
               (:error (verify-copy "shell-unrehashed.bundle" b (str ev " ")))))
        (is (= :kernel-rejected
               (forged "shell-proof.bundle"
                       (tamper-shell-theorem ev #(assoc-in % ["thm" "value"] (get-in first-thm ["thm" "value"]))))))
        (is (= :kernel-rejected
               (forged "shell-stmt.bundle"
                       (tamper-shell-theorem ev #(assoc-in % ["thm" "type"] (get-in first-thm ["thm" "type"]))))))
        (is (= :kernel-statement-rejected
               (forged "shell-codecs.bundle"
                       (edit-ev ev #(update-in % [:shell :laws 0 :theorems 0 :codecs]
                                               (fn [cs] (mapv (constantly "CljM.encBool") cs)))))))
        (is (= :kernel-unsafe-declaration
               (forged "shell-axiom.bundle"
                       (edit-ev ev #(update-in % [:shell :export] str
                                               "\n{\"axiom\":{\"name\":0,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}")))))
        (is (= :invalid-kernel-section
               (forged "shell-empty-thms.bundle"
                       (edit-ev ev #(assoc-in % [:shell :laws 0 :theorems] [])))))
        (is (= :invalid-kernel-section
               (forged "shell-certs.bundle"
                       (edit-ev ev #(assoc-in % [:shell :certificates] [])))))
        (is (= :kernel-evidence-mismatch
               (forged "shell-dropped.bundle" (edit-ev ev #(dissoc % :shell)))))
        (is (= :kernel-evidence-mismatch
               (:error (let [b' (rebind (update b :kernel dissoc :shell-laws) ev)]
                         (verify-copy "shell-unref.bundle" b' ev)))))
        (is (= :kernel-unknown-law
               (:error (let [ev' (edit-ev ev #(assoc-in % [:shell :laws 0 :law] 'forged-shell-law))
                             b' (rebind (assoc-in b [:kernel :shell-laws] ['forged-shell-law]) ev')]
                         (verify-copy "shell-forged-name.bundle" b' ev'))))
            "a forged shell law name in both bundle and evidence is refused")
        (is (= :kernel-unknown-law
               (:error (let [ev' (edit-ev ev #(assoc-in % [:shell :laws 0 :law] 'an-order-holds-its-sku-and-qty))
                             b' (rebind (assoc-in b [:kernel :shell-laws] ['an-order-holds-its-sku-and-qty]) ev')]
                         (verify-copy "shell-reg-name.bundle" b' ev'))))
            "a regular law name cannot masquerade as a shell law")
        (is (= :kernel-unknown-law
               (:error (let [ev' (edit-ev ev #(assoc-in % [:laws 0 :law] 'saves-the-order-under-its-number))
                             b' (rebind (assoc-in b [:kernel :laws 0] 'saves-the-order-under-its-number) ev')]
                         (verify-copy "reg-shell-name.bundle" b' ev'))))
            "a shell law name cannot masquerade as a regular law")
        (is (= :kernel-unknown-law
               (:error (bk/verify evm #{'an-order-holds-its-sku-and-qty 'order:total} {})))
            "writ.bundle.kernel refuses shell laws not in the allowed shell-laws map")
        (is (= :invalid-kernel-section
               (:error (bk/verify evm #{'an-order-holds-its-sku-and-qty 'order:total}
                                  #{'saves-the-order-under-its-number})))
            "writ.bundle.kernel refuses a bare shell-laws set without spec-derived expectations")
        (is (= :kernel-statement-rejected
               (forged "shell-sub-regular.bundle"
                       (edit-ev ev #(assoc % :shell {:export (:export %)
                                                     :laws [{:law 'saves-the-order-under-its-number
                                                             :theorems (:theorems (first (:laws %)))}]}))))
            "wholesale substitution of valid regular export and theorem descriptors under a shell law name is refused")
        (is (= :kernel-statement-rejected
               (forged "shell-sub-renamed.bundle"
                       (edit-ev ev (fn [m]
                                     (let [reg-thm (first (:theorems (first (:laws m))))
                                           renamed-exp (str/replace (:export m)
                                                                    "an_order_holds_its_sku_and_qty"
                                                                    "saves_the_order_under_its_number")
                                           renamed-thm (-> reg-thm
                                                           (update :name str/replace
                                                                   "an_order_holds_its_sku_and_qty"
                                                                   "saves_the_order_under_its_number")
                                                           (update :model str/replace
                                                                   "an_order_holds_its_sku_and_qty"
                                                                   "saves_the_order_under_its_number"))]
                                       (assoc m :shell {:export renamed-exp
                                                        :laws [{:law 'saves-the-order-under-its-number
                                                                :theorems [renamed-thm]}]}))))))
            "renamed regular export under the shell law's own theorem name is still refused")
        (is (= :kernel-statement-rejected
               (forged "shell-bogus-assumes.bundle"
                       (edit-ev ev #(assoc-in % [:shell :laws 0 :assumes] "forged assumption"))))
            "shell law entry with an unexpected :assumes note is refused")
        (is (= :kernel-evidence-mismatch
               (forged "shell-dup-ev.bundle"
                       (edit-ev ev #(update-in % [:shell :laws] (fn [ls] (conj ls (first ls)))))))
            "duplicate shell law evidence entries are refused by bundle/verify")
        (is (= :invalid-kernel-section
               (:error (bk/verify (update-in evm [:shell :laws] #(conj % (first %)))
                                  #{'an-order-holds-its-sku-and-qty 'order:total}
                                  (writ.spec.fakes/shell-law-expectations
                                    (instrument/entry 'writ.spec-demo.orderbook-spec nil)
                                    'writ.spec-demo.orderbook-spec {}))))
            "duplicate shell law evidence entries are refused directly by writ.bundle.kernel")
        (is (= :invalid-bundle
               (:error (let [ev' (edit-ev ev #(update-in % [:shell :laws] (fn [ls] (conj ls (first ls)))))
                             b' (rebind (assoc-in b [:kernel :shell-laws]
                                                  ['saves-the-order-under-its-number
                                                   'saves-the-order-under-its-number])
                                        ev')]
                         (verify-copy "shell-dup-ref.bundle" b' ev'))))
            "duplicate :shell-laws in bundle reference are refused")
        (testing "faked callee mismatch is refused directly by writ.bundle.kernel"
          (let [specs (writ.spec.fakes/shell-law-expectations
                        (instrument/entry 'writ.spec-demo.orderbook-spec nil)
                        'writ.spec-demo.orderbook-spec {})
                wrong-callee (assoc-in specs ['saves-the-order-under-its-number :cases 0 :modes 0 :callees 0 :base]
                                       "clj.writ_spec_demo_orderbook_shell.other_fake")]
            (is (:ok (bk/verify evm #{'an-order-holds-its-sku-and-qty 'order:total} specs)))
            (is (= :kernel-statement-rejected
                   (:error (bk/verify evm #{'an-order-holds-its-sku-and-qty 'order:total} wrong-callee))))))))))

(deftest shell-only-kernel-evidence-round-trips-and-rejects-tampering
  (let [p (str bundle-dir "/shell-only.bundle")
        _ (io/make-parents p)
        r (spec/check 'writ.spec-demo.orderbook-shell-only-spec {:seed 42 :cache false :kernel budget :bundle p})
        b (edn/read-string (slurp p))
        kf (bundle/kernel-evidence-file p (:kernel b))
        ev (slurp kf)
        evm (edn/read-string ev)
        v (bundle/verify p)]
    (is (:ok r) (:message r))
    (is (= {:checked 0 :tested-checked 0 :laws 0 :not-checked {}
            :shell {:checked 1 :laws 1 :not-checked {}}}
           (:kernel r)))
    (is (str/includes? (:message r) "1 of 1 shell laws checked by writ's kernel") (:message r))
    (is (not (str/includes? (:message r) "0 of 0 laws checked")) (:message r))
    (is (= [] (get-in b [:kernel :laws])))
    (is (= ['saves-the-order-under-its-number] (get-in b [:kernel :shell-laws])))
    (is (nil? (:export evm)))
    (is (= [] (:laws evm)))
    (is (:ok v) (pr-str (select-keys v [:error :detail])))
    (is (= [] (:kernel-checked v)))
    (is (= [] (:kernel-tested v)))
    (is (= ['saves-the-order-under-its-number] (:kernel-shell-checked v)))
    (testing "missing evidence file on shell-only bundle"
      (let [m (verify-copy "shell-only-missing.bundle" b nil)]
        (is (:ok m))
        (is (= [] (:kernel-checked m)))
        (is (= [] (:kernel-shell-checked m)))
        (is (= :evidence-missing (get-in m [:kernel-unverified :reason])))
        (is (= ['saves-the-order-under-its-number] (get-in m [:kernel-unverified :shell-laws])))))
    (testing "stray top-level export with empty :laws is refused"
      (let [ev' (edit-ev ev #(assoc % :export (get-in % [:shell :export])))]
        (is (= :invalid-kernel-section (:error (verify-copy "shell-only-stray-export.bundle" (rebind b ev') ev'))))))
    (testing "tampered shell export on shell-only bundle is refused"
      (let [first-thm (first (keep (fn [l] (when (str/starts-with? l "{\"thm\"") (json/read-str l)))
                                   (str/split-lines (get-in evm [:shell :export]))))
            ev' (tamper-shell-theorem ev #(assoc-in % ["thm" "value"] (get-in first-thm ["thm" "value"])))]
        (is (= :kernel-rejected (:error (verify-copy "shell-only-bad-proof.bundle" (rebind b ev') ev'))))))))

(deftest kernel-false-and-unchecked-shell-laws-produce-no-shell-evidence
  (testing ":kernel false skips shell kernel checking and emits no kernel evidence"
    (let [p (str bundle-dir "/kernel-false.bundle")
          _ (io/make-parents p)
          r (spec/check 'writ.spec-demo.orderbook-spec {:seed 42 :cache false :kernel false :bundle p})
          b (edn/read-string (slurp p))
          v (bundle/verify p)]
      (is (:ok r) (:message r))
      (is (nil? (:kernel r)))
      (is (nil? (:kernel (first (:shell r)))))
      (is (nil? (:kernel b)))
      (is (nil? (:writ.spec/kernel-evidence r)))
      (is (:ok v) (pr-str v))
      (is (nil? (:kernel-shell-checked v)))))
  (testing "a shell law the kernel does not check is counted in :kernel :shell and omitted from bundle :shell-laws"
    (let [p (str bundle-dir "/kiosk.bundle")
          _ (io/make-parents p)
          r (spec/check 'writ.spec-demo.kiosk-spec {:seed 42 :cache false :kernel budget :bundle p})
          b (edn/read-string (slurp p))
          kf (bundle/kernel-evidence-file p (:kernel b))
          evm (edn/read-string (slurp kf))
          v (bundle/verify p)]
      (is (:ok r) (:message r))
      (is (= 0 (get-in r [:kernel :shell :checked])))
      (is (= 1 (get-in r [:kernel :shell :laws])))
      (is (= 1 (apply + (vals (get-in r [:kernel :shell :not-checked])))))
      (is (nil? (get-in b [:kernel :shell-laws])))
      (is (nil? (:shell evm)))
      (is (:ok v) (pr-str v))
      (is (nil? (:kernel-shell-checked v)))
      (testing "substituting valid regular evidence under an uncheckable shell law is refused"
        (let [ev' (pr-str (assoc evm :shell {:export (:export evm)
                                             :laws [{:law 'reserves-then-charges-once
                                                     :theorems (:theorems (first (:laws evm)))}]}))
              b' (rebind (assoc-in b [:kernel :shell-laws] ['reserves-then-charges-once]) ev')]
          (is (= :kernel-statement-rejected (:error (verify-copy "kiosk-sub-regular.bundle" b' ev')))))))))

(deftest duplicate-shell-law-declarations-are-rejected
  (testing "registering two shell laws with the same name fails immediately"
    (is (thrown-with-msg? Exception #"duplicate `shell-law` declaration for `dup`"
          (load-spec '(store orders (Map Int {:sku String :qty Nat}))
                     '(fake shell/save! (fn [id o] (swap! orders assoc id o)))
                     '(shell-law dup (forall [sku String qty Nat] true))
                     '(shell-law dup (forall [sku String qty Nat] true))))))
  (testing "duplicate shell-laws entries passed directly to check-shell-with-evidence fail before checking"
    (let [s (load-spec '(store orders (Map Int {:sku String :qty Nat}))
                       '(fake shell/save! (fn [id o] (swap! orders assoc id o)))
                       '(shell-law dup (forall [sku String qty Nat] true)))
          e (update (instrument/entry s nil) :shell-laws #(conj % (first %)))]
      (is (thrown-with-msg? Exception #"shell law `dup` is defined more than once"
            (writ.spec.fakes/check-shell-with-evidence {:e e :opts {}}))))))
