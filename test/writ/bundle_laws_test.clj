(ns writ.bundle-laws-test
  "verify loads a bundle's spec and holds every law of the bundle to the
  laws a check of it runs, through the check's own code: a law forged,
  dropped or renamed is refused by name, whatever kind of law it is, and
  so is a proof replayed against code, assumptions or a dependency the
  spec does not give."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [writ.bundle :as bundle]
            [writ.canonical :as canonical]
            [writ.spec :as spec]))

(defn- reidentify [value]
  (assoc value :id (canonical/content-id (dissoc value :id))))

(def ^:private evidence
  (memoize (fn [spec-ns]
             (:writ.spec/proof-evidence (spec/check spec-ns {:seed 42})))))

(defn- entry [b law]
  (first (filter #(= law (:law %)) (:laws b))))

(defn- update-laws [b f]
  (reidentify (update b :laws #(vec (f %)))))

(defn- refused-naming? [v law]
  (and (not (:ok v)) (str/includes? (pr-str (:detail v)) (str law))))

(defn- forged
  "b with law's entry replaced by another proved law's, under law's name;
  with no other, law's own entry stating something else."
  [b law]
  (let [other (first (remove #(or (= law (:law %)) (= :alias (:kind %))) (:laws b)))
        forgery (if other
                  (assoc other :law law)
                  (assoc-in (entry b law) [:args :prop] '(forall [n Int] (= n n))))]
    (update-laws b (fn [ls] (map #(if (= law (:law %)) forgery %) ls)))))

(defn- dropped
  "b without law's proof, still saying it is proved."
  [b law]
  (update-laws b (fn [ls] (remove #(= law (:law %)) ls))))

(defn- dropped-whole
  "b without law's proof or status."
  [b law]
  (reidentify (-> b
                  (update :laws (fn [ls] (vec (remove #(= law (:law %)) ls))))
                  (update :statuses dissoc law))))

(defn- renamed
  "b with law under name n, its proof and status."
  [b law n]
  (reidentify (-> b
                  (update :laws (fn [ls] (mapv #(if (= law (:law %)) (assoc % :law n) %) ls)))
                  (update :statuses #(-> % (dissoc law) (assoc n (get % law)))))))

(defn- refused-every-way
  "law, proved in spec-ns's bundle, is refused by name forged, dropped,
  dropped with its status, and renamed; the bundle itself verifies."
  [spec-ns law]
  (let [b (evidence spec-ns)
        v (bundle/verify b)]
    (is (:ok v) (pr-str (select-keys v [:error :detail])))
    (is (some? (entry b law)) (str law " is not proved in " spec-ns ": " (mapv :law (:laws b))))
    (when (some? (entry b law))
      (testing (str law " forged")
        (let [v (bundle/verify (forged b law))]
          (is (refused-naming? v law) (pr-str v))))
      (testing (str law " dropped")
        (let [v (bundle/verify (dropped b law))]
          (is (refused-naming? v law) (pr-str v))))
      (testing (str law " dropped with its status")
        (let [v (bundle/verify (dropped-whole b law))]
          (is (refused-naming? v law) (pr-str v))))
      (testing (str law " renamed")
        (let [n (symbol (str law "-renamed"))
              v (bundle/verify (renamed b law n))]
          (is (refused-naming? v n) (pr-str v)))))))

(defn- refused-as-status
  "law, which spec-ns's check runs but does not prove, is refused by name
  when its status is dropped, renamed, or said to be proved."
  [spec-ns law]
  (let [b (evidence spec-ns)]
    (is (:ok (bundle/verify b)) (pr-str (select-keys (bundle/verify b) [:error :detail])))
    (is (contains? (:statuses b) law) (str law " is not run by " spec-ns ": " (pr-str (:statuses b))))
    (is (not= :proved (get (:statuses b) law)))
    (testing (str law "'s status dropped")
      (let [v (bundle/verify (reidentify (update b :statuses dissoc law)))]
        (is (refused-naming? v law) (pr-str v))))
    (testing (str law "'s status renamed")
      (let [n (symbol (str law "-renamed"))
            v (bundle/verify (renamed b law n))]
        (is (refused-naming? v n) (pr-str v))))
    (testing (str law " said to be proved")
      (let [v (bundle/verify (reidentify (assoc-in b [:statuses law] :proved)))]
        (is (refused-naming? v law) (pr-str v))))))

(deftest behaviour-step-and-route-laws-are-held-to-the-spec
  (doseq [law '[ticket-desk:pay ticket-desk:pay#cases ticket-desk:pay#route.1
                ticket-desk:pay:paid:ensures ticket-desk:pay:short:when]]
    (refused-every-way 'writ.spec-demo.ticket-desk-laws-spec law)))

(deftest behaviour-loop-laws-are-held-to-the-spec
  (refused-every-way 'writ.spec-demo.loiter-spec 'loiter:circle:again#same))

(deftest temporal-pattern-laws-are-held-to-the-spec
  (doseq [law '[ticket-desk#after ticket-desk#never ticket-desk#once]]
    (refused-every-way 'writ.spec-demo.ticket-desk-runs-spec law))
  (refused-every-way 'writ.spec-demo.ticket-hunt-laws-spec 'ticket-hunt:reserve:at))

(deftest nested-interface-laws-are-held-to-the-spec
  (refused-every-way 'writ.spec-demo.front-desk-spec 'front-desk:writ.spec-demo.onboarding:at))

(deftest data-chain-laws-are-held-to-the-spec
  (refused-every-way 'writ.spec-demo.signup-spec 'signup:fetch-profile:found:changes)
  (refused-every-way 'writ.spec-demo.signup-spec 'signup:validate-session:authorized:when))

(deftest keeps-requires-laws-are-held-to-the-spec
  (refused-every-way 'writ.spec-demo.shop-spec 'checkout:keeps-requires))

(deftest example-laws-are-held-to-the-spec
  ;; an example is a closed law, evaluated, never in the bundle's proofs
  (refused-as-status 'writ.spec-demo.bulk-example-named-spec 'example:price:1))

(deftest join-out-and-loop-laws-are-held-to-the-spec
  ;; witnessed laws: the bundle proves none, and says so
  (doseq [law '[profile-page:fetch-user&fetch-orders:error profile-page:fetch-user&fetch-orders:ok]]
    (refused-as-status 'writ.spec-demo.profile-page-spec law))
  ;; an :out law and a loop law, proved: held to the spec as any proved law
  (refused-every-way 'writ.spec-demo.profile-page-spec 'profile-page:start:bad:out)
  (refused-every-way 'writ.spec-demo.ticket-hunt-spec 'ticket-hunt:reserve#loop))

(deftest a-step-law-proved-without-its-totality-replays-and-says-so
  ;; receive:mailbox:scan may not throw, which writ cannot prove; the law
  ;; is proved with that dropped, and its replay must drop it too
  (let [b (evidence 'writ.spec-demo.mailbox-spec)
        v (bundle/verify b)]
    (is (:ok v) (pr-str (select-keys v [:error :detail])))
    (is (= [{:law 'receive:mailbox:scan :status :replayed :total-unproved true}]
           (filter :total-unproved (:laws v))))
    (testing "a fn's totality law may not drop it"
      (let [s (evidence 'writ.spec-demo.shop-spec)
            v (bundle/verify (update-laws s (fn [ls] (map #(if (= 'checkout:total (:law %))
                                                              (update % :args dissoc :total)
                                                              %)
                                                           ls))))]
        (is (refused-naming? v 'checkout:total) (pr-str v))))))

(deftest graph-of-types-laws-are-held-to-the-spec
  ;; (graph {...}) over refined types: a step per ann, its refusal under
  ;; :when, and an (at State pred) invariant as each edge's obligation
  (doseq [law '[account:open:withdraw account:open:withdraw:refused account:open:close]]
    (refused-every-way 'writ.spec-demo.account-spec law))
  (doseq [law '[account:open:withdraw->open account:open:withdraw:when]]
    (refused-as-status 'writ.spec-demo.account-spec law))
  (refused-every-way 'writ.spec-demo.gauge-spec 'gauge:hot:cool))

(deftest a-state-graph-gives-no-law-of-its-own
  ;; (graph {:step f ...} state {event state} ...) is run, not proved: its
  ;; spec's laws are the fn's, and a law in the graph's name is not one
  (let [b (evidence 'writ.spec-demo.turnstile-spec)]
    (is (= '{step:total :proved} (:statuses b)) (pr-str (:statuses b)))
    (refused-every-way 'writ.spec-demo.turnstile-spec 'step:total)
    (let [v (bundle/verify (renamed b 'step:total 'turnstile:locked:coin))]
      (is (refused-naming? v 'turnstile:locked:coin) (pr-str v)))))

(deftest family-laws-are-held-to-the-spec
  (refused-every-way 'writ.spec-demo.algebra-spec 'equivalence:same-parity?:reflexive)
  (refused-every-way 'writ.spec-demo.algebra-spec 'lens:get-name:set-name:put-get))

(deftest a-user-law-may-not-squat-on-a-generated-name
  ;; checkout is signed, but its spec gives it no :ensures law
  (let [b (evidence 'writ.spec-demo.shop-spec)
        v (bundle/verify (renamed b 'the-right-password-pays-the-total 'checkout:ensures))]
    (is (not (contains? (:statuses b) 'checkout:ensures)))
    (is (refused-naming? v 'checkout:ensures) (pr-str v))))

(deftest statuses-are-the-laws-the-check-ran
  (let [b (evidence 'writ.spec-demo.slug-spec)
        unproved (first (for [[n st] (:statuses b) :when (not= :proved st)] n))]
    (is (:ok (bundle/verify b)))
    (is (some? unproved) (pr-str (:statuses b)))
    (testing "a law said to be proved with no proof"
      (let [v (bundle/verify (reidentify (assoc-in b [:statuses unproved] :proved)))]
        (is (refused-naming? v unproved) (pr-str v))))
    (testing "a proved law said to be only tested"
      (let [law (:law (first (:laws b)))
            v (bundle/verify (reidentify (assoc-in b [:statuses law] :tested)))]
        (is (refused-naming? v law) (pr-str v))))
    (testing "a law the check ran, left out"
      (let [v (bundle/verify (reidentify (update b :statuses dissoc unproved)))]
        (is (refused-naming? v unproved) (pr-str v))))
    (testing "a law the spec does not give"
      (let [v (bundle/verify (reidentify (assoc-in b [:statuses 'made-up-law] :tested)))]
        (is (refused-naming? v 'made-up-law) (pr-str v))))
    (testing "runtime evidence of a law the check did not find so"
      (let [law (:law (first (:laws b)))
            v (bundle/verify (reidentify (update b :runtime-evidence conj {:law law :status :witnessed :witness {}})))]
        (is (seq (:runtime-evidence b)) (pr-str (:runtime-evidence b)))
        (is (refused-naming? v law) (pr-str v))))
    (testing "a law left only tested is reported so"
      (let [v (bundle/verify b)]
        (is (= (get (:statuses b) unproved) (get (:statuses v) unproved)))))))

(deftest a-proof-replays-only-with-the-arguments-the-check-gives
  (let [b (evidence 'writ.spec-demo.shop-spec)
        law (:law (first (:laws b)))
        with-args (fn [f] (update-laws b (fn [ls] (map #(if (= law (:law %)) (update % :args f) %) ls))))]
    (is (:ok (bundle/verify b)))
    (testing "a law let through vacuous"
      (let [v (bundle/verify (with-args #(assoc % :allow-vacuous true)))]
        (is (refused-naming? v law) (pr-str v))
        (is (= [:allow-vacuous] (get-in v [:detail :keys])) (pr-str v))))
    (testing "a law given :requires its check does not give it"
      (let [v (bundle/verify (with-args #(assoc % :component-requires {'x/y {:params '[a] :body true}})))]
        (is (refused-naming? v law) (pr-str v))))
    (testing "a law's definitions swapped"
      (let [v (bundle/verify (with-args #(assoc % :defs {})))]
        (is (refused-naming? v law) (pr-str v))))))

(deftest a-proof-of-other-code-is-refused
  ;; account-lossy fails account-spec; the proofs of account, every name
  ;; moved to account-lossy, replay, but they are not proofs of its code
  (let [b (evidence 'writ.spec-demo.account-spec)
        moved (walk/postwalk (fn [x]
                               (cond (= x 'writ.spec-demo.account) 'writ.spec-demo.account-lossy
                                     (and (symbol? x) (= "writ.spec-demo.account" (namespace x)))
                                     (symbol "writ.spec-demo.account-lossy" (name x))
                                     :else x))
                             (dissoc b :sources :id))
        forged (reidentify (assoc moved :sources (bundle/loaded-sources '[writ.spec-demo.account-spec
                                                                          writ.spec-demo.account
                                                                          writ.spec-demo.account-lossy])))
        v (bundle/verify forged)]
    (is (:ok (bundle/verify b)))
    (is (not (:ok (spec/check 'writ.spec-demo.account-spec {:seed 42 :target 'writ.spec-demo.account-lossy}))))
    (is (= :law-mismatch (:error v)) (pr-str v))
    (is (some #{:defs} (get-in v [:detail :keys])) (pr-str v))))

(deftest assumptions-are-the-ones-the-spec-makes
  (let [b (evidence 'writ.spec-demo.slug-spec)]
    (testing "a fn the spec does not assume"
      (let [v (bundle/verify (reidentify (assoc-in b [:assumptions :sigs 'clojure.string/upper-case]
                                                   '{:params [String] :ret String})))]
        (is (= :assumption-mismatch (:error v)) (pr-str v))
        (is (refused-naming? v 'clojure.string/upper-case))))
    (testing "an assumption law stated otherwise"
      (let [a (first (get-in b [:assumptions :lemmas]))
            v (bundle/verify (reidentify (assoc-in b [:assumptions :lemmas 0 :prop] '(forall [s String] true))))]
        (is (= :assumption-mismatch (:error v)) (pr-str v))
        (is (refused-naming? v (:name a)))))))

(deftest a-dependency-is-a-spec-the-spec-uses
  (let [b (evidence 'writ.spec-demo.shop-spec)
        other (evidence 'writ.spec-demo.index-spec)
        v (bundle/verify (reidentify (update b :dependencies conj other)))]
    (is (:ok (bundle/verify b)))
    (is (= :dependency-mismatch (:error v)) (pr-str v))
    (is (refused-naming? v 'writ.spec-demo.index-spec))))
