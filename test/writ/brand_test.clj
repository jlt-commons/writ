(ns writ.brand-test
  "Brands: nominal types the static check keeps apart."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.brand :as brand]
            [writ.spec :as spec]))

(def ^:private sigs
  '{charge {:params [Cents Qty] :ret Cents}
    price-of {:params [{:price Cents :qty Qty}] :ret Cents}
    restock {:params [{:price Cents :qty Qty} Qty] :ret {:price Cents :qty Qty}}
    total {:params [Qty Cents] :ret Cents}})

(def ^:private brands '#{Cents Qty})

(defn- msg [forms]
  (try (brand/check! forms sigs brands) nil
       (catch Throwable t (.getMessage t))))

(deftest values-of-the-right-brand-pass
  (is (nil? (msg '[(defn charge [price qty] (* price qty))
                   (defn total [qty price] (charge price qty))
                   (defn price-of [line] (:price line))
                   (defn restock [line n] (assoc line :qty (+ n (:qty line))))]))))

(deftest swapped-arguments-are-caught
  (let [m (msg '[(defn charge [price qty] (* price qty))
                 (defn total [qty price] (charge qty price))])]
    (is (re-find #"in `total`, `charge` argument 1 \(price\) must be a Cents, but is `qty`, a Qty" m) m)))

(deftest a-let-body-result-keeps-the-local-brand
  (let [m (msg '[(defn price-of [line] (let [q (:qty line)] q))])]
    (is (re-find #"the result of `price-of` must be a Cents, but is `q`, a Qty" m) m)))

(deftest a-local-keeps-its-brand
  (let [m (msg '[(defn charge [price qty] (* price qty))
                 (defn total [qty price] (let [n qty] (charge n price)))])]
    (is (re-find #"argument 1 \(price\) must be a Cents" m) m)))

(deftest a-shadowing-fn-param-forgets-the-brand
  (is (nil? (msg '[(defn charge [price qty] (* price qty))
                   (defn total [qty price] ((fn [qty] (charge qty price)) 3))]))))

(deftest a-result-of-the-wrong-brand-is-caught
  (testing "returned directly"
    (let [m (msg '[(defn price-of [line] (:qty line))])]
      (is (re-find #"the result of `price-of` must be a Cents, but is `\(:qty line\)`, a Qty" m) m)))
  (testing "from one branch of an if"
    (let [m (msg '[(defn total [qty price] (if (zero? qty) price qty))])]
      (is (re-find #"the result of `total` must be a Cents, but is `qty`, a Qty" m) m))))

(deftest a-record-field-of-the-wrong-brand-is-caught
  (let [m (msg '[(defn restock [line n] (assoc line :price n))])]
    (is (re-find #"in `restock`, field :price of `line` must be a Cents, but is `n`, a Qty" m) m))
  (let [m (msg '[(defn restock [line n] {:price n :qty n})])]
    (is (re-find #"the result of `restock`, field :price must be a Cents, but is `n`, a Qty" m) m)))

(deftest a-plain-value-goes-anywhere
  (is (nil? (msg '[(defn charge [price qty] (* price qty))
                   (defn total [qty price] (charge 100 (inc qty)))]))))

;; --- through the spec --------------------------------------------------------

(deftest a-spec-with-brands-catches-the-swap
  (let [ok (spec/check 'writ.spec-demo.pricing-spec {:seed 42})
        bad (spec/check 'writ.spec-demo.pricing-spec {:seed 42 :target 'writ.spec-demo.pricing-swapped})]
    (is (:ok ok) (:message ok))
    (is (not (:ok bad)))
    (is (re-find #"in `line-total`, `charge` argument 1 \(price\) must be a Cents, but is `\(:qty line\)`, a Qty" (:message bad))
        (:message bad))))

;; --- inside collections and data ----------------------------------------------

(def ^:private csigs
  '{prices   {:params [(Vec Cents)] :ret (Vec Cents)}
    first-qty {:params [(Vec Qty)] :ret Qty}
    priced   {:params [Cents] :ret Result}
    add-price {:params [(Vec Cents) Qty] :ret (Vec Cents)}
    by-sku   {:params [(Map Keyword Cents) Keyword] :ret Cents}})

(def ^:private data '[(data Result (Priced Cents) (Counted Qty) (Nothing))])

(defn- cmsg [forms]
  (try (brand/check! forms csigs brands data) nil
       (catch Throwable t (.getMessage t))))

(deftest an-element-keeps-its-collection-s-brand
  (let [m (cmsg '[(defn first-qty [ps] (first ps))])]
    (is (nil? m) "a Vec Qty's first is a Qty"))
  (let [m (cmsg '[(defn by-sku [m k] (get m k))])]
    (is (nil? m)))
  (let [m (cmsg '[(defn first-qty [ps] (nth ps 0))
                  (defn prices [ps] [(first-qty ps)])])]
    (is (re-find #"`first-qty` argument 1 \(ps\) must be a \(Vec Qty\), but is `ps`, a \(Vec Cents\)" m) m)))

(deftest a-collection-of-one-brand-is-not-one-of-another
  (let [m (cmsg '[(defn first-qty [ps] 0)
                  (defn prices [ps] (first-qty ps))])]
    (is (re-find #"`first-qty` argument 1 \(ps\) must be a \(Vec Qty\), but is `ps`, a \(Vec Cents\)" m) m)))

(deftest adding-to-a-collection-checks-the-element
  (let [m (cmsg '[(defn add-price [ps q] (conj ps q))])]
    (is (re-find #"in `add-price`, an element of `ps` must be a Cents, but is `q`, a Qty" m) m))
  (let [m (cmsg '[(defn add-price [ps q] [q])])]
    (is (re-find #"the result of `add-price`, element 1 must be a Cents, but is `q`, a Qty" m) m)))

(deftest a-data-field-keeps-its-brand
  (is (nil? (cmsg '[(defn priced [c] [:Priced c])])))
  (let [m (cmsg '[(defn priced [c] [:Counted c])])]
    (is (re-find #"the result of `priced`, field 1 of :Counted must be a Qty, but is `c`, a Cents" m) m)))
