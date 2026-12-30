(ns writ.spec-demo.kernel-model-edges
  "Fns and constants at the edges of what the kernel's model reads: recursive callees
  that take fns, shadow and swap them, and constants whose order is not a literal's.")

;; the fn parameter shadowed by a local in the recursive call
(defn shadowed-f [f n acc]
  (if (pos? n) (let [f inc] (shadowed-f f (dec n) (f acc))) (f acc)))

;; the two fn parameters swapped on each call
(defn swapping [f g n x] (if (pos? n) (swapping g f (dec n) (f x)) x))

;; the fn wrapped on each call
(defn wrapping [f n x] (if (pos? n) (wrapping (fn [y] (f (f y))) (dec n) x) (f x)))

;; called back into itself
(defn nested [f n] (if (pos? n) (f (nested f (dec n))) 0))

(declare odd-with)
(defn even-with [f n] (if (pos? n) (odd-with f (dec n)) (f n)))
(defn odd-with [g n] (if (pos? n) (even-with g (dec n)) (g (- n 1))))

(def by-name (sorted-map :b 2 :c 3))
(def descending (sorted-map-by > 1 :a 2 :b))
(def names (sorted-set :b :c))
(def entry (first {:a 1}))
(def holding-sorted [1 {:in (sorted-map 1 2)}])
(def plain-map {:b 2 :c 3})
(def small-hash (hash-map :z 1 :y 2 :x 3))

;; builders: the keys put back in another order, a key the type does not name
(defn reorder [r] (assoc (dissoc r :a) :a (min (:a r) (:b r))))
(defn widen [r] (assoc r :extra true))
(defn clamp [n] (mod n 5))
