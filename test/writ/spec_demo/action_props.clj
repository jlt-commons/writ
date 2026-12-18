(ns writ.spec-demo.action-props
  "quint's testFixture/apalache/actionProperties.qnt (Apache-2.0, Copyright 2022 Informal
  Systems), the examples of Hillel Wayne's \"Action Properties\": the actions of its
  modules, each a guard and an effect an `on` reads, and the relations its action
  properties read.  An action of quint's, A(s, s'), is a guard of s and an effect, so as
  a relation of a step's two states it is the guard and s' the effect's value.")

;; --- intro --------------------------------------------------------------------------------

(defn below-3? [{:keys [x]}] (< x 3))
(defn inc-x [s] (update s :x inc))
(defn reset-x [s] (assoc s :x 0))

;; --- conditional ----------------------------------------------------------------------------

(defn machine-enabled? [{:keys [disabled x]}] (and (not disabled) (< x 3)))
(defn machine [{:keys [x] :as s}] (assoc s :x (inc x) :y x))
(defn world [{:keys [x] :as s}] (assoc s :x 5 :y x))
(defn toggle [s] (update s :disabled not))
(defn inv? [{:keys [x]}] (<= x 3))
(defn machine? [s t] (and (machine-enabled? s) (= t (machine s))))
(defn world? [s t] (= t (world s)))

;; --- credits ----------------------------------------------------------------------------------

(def users ["a" "b" "c"])
(def credits [1 2])

(defn can-offer? [{:keys [owner]} src dst c] (and (= src (get owner c)) (not= src dst)))
(defn offer
  "quint's offers, a set that starts empty, is absent until the first offer."
  [s src dst c]
  (update s :offers (fnil conj #{}) [src dst c]))
(defn can-accept? [{:keys [owner offers]} src dst c]
  (and (= src (get owner c)) (contains? offers [src dst c])))
(defn can-accept-unguarded? [{:keys [offers]} src dst c] (contains? offers [src dst c]))
(defn accept [s src dst c] (-> s (update :offers disj [src dst c]) (assoc-in [:owner c] dst)))

(defn accepted?
  "quint's Accept(src, dst, credit) as a relation of a step's two states."
  [s t src dst c]
  (and (can-accept? s src dst c) (= t (accept s src dst c))))

(defn valid-change?
  "quint's ValidChange(c): a change of credit c's owner is an Accept of it."
  [s t c]
  (let [co (get-in s [:owner c]) nco (get-in t [:owner c])]
    (or (= co nco) (accepted? s t co nco c))))

;; --- serverStatus -------------------------------------------------------------------------------

(defn next-status [{:keys [status] :as s}]
  (assoc s :status (case status :offline :booting :booting :online :online :offline)))

;; --- transitions ----------------------------------------------------------------------------------

(def transitions #{[:a :b] [:a :c] [:b :d] [:c :a] [:c :b]})

(defn takes? [{:keys [state]} t] (= state (first t)))
(defn take-transition [s t] (assoc s :state (second t)))
(defn at-d? [{:keys [state]}] (= :d state))

(defn ab-or-ac [x t]
  (cond (and (= t [:a :b]) (< x 3)) (inc x)
        (and (= t [:a :c]) (> x -3)) (dec x)
        :else x))

;; --- concurrentTransitions ------------------------------------------------------------------------

(def machines [:m1 :m2 :m3])

(defn all-d? [{:keys [machines]}] (every? #(= :d %) (vals machines)))
(defn machine-takes? [s m t] (= (get-in s [:machines m]) (first t)))
(defn move-machine [s m to] (assoc-in s [:machines m] to))

(defn machines-transition? [s t]
  (every? (fn [m] (let [a (get-in s [:machines m]) b (get-in t [:machines m])]
                    (or (= a b) (contains? transitions [a b]))))
          machines))

;; --- lock, nonNull ---------------------------------------------------------------------------------

;; quint's None, as :none: a state writ's search starts from is a value of :in, and nil
;; is no type writ generates values of

(def threads ["t1" "t2"])

(defn free? [{:keys [lock]}] (= :none lock))
(defn acquire [s t] (assoc s :lock t))
(defn release [s] (assoc s :lock :none))

(defn counting? [{:keys [value]}] (or (= :none value) (< value 3)))
(defn count-up [{:keys [value] :as s}] (assoc s :value (if (= :none value) 0 (inc value))))
(defn at-3? [{:keys [value]}] (= 3 value))

;; --- appendOnlyLog ----------------------------------------------------------------------------------

;; the log, [] at first, is absent until the first entry: a state writ's search starts
;; from is a value of :in, and [] is no type writ generates values of
(defn log-of [s] (vec (:log s)))
(defn log-short? [s] (< (count (log-of s)) 3))
(defn append-entry [s] (assoc s :log (conj (log-of s) (count (log-of s)))))
(defn log-extends? [s t] (let [l (log-of s) l' (log-of t)]
                       (and (<= (count l) (count l')) (= (subvec l' 0 (count l)) l))))

;; --- stickyFlag ----------------------------------------------------------------------------------------

(defn n-below-3? [{:keys [n]}] (< n 3))
(defn flag-step [{:keys [n flag] :as s}] (assoc s :n (inc n) :flag (boolean (or flag (= 1 n)))))

;; --- clientQueue ---------------------------------------------------------------------------------------

;; a queue, quint's [1, 2], as the messages left in it, 2: what a message holds is read by
;; no action, and a literal list is no type writ generates values of
(def clients ["c1" "c2"])

(defn queue-empty? [s c] (zero? (get-in s [:queue c])))
(defn client-step [{:keys [curr] :as s} c]
  (if (queue-empty? s curr)
    (assoc s :curr c)
    (update-in s [:queue curr] dec)))

(defn impatient-step [{:keys [curr] :as s} c]
  (-> s (update-in [:queue curr] #(max 0 (dec %))) (assoc :curr c)))

;; --- notes -----------------------------------------------------------------------------------------------

(defn notes-machine [s] (assoc s :x (mod (inc (:x s)) 3) :safe true))
(defn notes-world [{:keys [x]}] {:x x :safe false})
(defn notes-world? [s t] (= t (notes-world s)))
(defn notes-machine? [s t] (= t (notes-machine s)))
;; Machine over quint's vars, x and safe: a state is a map that may hold other keys, and a
;; NaN under one is not = to itself, so t = Machine(s) compares the vars alone
(defn notes-machine-vars? [s t]
  (let [u (notes-machine s)] (and (= (:x t) (:x u)) (= (:safe t) (:safe u)))))
