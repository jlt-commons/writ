(ns writ.spec-demo.bakery
  "quint's examples/classic/distributed/Bakery/bakery.qnt (Apache-2.0, Copyright 2022
  Informal Systems; Josef Widder), Lamport's bakery algorithm with non-atomic writes, at
  N = 2, DOMAIN = 0..1, MAX_VALUE = 1, ENFORCE_DOMAIN = true.  A process's local state is
  {:id :max :pc [outer j inner]}; the state {:system {i local} :flag {i n} :num {i n} :op {i
  output}}, an output :nop, :critical, :leave, [:write-number x] or [:write-choosing x].")

(def n 2)

(def processes (set (range 1 (inc n))))

(def domain #{0 1})

(defn- next-instr
  "quint's next_instr."
  [[outer j inner]]
  (case outer
    :l11 [:l12-compute-max 1 :none]
    :l12-compute-max (if (< j n) [outer (inc j) inner] [:l13-write-num 1 :none])
    :l13-write-num [:l14-wait 1 :l2]
    :l14-wait (cond (= :l2 inner) [outer j :l3]
                    (< j n) [outer (inc j) :l2]
                    :else [:l15-enter-critical 1 :none])
    :l15-enter-critical [:l15-cs 1 :none]
    :l15-cs [:l16 1 :none]
    :l16 [:l17-non-critical 1 :none]
    :l17-non-critical [:l11 1 :none]))

(defn- less [[a1 a2] [c1 c2]] (or (< a1 c1) (and (= a1 c1) (< a2 c2))))

(defn- bakery
  "quint's bakery: process s's step, reading choosing and number, as {:post :out}."
  [s choosing number]
  (let [[outer j inner] (:pc s)
        nxt (assoc s :pc (next-instr (:pc s)))]
    (case outer
      :l11 {:post (assoc nxt :max 0) :out [:write-choosing 1]}
      :l12-compute-max (let [m (max (:max s) (number j))]
                         {:post (assoc nxt :max m) :out (if (< j n) :nop [:write-number (inc m)])})
      :l13-write-num {:post nxt :out [:write-choosing 0]}
      :l14-wait (case inner
                  :l2 (if (not= 0 (choosing j)) {:post s :out :nop} {:post nxt :out :nop})
                  :l3 (if (and (not= 0 (number j)) (less [(number j) j] [(number (:id s)) (:id s)]))
                        {:post s :out :nop}
                        {:post nxt :out :nop})
                  {:post s :out :nop})
      :l15-enter-critical {:post nxt :out :critical}
      :l15-cs {:post nxt :out :leave}
      :l16 {:post nxt :out [:write-number 0]}
      :l17-non-critical {:post nxt :out :nop})))

(defn- init
  "quint's `init`, written out for the two processes: the kernel models no map computed by
  for or zipmap over a range (writ-c7d.43), which bakery-wide's init still is."
  [_]
  [:ready {:system {1 {:id 1 :max 0 :pc [:l11 1 :none]} 2 {:id 2 :max 0 :pc [:l11 1 :none]}}
           :flag {1 0 2 0}
           :num {1 0 2 0}
           :op {1 :nop 2 :nop}}])

(defn- writing [s i] (let [o (get-in s [:op i])] (when (vector? o) o)))

(defn can-step?
  "quint's process_step(i) enabled, its write ending (done) or writing the dirty value.  A
  step that writes nothing draws neither: it is taken with done and dirty 0 alone."
  [s i done dirty]
  (if-let [[kind x] (writing s i)]
    (or (= :write-choosing kind)
        (contains? domain (if done x dirty)))
    (and done (= 0 dirty)
         (contains? domain (:max (:post (bakery (get-in s [:system i]) (:flag s) (:num s))))))))

(defn take-step [s i done dirty]
  (if-let [[kind x :as o] (writing s i)]
    (-> s
        (assoc-in [(if (= :write-choosing kind) :flag :num) i] (if done x dirty))
        (assoc-in [:op i] (if done :nop o)))
    (let [{:keys [post out]} (bakery (get-in s [:system i]) (:flag s) (:num s))]
      (-> s (assoc-in [:op i] out) (assoc-in [:system i] post)))))
