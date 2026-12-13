(ns writ.spec-demo.bin-search
  "quint's BinSearch.qnt (Apache-2.0, Copyright 2022 Informal Systems) at BinSearch10:
  the actions of the search over 16-bit integers.")

(def input-seq [1 2 3 4 5 6 8 9 10 33])
(def input-key 7)
(def int-width 16)

(def ^:private max-uint (bit-shift-left 1 int-width))
(def ^:private max-int (dec (bit-shift-left 1 (dec int-width))))
(def ^:private min-int (- (bit-shift-left 1 (dec int-width))))

(defn add
  "quint's add: addition over fixed-width integers, wrapping round."
  [i j]
  (let [res (+ i j)]
    (if (<= min-int res max-int)
      res
      (let [wrapped (mod res max-uint)]
        (if (<= wrapped max-int) wrapped (- (- max-uint wrapped)))))))

(defn iterating? [{:keys [terminated low high]}] (and (not terminated) (<= low high)))

(defn loop-iteration
  "quint's LoopIteration, its three branches by the middle value."
  [{:keys [low high steps] :as s}]
  (let [mid (add low (quot (add high (- low)) 2))
        mid-val (nth input-seq mid)
        s (assoc s :steps (inc steps))]
    (cond (< mid-val input-key) (assoc s :low (add mid 1))
          (> mid-val input-key) (assoc s :high (add mid -1))
          :else (assoc s :ret mid :terminated true))))

(defn exiting? [{:keys [terminated low high]}] (and (not terminated) (> low high)))

(defn loop-exit [{:keys [low] :as s}] (assoc s :terminated true :ret (- (inc low))))
