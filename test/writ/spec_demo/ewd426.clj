(ns writ.spec-demo.ewd426
  "quint's examples/classic/distributed/ewd426 (Apache-2.0, Copyright 2022 Informal
  Systems; Mahtab Norouzi, Josef Widder), Dijkstra's self-stabilizing token rings (EWD
  426): ewd426.qnt's K-state machines at N = 5, K = 7, ewd426_3.qnt's three-state and
  ewd426_4.qnt's four-state ones at N = 5, nodes 0 (bottom) to N (top).  The state
  {:system [node-state ..]}; each machine a `has-token` and a `transition`.")

(def n 5)

(def nodes (set (range (inc n))))

(defn- init
  "quint's `init`: any states.  quint draws them with nondet; here they are the step's input."
  [{:keys [system]}]
  [:ready {:system system}])

(defn- init-4
  "ewd426_4's `init`: any states, the bottom one up and the top one down."
  [{:keys [system]}]
  [:ready {:system (-> system (assoc-in [0 :up] true) (assoc-in [n :up] false))}])

;; --- K states (ewd426.qnt), K = 7

(def k 7)

(defn token-k? [sys i]
  (if (= 0 i) (= (sys 0) (sys n)) (not= (sys i) (sys (dec i)))))

(defn transition-k [sys i]
  (cond (not (token-k? sys i)) (sys i)
        (= 0 i) (mod (inc (sys 0)) k)
        :else (sys (dec i))))

;; --- three states (ewd426_3.qnt)

(defn token-3? [sys i]
  (let [s (sys i)]
    (cond (= 0 i) (= (mod (inc s) 3) (sys 1))
          (= n i) (let [l (sys (dec n)) r (sys 0)] (and (= l r) (not= (mod (inc l) 3) s)))
          :else (let [l (sys (dec i)) r (sys (inc i))]
                  (or (= (mod (inc s) 3) l) (= (mod (inc s) 3) r))))))

(defn transition-3
  "ewd426_3's state_transition, with its choice made as the .qnt makes it."
  [sys i]
  (let [s (sys i)]
    (cond (not (token-3? sys i)) s
          (= 0 i) (mod (+ s 2) 3)
          (= n i) (mod (inc (sys (dec n))) 3)
          :else (let [l (sys (dec i)) r (sys (inc i))]
                  (cond (= (mod (inc s) 3) l) (if (= (mod (inc s) 3) r) r l)
                        (= (mod (inc s) 3) r) r
                        :else s)))))

;; --- four states (ewd426_4.qnt), each {:x bool :up bool}

(defn token-4? [sys i]
  (let [s (sys i)]
    (cond (= 0 i) (let [r (sys 1)] (and (= (:x s) (:x r)) (not (:up r))))
          (= n i) (not= (:x s) (:x (sys (dec n))))
          :else (let [l (sys (dec i)) r (sys (inc i))]
                  (or (not= (:x s) (:x l))
                      (and (= (:x s) (:x r)) (:up s) (not (:up r))))))))

(defn transition-4 [sys i]
  (let [s (sys i)]
    (cond (not (token-4? sys i)) s
          (or (= 0 i) (= n i)) (update s :x not)
          (not= (:x s) (:x (sys (dec i)))) {:x (not (:x s)) :up true}
          :else {:x (:x s) :up false})))

(defn tokens
  "quint's count_tokens, by token? of a machine."
  [token? sys]
  (count (filter #(token? sys %) (range (inc n)))))
