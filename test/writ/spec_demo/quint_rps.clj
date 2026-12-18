(ns writ.spec-demo.quint-rps
  "quint's examples/games/rock_paper_scissors/play_rock_paper_scissors.qnt (Apache-2.0,
  Copyright 2024 Informal Systems), instance PLAYER1 = \"Mahtab\", PLAYER2 = \"Gabriela\".
  quint's sum types are keywords, and Winner(str) is [:winner name].  The state is {:p1
  move :p2 move :status status}.")

(def moves #{:rock :paper :scissors})

(defn- init
  "quint's `init`: both players at Init, the game Started."
  [_]
  [:ready {:p1 :init :p2 :init :status :started}])

(defn beats?
  "beats(m1, m2)."
  [m1 m2]
  (or (and (= :rock m1) (= :scissors m2))
      (and (= :paper m1) (= :rock m2))
      (and (= :scissors m1) (= :paper m2))))

(defn decide-moves
  "decide_moves: both moves drawn, the game Pending."
  [_ m1 m2]
  {:p1 m1 :p2 m2 :status :pending})

(defn find-winner
  "find_winner, the moves unchanged."
  [s]
  (assoc s :status (cond (beats? (:p1 s) (:p2 s)) [:winner "Mahtab"]
                         (beats? (:p2 s) (:p1 s)) [:winner "Gabriela"]
                         :else :draw)))

(defn reset
  "step's last branch: back to Init and Started."
  [_]
  {:p1 :init :p2 :init :status :started})
