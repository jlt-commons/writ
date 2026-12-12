(ns writ.spec-demo.tictactoe
  "quint's evaluator/fixtures/tictactoe.qnt (Apache-2.0, Copyright 2022
  Informal Systems; Gabriela Moreira, after Elliot Swart's pragmatic formal
  modeling), as plain fns of the state {:board {[row col] square} :next
  player}: player X plays the best move, O any empty square.  A square is
  :empty, :x or :o.")

(def coordinates (vec (for [r (range 1 4), c (range 1 4)] [r c])))

(def winning-patterns
  #{#{[1 1] [1 2] [1 3]} #{[2 1] [2 2] [2 3]} #{[3 1] [3 2] [3 3]}
    #{[1 1] [2 1] [3 1]} #{[1 2] [2 2] [3 2]} #{[1 3] [2 3] [3 3]}
    #{[1 1] [2 2] [3 3]} #{[3 1] [2 2] [1 3]}})

(def corners #{[1 1] [3 1] [1 3] [3 3]})

(defn- has? [s c p] (= p (get-in s [:board c])))
(defn- empty-at? [s c] (= :empty (get-in s [:board c])))

(defn won? [s p] (boolean (some (fn [pat] (every? #(has? s % p) pat)) winning-patterns)))
(defn- board-empty? [s] (every? #(empty-at? s %) coordinates))
(defn- board-full? [s] (not-any? #(empty-at? s %) coordinates))
(defn game-over? [s] (or (won? s :x) (won? s :o) (board-full? s)))

(defn- count-of [s pat f] (count (filter f pat)))
(defn- can-win-with? [s pat] (and (= 2 (count-of s pat #(has? s % :x))) (= 1 (count-of s pat #(empty-at? s %)))))
(defn- can-block-with? [s pat] (and (= 2 (count-of s pat #(has? s % :o))) (= 1 (count-of s pat #(empty-at? s %)))))
(defn- can-setup-with? [s pat] (and (= 1 (count-of s pat #(has? s % :x))) (= 2 (count-of s pat #(empty-at? s %)))))

(defn- empties-of [s pats] (set (for [pat pats, c pat :when (empty-at? s c)] c)))

(defn x-moves
  "The squares X may take, quint's MoveX: a corner on an empty board, else
  a win, else a block, else the centre, else a set-up, else any empty
  square.  Win, Block and SetupWin pick a pattern and then an empty square
  of it; the squares they may take are the empty squares of the patterns."
  [s]
  (let [ps #(filter (partial % s) winning-patterns)]
    (cond (board-empty? s) corners
          (seq (ps can-win-with?)) (empties-of s (ps can-win-with?))
          (seq (ps can-block-with?)) (empties-of s (ps can-block-with?))
          (empty-at? s [2 2]) #{[2 2]}
          (seq (ps can-setup-with?)) (empties-of s (ps can-setup-with?))
          :else (set (filter #(empty-at? s %) coordinates)))))

(defn empty-squares [s] (set (filter #(empty-at? s %) coordinates)))

(defn move [s p c] (-> s (assoc-in [:board c] p) (assoc :next (if (= p :x) :o :x))))
