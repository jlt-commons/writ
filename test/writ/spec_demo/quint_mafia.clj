(ns writ.spec-demo.quint-mafia
  "quint's examples/games/mafia_werewolf/play_mafia.qnt (Apache-2.0, Copyright 2024
  Informal Systems; Mahtab Norouzi), instance play_mafia: three players.  quint's sum types
  are keywords, Done(Role) is [:done role].  The state is {:players {name {:name :role
  :status :voted}} :votes {name n} :phase :status}.")

(def players #{"mahtab" "gabriela" "max"})

(def mafia-sets
  "PLAYERS.setOfMaps(Set(Mafia, Citizen)).filter(m => m.values() == roles), each map by
  the players it makes mafia, by a name of its own: every game has both roles."
  {:mahtab #{"mahtab"} :gabriela #{"gabriela"} :max #{"max"}
   :mahtab-gabriela #{"mahtab" "gabriela"} :mahtab-max #{"mahtab" "max"} :gabriela-max #{"gabriela" "max"}})

(defn start
  "quint's `init`, the players named by mafias the mafia."
  [mafias]
  {:players (into {} (for [p ["mahtab" "gabriela" "max"]]
                       [p {:name p :role (if (contains? (get mafia-sets mafias) p) :mafia :citizen)
                           :status :alive :voted false}]))
   :phase :night
   :status :pending
   :votes {"mahtab" 0 "gabriela" 0 "max" 0}})

(defn- init
  "quint's `init`: the roles drawn are the input."
  [{:keys [mafias]}]
  [:ready (start mafias)])

(defn alive [s] (filter #(= :alive (:status %)) (vals (:players s))))

(defn- has-alive? [s role] (boolean (some #(= role (:role %)) (alive s))))

(defn playing?
  "has_alive_mafia and has_alive_citizen."
  [s]
  (and (has-alive? s :mafia) (has-alive? s :citizen)))

(defn- all-voted? [s] (every? :voted (alive s)))

(defn- all-dead? [ps role] (every? #(or (not= role (:role %)) (= :dead (:status %))) (vals ps)))

(defn- update-status
  "update_status."
  [ps]
  (cond (all-dead? ps :mafia) [:done :citizen]
        (all-dead? ps :citizen) [:done :mafia]
        :else :pending))

(defn- most-voted
  "get_most_voted_players, once all have voted."
  [s]
  (if (all-voted? s)
    (let [mx (reduce max -1 (vals (:votes s)))]
      (set (filter #(= mx (get-in s [:votes %])) players)))
    #{}))

(defn mafia-kills
  "mafia_kills, of victim."
  [s victim]
  (let [ps (assoc-in (:players s) [victim :status] :dead)]
    (assoc s :players ps :status (update-status ps) :phase :day)))

(defn vote
  "vote: voter votes for target."
  [s voter target]
  (-> s
      (assoc-in [:players voter :voted] true)
      (update-in [:votes target] inc)
      (assoc :phase :day :status :pending)))

(defn- unvoted [ps] (into {} (for [[k p] ps] [k (assoc p :voted false)])))

(defn hang
  "hang_someone: execute_hanging when one player has the most votes, else votes_tied."
  [s]
  (let [m (most-voted s)
        zero {"mahtab" 0 "gabriela" 0 "max" 0}]
    (if (= 1 (count m))
      (let [ps (unvoted (assoc-in (:players s) [(first m) :status] :dead))]
        (assoc s :players ps :phase :night :votes zero :status (update-status ps)))
      (assoc s :players (unvoted (:players s)) :phase :night :votes zero :status :pending))))

(defn can-hang?
  "hang_someone's guards, with execute_hanging's: the one hanged is alive."
  [s]
  (and (= :day (:phase s)) (= :pending (:status s)) (all-voted? s)
       (let [m (most-voted s)]
         (or (not= 1 (count m)) (= :alive (get-in s [:players (first m) :status]))))))
