(ns writ.spec-demo.quint-mafia-spec
  "quint's examples/games/mafia_werewolf/play_mafia.qnt, three players: quint's step is
  `any` of mafia_kills, vote and hang_someone while both sides have someone alive, else
  `init` again; here each is an event, the restart drawing the roles as init does.
  correct_game_status and win_ratio hold in every reachable state (quint verify)."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.quint-mafia :as m]))

(spec writ.spec-demo.quint-mafia
  "Mafia and citizens kill and vote until one side is gone."
  {:in {:mafias (Or :mahtab :gabriela :max :mahtab-gabriela :mahtab-max :gabriela-max)}
   :out {}})

(graph
  init {:ready game}
  game {:mafia-kills game, :vote game, :hang game, :restart game})

(on game
  {:mafia-kills {:with {victim (fn [s] (set (map :name (filter #(= :citizen (:role %)) (m/alive s)))))}
                 :when (fn [s _] (and (m/playing? s) (= :night (:phase s))))
                 :by   (fn [s {:keys [victim]}] (m/mafia-kills s victim))}
   :vote        {:with {voter (fn [s] (set (map :name (m/alive s))))
                        target (fn [s] (set (map :name (m/alive s))))}
                 :when (fn [s {:keys [voter target]}]
                         (and (m/playing? s) (not= voter target) (= :day (:phase s))
                              (= :pending (:status s)) (not (get-in s [:players voter :voted]))))
                 :by   (fn [s {:keys [voter target]}] (m/vote s voter target))}
   :hang        {:when (fn [s] (and (m/playing? s) (m/can-hang? s)))
                 :by   (fn [s] (m/hang s))}
   :restart     {:with {mafias (set (keys m/mafia-sets))}
                 :when (fn [s _] (not (m/playing? s)))
                 :by   (fn [s {:keys [mafias]}] (m/start mafias))}})

(defn- dead? [s role] (every? #(or (not= role (:role %)) (= :dead (:status %))) (vals (:players s))))

(defn correct-status?
  "correct_game_status."
  [s]
  (and (or (not= [:done :citizen] (:status s)) (dead? s :mafia))
       (or (not= [:done :mafia] (:status s)) (dead? s :citizen))
       (or (not= :pending (:status s)) (not (or (dead? s :mafia) (dead? s :citizen))))))

(defn mafia-wins?
  "win_ratio: with two mafias, citizens never win."
  [s]
  (or (< (count (filter #(= :mafia (:role %)) (vals (:players s)))) 2)
      (not= [:done :citizen] (:status s))))

(invariant correct-game-status {game (fn [s] (correct-status? s))})
(invariant win-ratio {game (fn [s] (mafia-wins? s))})

(model-check {})
