(ns writ.spec-demo.quint-secret-santa
  "quint's examples/games/secret-santa/secret_santa.qnt (Apache-2.0, Copyright 2023
  Informal Systems; Gabriela Moreira), instance quint_team_secret_santa: five participants.
  The state is {:recipient {santa recipient} :bowl #{name} :last-draw :ok or [:self name]
  :memory {name #{santa}}}, LastDraw's Self(str) a tagged vector."
  (:require [clojure.set :as set]))

(def participants #{"Gabriela" "Igor" "Jure" "Shon" "Thomas"})

(defn- init
  "quint's `init`: no Santas, every name in the bowl."
  [_]
  [:ready {:recipient {} :bowl #{"Gabriela" "Igor" "Jure" "Shon" "Thomas"} :last-draw :ok :memory {}}])

(defn restart
  "`init` again, as step_with_reset takes it."
  [_]
  {:recipient {} :bowl #{"Gabriela" "Igor" "Jure" "Shon" "Thomas"} :last-draw :ok :memory {}})

(defn- santas [s] (set (keys (:recipient s))))

(defn waiting
  "participants.exclude(santas): who has not drawn yet."
  [s]
  (set/difference participants (santas s)))

(defn draw-recipient
  "draw_recipient(santa), the paper drawn being recipient."
  [s santa recipient]
  (-> s
      (assoc-in [:recipient santa] recipient)
      (update :bowl disj recipient)
      (assoc :last-draw (if (= santa recipient) [:self santa] :ok))))

(defn redraw
  "redraw(participant) with memorize(participant): a new paper drawn before the old one goes
  back, and Gabriela remembers who had drawn by then."
  [s participant new-recipient]
  (-> s
      (update :bowl #(conj (disj % new-recipient) participant))
      (assoc-in [:recipient participant] new-recipient)
      (assoc :last-draw :ok)
      (assoc-in [:memory participant] (santas s))))
