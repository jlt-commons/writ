(ns writ.spec-demo.door-spec
  "States named by a data type's constructors: Opened and Shut are the
  doors built with them, with no refinement written."
  (:require [writ.spec :refer [spec data ann law graph]]))

(spec {:test false})

(data Door (Opened Nat) (Shut Nat))

(ann open-door [Shut -> Opened])
(ann close-door [Opened -> Shut])

(graph door {:start [Shut [:Shut 0]]})

(law opening-counts
  (forall [d Shut] (= (inc (second d)) (second (open-door d)))))

(law closing-keeps-the-count
  (forall [d Opened] (= (second d) (second (close-door d)))))
