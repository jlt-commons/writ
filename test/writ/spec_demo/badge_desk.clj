(ns writ.spec-demo.badge-desk
  "Handing a guest their badge, once the badge spec has found it.")

(defn hand-over [{:keys [name number]}]
  [:handed {:label (str name " #" number)}])
