(ns writ.spec-demo.drawer-mirror
  "An atom of another namespace than a spec's target, which the target
  declares as a var under its own name: `poke!` updates it here, where no
  `vars` names it.")

(def cell (atom 100))

(defn poke! [n] (swap! cell + n))

(defn watch! [f] (add-watch cell ::w (fn [_ _ _ n] (f n))))

(defn guard! [] (set-validator! cell nat-int?))
