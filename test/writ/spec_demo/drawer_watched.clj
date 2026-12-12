(ns writ.spec-demo.drawer-watched
  "References that are not cells of their own.  `cash` has a watch, added
  as the namespace loads, that copies every new value into `spare`: so
  `bump`, which only swaps cash, changes spare too.  `till` is `cash`
  under another name, and `box` holds an atom inside its value.")

(def ^:private cash (atom 0))
(def ^:private spare (atom 0))

(add-watch cash ::copy (fn [_ _ _ n] (reset! spare n)))

(defn bump [o] (swap! cash inc) [:ok o])

(def ^:private plain (atom 0))
(def ^:private till plain)

(defn ring [o] (swap! till inc) [:ok o])

(def ^:private box (atom {:inner (atom 0)}))
