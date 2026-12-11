(ns writ.spec-demo.cloakroom
  "Taking a coat and tagging it.  A refusal's reason is looked up, so
  writ cannot tell its shape from the code.")

(defn- reason-for [tip]
  (if (zero? tip) :no-tip :negative-tip))

(defn take-coat [{:keys [coat tip]}]
  (if (pos? tip)
    [:hung {:coat coat :tip tip}]
    [:refused (reason-for tip)]))

(defn tag-coat [{:keys [coat tip]}]
  [:tagged {:ticket (str coat "-" tip) :coat coat :tip (inc tip)}])
