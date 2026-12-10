(ns writ.spec-demo.light-arms
  "go has an arm for a light no ann lets in.")

(defn go [l]
  (case (first l)
    :Red [:Green (second l)]
    :Amber l
    l))
