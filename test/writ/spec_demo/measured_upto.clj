(ns writ.spec-demo.measured-upto
  "Counts i up to n, stopping when they meet.")

(defn upto [n i]
  (if (not= i n)
    (inc (upto n (inc i)))
    0))
