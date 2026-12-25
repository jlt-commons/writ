(ns writ.spec-demo.measured-bounce
  "Walk i to n from either side, a step at a time: below n it climbs,
  above n it falls.  No one linear measure of n and i decreases at both
  calls; the distance to n, (- n i) below and (- i n) above, does.")

(defn bounce [n i]
  (cond
    (< i n) (bounce n (inc i))
    (> i n) (bounce n (dec i))
    :else i))
