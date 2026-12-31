(ns writ.prove.rewrite.lazy
  "Lazy seqs no one has read yet.  filter, keep, take and drop test an
  element once it is asked for, so what a test chooses stays inside the
  seq, as [:sq [:elems [:if c a b]]] (writ.prove.rewrite.rules), until a
  fn that reads the seq opens it, or the test is known to return."
  (:require [writ.prove.rewrite.known :refer [int-term? seq-makers]]
            [writ.prove.term :refer [head]]))

(defn- counted-freely?
  "Does counting collection term c run nothing that may throw: is it a
  variable, a seq of elements the term names, or a map, a range or a
  repeat of such?"
  [ctx c]
  (letfn [(elems? [e] (case (head e)
                        nil true
                        :enil true
                        :econs (elems? (nth e 2))
                        :eapp (and (elems? (nth e 1)) (elems? (nth e 2)))
                        :elems (counted-freely? ctx (second e))
                        false))]
    (case (head c)
      nil (symbol? c)
      :nil true
      :sq (elems? (second c))
      :call (let [[_ g & gs] c]
              (case g
                map (every? #(counted-freely? ctx %) (rest gs))
                (range repeat) (every? #(int-term? ctx %) (if (= 'repeat g) (take 1 gs) gs))
                false))
      false)))

(defn count-of-map
  "(count (map f c ...)): c's count, and of more collections the least.
  map stops at the end of the shortest, so of more than one each must be
  counted freely: the end of a longer one is never reached."
  [ctx colls]
  (when (or (= 1 (count colls)) (every? #(counted-freely? ctx %) colls))
    (reduce (fn [acc c] [:call 'min acc [:call 'count c]])
            [:call 'count (first colls)] (rest colls))))

(def ^:private returns-check
  "writ.prove.returns/returns?, which reads normal forms and so requires
  this namespace: found when first called."
  (delay (requiring-resolve 'writ.prove.returns/returns?)))

(defn seq-maker?
  "Is term v always a seq, never nil, and is making it all that is
  evaluated where it stands: a call that makes one, or an if of two such
  whose test returns?  A test that may throw is a lazy seq's own, run only
  when the seq is read, and it stays inside (rules/pattern-rules)."
  [ctx v]
  (case (head v)
    :sq true
    :call (and (contains? seq-makers (second v))
               (not (contains? '#{hash-map array-map hash-set assoc} (second v))))
    :if (and (seq-maker? ctx (nth v 2)) (seq-maker? ctx (nth v 3))
             (@returns-check ctx #{} (nth v 1)))
    false))

(def ^:private lazy-fns
  "clojure.core fns that give a lazy seq of what they are given last,
  reading it only as they are read."
  '#{filter map keep take drop mapcat})

(defn over-unread-if
  "A lazy fn's call over the elements of an if, as the elements of an if
  of two calls: the test waits for the outer seq to be read too, and so
  does a test that throws."
  [x]
  (when (and (= :call (head x)) (contains? lazy-fns (second x)))
    (let [args (vec (drop 2 x))
          unread? #(and (= :sq (head %)) (= :elems (head (second %)))
                        (contains? #{:if :bottom} (head (second (second %)))))
          i (first (keep-indexed (fn [i a] (when (unread? a) i)) args))]
      (when i
        (let [[k c a b] (second (second (nth args i)))
              with (fn [v] (into [:call (second x)] (assoc args i [:sq [:elems v]])))]
          [:sq [:elems (if (= :bottom k) [:bottom] [:if c (with a) (with b)])]])))))
