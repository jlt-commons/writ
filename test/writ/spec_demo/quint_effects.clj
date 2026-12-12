(ns writ.spec-demo.quint-effects
  "Quint's effect test cases (quint/test/effects, Copyright 2022 Informal Systems,
  Apache-2.0) as Clojure: each Quint definition is a fn here over the state vars x, y and
  channel, an operator `x' = e` a reset! of x and a read of x a deref.  The comment beside
  each fn is the Quint definition it translates.  writ.quint-effects-conformance-test reads
  their effects.")

(def N 3)                ; const N: int
(def S #{1 2 3})         ; const S: Set[int]
(def my-op inc)          ; const MyOp: int => int
(def x (atom 0))         ; var x: int
(def y (atom false))     ; var y: bool
(def channel (atom 0))   ; var channel: int

;; --- inferrer.test.ts ---------------------------------------------------------------------

(defn assign-x [p] (reset! x p))                     ; def a(p) = x' = p
(defn and-x [p] (and p @x))                          ; def a(p) = and(p, x)
(defn and-consts [p] (and p 1 2))                    ; def b(p) = and(p, 1, 2)
(defn fold-x [p] (reduce + p [@x]))                  ; def a(p) = foldl(x, p, iadd)
(defn fold-x-local [p] (let [my-add +] (reduce my-add p [@x])))
                                                     ; def a(p) = def my_add = iadd { foldl(x, p, my_add) }
(defn let-in [] (let [m @x] m))                      ; val b = val m = x { m }
(defn constants [] (+ N 1))                          ; val b = N + 1
(defn op-constant [] (my-op @x))                     ; val b = MyOp(x)
(defn underscore [] (map (fn [_] 1) S))              ; val b = N.map(_ => 1)
(defn apply-g [g p] (g p))                           ; def a(g, p) = g(p)
(defn apply-g-twice [g p] (+ (g p) (g (not p))))     ; def a(g, p) = g(p) + g(not(p))
(defn nested-defs [p]                                ; pure def a(p) = and { val b = p + 1 p + b > 0, ... }
  (and (let [b (+ p 1)] (> (+ p b) 0))
       (let [c (+ p 2)] (> (+ p c) 0))
       (> p 0)))
(defn min-by [s f i]                                 ; pure def MinBy(__set, __f, __i) = __set.fold(...)
  (reduce (fn [m e] (if (< (f m) (f e)) m e)) i s))
(defn cool-action [b]                                ; #1091: any { all { b, channel' = channel },
  (cond b (reset! channel @channel)                  ;              all { not(b), channel' = channel } }
        (not b) (reset! channel @channel)))
(defn foo-1356 [s g] (let [r (if true s (g s))] (g r))) ; #1356
(defn map-assign [] (map (fn [p] (reset! x p)) S))   ; def a = S.map(p => x' = p)
(defn f-id [p] p)                                    ; pure def f(p) = p
(defn returns-op [] (fn [_] f-id))                   ; pure def myOp = (_) => f
(defn match-update []                                ; val foo = match Some(1) { | Some(n) => x' = n | None => true }
  (let [r [:some 1]]
    (case (first r) :some (reset! x (second r)) :none true)))
(defn inc-x [] (swap! x inc))                        ; action A = x' = x + 1
(defn dec-x [] (swap! x dec))                        ; action B = x' = x - 1
(defn not-pos [] (not (pos? @x)))                    ; val b = not(x > 0)
(defn pick [] (if (pos? @x) (inc-x) (dec-x)))        ; action d = if (x > 0) A else B
(defn inc-or-true [] (if (pos? @x) (inc-x) true))    ; action a = if (x > 0) A else true

;; --- modeChecker.test.ts --------------------------------------------------------------------

(defn plus-x [p] (+ @x p))                           ; action a(p) = x + p
(defn ident [p] p)                                   ; def a(p) = p
(defn not-y [] (not @y))                             ; pure def f(p) = not(y)
(defn x-plus-1 [] (+ @x 1))                          ; pure val v = x + 1
(defn nested-read [] (let [m (+ @x 1)] m))           ; pure val a = { val m = x + 1 { m } }
(defn poly [p] (if (not (> p 1)) p (+ p 1)))         ; pure def a(p) = if (not(p > 1)) p else p + 1
(defn map-f [p f] (map f #{p}))                      ; pure def c(p, f) = Set(p).map(f)
(defn nested-param [p] (letfn [(m [_q] (+ p 1))] (m 1))) ; pure def f(p) = { pure def m(q) = p + 1 { m(1) } }
(defn tuples-in [s]                                  ; pure def foo(s) = tuples(s, s).forall(((a,b)) => (a + b).in(s))
  (every? (fn [[a b]] (contains? s (+ a b))) (for [a s b s] [a b])))
(defn guarded-assign [] (and (pos? @x) (reset! x 1))) ; action a = x > 0 and x' = 1
(defn either-assign [] (or (reset! x 1) (reset! x 2))) ; action b = x' = 1 or x' = 2
(defn negated-assign [] (not (reset! x 1)))          ; action a = not(x' = 1)
(defn exists-assign []                               ; action a = Set(1, 2).exists(i => x' = i)
  (some (fn [i] (reset! x i)) [1 2]))
(defn set-of-action [] (= 1 (count #{(assign-x 1)}))) ; action a = Set(A).size() == 1
(defn my-not [b] (not b))                            ; pure def myNot(b) = not(b)
(defn not-of-action [] (my-not (assign-x 1)))        ; action b = myNot(A)
(defn and-in-any [b]                                 ; action c(boolean) = any { boolean and x' = x,
  (or (and b (reset! x @x)) (and (not b) (reset! x @x)))) ;                         not(boolean) and x' = x }
(defn my-exists [s p] (some (fn [i] (p i)) s))       ; pure def myExists(S, p) = S.exists(i => p(i))
(defn my-forall [s p] (every? (fn [i] (p i)) s))     ; pure def myForall(S, p) = S.forall(i => p(i))

;; --- MultipleUpdatesChecker.test.ts ----------------------------------------------------------

(defn assign-xy [a b] (reset! x a) (reset! y b))     ; Update['x', 'y']
(defn assign-xyy [a b]                               ; Update['x', 'y', 'y']
  (reset! x a) (reset! y b) (swap! y not))
(defn assign-xxx [] (swap! x inc) (swap! x inc) (swap! x inc)) ; Update['z', 'z', 'z']
(defn inc-x-twice [] (inc-x) (inc-x))                ; one update, called twice
