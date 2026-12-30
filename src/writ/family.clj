(ns writ.family
  "Law families and declared failures: one spec form that stands for the
  whole contract a kind of operation must meet.

    (lawful cmp :order)                ; reflexive, antisymmetric, transitive
    (lawful same? :equivalence)        ; reflexive, symmetric, transitive
    (lawful merge :monoid)             ; associative, with an identity
    (lawful norm :idempotent)          ; doing it twice is doing it once
    (lawful [get put] :lens)           ; get-put, put-get, put-put
    (inverse decode encode)            ; (decode (encode x)) is x
    (fails f :Tag (fn [a b] cond))     ; f returns :Tag exactly when cond

  The families are the ones Effect states for its Equivalence, Order,
  Combiner/Reducer and Optic modules, and the round trip its Schema
  tests ask of a codec.  The types come from the fns' `ann`s, so a family
  names only the fns and its kind; the laws it makes are ordinary laws,
  tested, proved and judged against stand-ins like any other."
  (:require [clojure.string :as str]))

(defn- fail! [& msg]
  (throw (ex-info (str "Writ: " (apply str msg)) {:writ/error true})))

(def kinds
  "kind -> how many fns it relates."
  {:order 1 :equivalence 1 :semigroup 1 :monoid 1 :idempotent 1 :lens 2})

(defn- sig-of [anns where f]
  (or (get anns f)
      (fail! where " needs (ann " f " [...]) before it, to know the types its laws range over")))

(defn empty-of
  "The empty value of a collection or string type, the identity a monoid
  on it almost always has; nil when the type has none writ can name."
  [t]
  (cond
    (= 'String t) ""
    (and (seq? t) (= 'Map (first t))) {}
    (and (seq? t) (= 'Vec (first t))) []
    (and (seq? t) (= 'List (first t))) []
    (and (seq? t) (= 'Set (first t))) #{}
    :else nil))

(defn- law [nm prop] {:name (symbol nm) :kind :law :prop prop})

(def ^:private same
  "How a law compares the values two calls build: writ.spec/same, = with a NaN the same as a
  NaN, so a law over a Double!, an Any! or an open record (whose other keys may hold a NaN)
  holds of a value that is the same as itself (writ-c7d.123)."
  'writ.spec/same)

(defn- binary! [where f {:keys [params]}]
  (when-not (and (= 2 (count params)) (= (first params) (second params)))
    (fail! where " needs `" f "` to take two arguments of one type, had " (pr-str params))))

(defn- order-laws [{:keys [where f sig t base]}]
  (binary! where f sig)
  [(law (str base "reflexive") `(~'forall [~'a ~t] (~'= 0 (~f ~'a ~'a))))
   (law (str base "antisymmetric")
        `(~'forall [~'a ~t, ~'b ~t] (~'= (~'compare (~f ~'a ~'b) 0) (~'compare 0 (~f ~'b ~'a)))))
   (law (str base "transitive")
        `(~'forall [~'a ~t, ~'b ~t, ~'c ~t]
          (~'=> (~'and (~'<= (~f ~'a ~'b) 0) (~'<= (~f ~'b ~'c) 0)) (~'<= (~f ~'a ~'c) 0))))])

(defn- equivalence-laws [{:keys [where f sig t base]}]
  (binary! where f sig)
  [(law (str base "reflexive") `(~'forall [~'a ~t] (~'boolean (~f ~'a ~'a))))
   (law (str base "symmetric")
        `(~'forall [~'a ~t, ~'b ~t] (~'= (~'boolean (~f ~'a ~'b)) (~'boolean (~f ~'b ~'a)))))
   (law (str base "transitive")
        `(~'forall [~'a ~t, ~'b ~t, ~'c ~t]
          (~'=> (~'and (~f ~'a ~'b) (~f ~'b ~'c)) (~'boolean (~f ~'a ~'c)))))])

(defn- combiner-laws [{:keys [where f sig t base kind opts]}]
  (binary! where f sig)
  (let [e (if (contains? opts :identity) (:identity opts) (empty-of t))]
    (when (and (= :monoid kind) (nil? e) (not (contains? opts :identity)))
      (fail! where ": :monoid needs {:identity e}: writ names the identity only for "
             "collections and strings (the empty one), and " (pr-str t) " is not one"))
    (cond-> [(law (str base "associative")
                  `(~'forall [~'a ~t, ~'b ~t, ~'c ~t]
                    (~same (~f (~f ~'a ~'b) ~'c) (~f ~'a (~f ~'b ~'c)))))]
      (= :monoid kind)
      (into [(law (str base "left-identity") `(~'forall [~'a ~t] (~same ~'a (~f ~e ~'a))))
             (law (str base "right-identity") `(~'forall [~'a ~t] (~same ~'a (~f ~'a ~e))))])
      (:commutative opts)
      (conj (law (str base "commutative")
                 `(~'forall [~'a ~t, ~'b ~t] (~same (~f ~'a ~'b) (~f ~'b ~'a))))))))

(defn- idempotent-laws [{:keys [where f sig t base]}]
  (when-not (= 1 (count (:params sig)))
    (fail! where " needs `" f "` to take one argument, had " (pr-str (:params sig))))
  [(law (subs base 0 (dec (count base)))
        `(~'forall [~'x ~t] (~same (~f (~f ~'x)) (~f ~'x))))])

(defn- lens-laws [{:keys [where f g sig t base anns]}]
  (let [gs (sig-of anns where g)
        s t
        a (:ret sig)]
    (when-not (and (= 1 (count (:params sig))) (= [s a] (:params gs)) (= s (:ret gs)))
      (fail! where " needs `" f "` of [S -> A] and `" g "` of [S A -> S], had "
             (pr-str sig) " and " (pr-str gs)))
    [(law (str base "get-put") `(~'forall [~'s ~s] (~same ~'s (~g ~'s (~f ~'s)))))
     (law (str base "put-get") `(~'forall [~'s ~s, ~'v ~a] (~same ~'v (~f (~g ~'s ~'v)))))
     (law (str base "put-put")
          `(~'forall [~'s ~s, ~'v ~a, ~'w ~a] (~same (~g (~g ~'s ~'v) ~'w) (~g ~'s ~'w))))]))

(def ^:private family-laws
  {:order order-laws :equivalence equivalence-laws :semigroup combiner-laws
   :monoid combiner-laws :idempotent idempotent-laws :lens lens-laws})

(defn- lawful-shape!
  "Check a lawful form's kind, fn count and options."
  [where fs kind opts]
  (when-not (contains? kinds kind)
    (fail! where ": unknown kind " kind "; it is one of " (pr-str (sort (keys kinds)))))
  (when-not (= (kinds kind) (count fs))
    (fail! where ": " kind " relates " (kinds kind) " fn(s), had " (count fs)))
  (when-let [bad (seq (remove #{:identity :commutative} (keys opts)))]
    (fail! where " has unknown options " (pr-str bad) "; it takes :identity and :commutative")))

(defn lawful-laws
  "The laws of family `kind` for fns `fs` (a symbol or a vector of them),
  from their signatures `anns`, as [{:name :prop}]."
  [anns fs kind opts]
  (let [fs (if (vector? fs) fs [fs])
        where (str "`lawful " (if (= 1 (count fs)) (first fs) fs) " " kind "`")]
    (lawful-shape! where fs kind opts)
    (let [[f g] fs
          sig (sig-of anns where f)]
      ((family-laws kind) {:where where :f f :g g :sig sig :t (first (:params sig))
                           :base (str (name kind) ":" (str/join ":" fs) ":")
                           :kind kind :opts opts :anns anns}))))

(defn inverse-laws
  "(decode (encode x)) is x for every x encode takes; with {:both true}
  also (encode (decode y)) is y for every y decode takes.  {:on T} narrows
  the x the first law ranges over."
  [anns decode encode opts]
  (let [where (str "`inverse " decode " " encode "`")
        es (sig-of anns where encode)
        ds (sig-of anns where decode)]
    (when-let [bad (seq (remove #{:on :both} (keys opts)))]
      (fail! where " has unknown options " (pr-str bad) "; it takes :on and :both"))
    (when-not (and (= 1 (count (:params es))) (= 1 (count (:params ds))))
      (fail! where " needs fns of one argument, had " (pr-str es) " and " (pr-str ds)))
    (let [base (str "inverse:" decode ":" encode)]
      (cond-> [(law base `(~'forall [~'x ~(get opts :on (first (:params es)))]
                           (~same ~'x (~decode (~encode ~'x)))))]
        (:both opts)
        (conj (law (str base ":back") `(~'forall [~'y ~(first (:params ds))]
                                         (~same ~'y (~encode (~decode ~'y))))))))))

(def tag-of
  "How a returned value's failure tag is read: the keyword itself, the
  head of a tagged vector ([:Insufficient] or [:Error ...]), or a map's
  :error."
  '(fn [r] (cond (keyword? r) r
                 (vector? r) (first r)
                 (map? r) (:error r))))

(defn- pred-call
  "pred (fn [p ...] body) applied to the law's variables xs, as a let."
  [[_ ps body] xs]
  (if (= ps xs) body (list 'let (vec (interleave ps xs)) body)))

(defn- ctors-of
  "The constructor keywords of the `data` form named t, or nil."
  [data-forms t]
  (some (fn [[_ nm & more]]
          (when (= t nm)
            (set (for [c (if (vector? (first more)) (rest more) more)]
                   (keyword (name (if (seq? c) (first c) c)))))))
        data-forms))

(defn fails-laws
  "The laws of (fails f tag pred), given the failures declared for f
  before it, `earlier` [{:tag :pred}]: f returns tag exactly when pred
  holds and no earlier failure's does, and some input makes it.  When f's
  return type is a declared `data` type the tag is its constructor, read
  as the head of the value, and must be one of the type's."
  [anns data-forms f tag pred earlier]
  (let [where (str "`fails " f " " tag "`")
        sig (sig-of anns where f)
        n (count (:params sig))
        ctors (ctors-of data-forms (:ret sig))]
    (when-not (keyword? tag)
      (fail! where ": the failure is named by a keyword, the tag f returns, had " (pr-str tag)))
    (when (and ctors (not (contains? ctors tag)))
      (fail! where ": `" f "` returns " (:ret sig) ", which has no constructor " tag
             "; its constructors are " (str/join ", " (sort ctors))))
    (when-not (and (seq? pred) (= 'fn (first pred)) (= 3 (count pred)) (vector? (second pred))
                   (= n (count (second pred))) (every? symbol? (second pred)))
      (fail! where " takes (fn [" (str/join " " (repeat n "x")) "] condition) over `" f "`'s "
             n " argument(s), had " (pr-str pred)))
    (when (some #(= tag (:tag %)) earlier)
      (fail! where ": `" f "` already declares " tag))
    (let [xs (second pred)
          binders (vec (interleave xs (:params sig)))
          call `(~f ~@xs)
          tagged (cond ctors `(~'= ~tag (~'first ~call))
                       (= 'Keyword (:ret sig)) `(~'= ~tag ~call)
                       :else `(~'= ~tag (~tag-of ~call)))
          cond* (let [mine (pred-call pred xs)
                      before (map #(list 'not (pred-call (:pred %) xs)) earlier)]
                  (if (seq before) `(~'and ~@before ~mine) `(~'boolean ~mine)))
          base (str f ":fails:" (name tag))]
      [(law base `(~'forall ~binders (~'= ~tagged ~cond*)))
       (law (str base ":reachable") `(~'exists ~binders ~tagged))])))
