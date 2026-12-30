(ns writ.lean.clj-model.core-ops
  "Which clojure.core and clojure.string functions the Clojure model covers, and how a call of
  each translates (writ.lean.clj-model.translate reads these tables); the functions that only
  build functions; and those refused with a specific reason.")

;; ── The clojure.core models ─────────────────────────────────────────────────────────────
;; symbol → how its call translates:
;;   :fixed {arity kernel-name}     a model op taking the arguments
;;   :fold / :chain                 a left fold of a binary op (+, *, -) / pairwise comparison
;;   :args kernel-name              a model op taking all arguments as one chain (variadic)
;;   :hof {arity {:op k :fns {i n}}} a model op whose argument i is a function of n arguments
;;                                  (:fn0 i: its 0-arity answer is passed first, for reduce)
;;   :negate                        the answer negated (not=, not-any?, not-every?)
;;   :build / :conj / :range / …    translated by writ.lean.clj-model.translate (its op-call)

(def ^:private fixed1 (fn [k] {:fixed {1 k}}))

(def core-ops
  "clojure.core functions → how a call of each translates (see the table above)."
  (merge
   {'+ {:fold "CljM.add" :zero 0 :one "CljM.num"}
    '* {:fold "CljM.mul" :zero 1 :one "CljM.num"}
    '- {:fold "CljM.sub" :one "CljM.neg"}
    '= {:chain "CljM.eq"}
    'not= {:chain "CljM.eq" :negate true}
    '== {:chain "CljM.numEq"}
    '< {:chain "CljM.lt"} '<= {:chain "CljM.le"} '> {:chain "CljM.gt"} '>= {:chain "CljM.ge"}
    'compare {:fixed {2 "CljM.compare"}}
    'mod {:fixed {2 "CljM.mod"}} 'rem {:fixed {2 "CljM.rem"}} 'quot {:fixed {2 "CljM.quot"}}
    'get {:fixed {2 "CljM.get" 3 "CljM.get3"}}
    'contains? {:fixed {2 "CljM.containsQ"}}
    'assoc {:assoc true} 'dissoc {:dissoc true}
    ;; G2: sequences, maps, strings
    'cons {:fixed {2 "CljM.cons"}} 'nth {:fixed {2 "CljM.nth" 3 "CljM.nth3"}}
    'take {:fixed {2 "CljM.take"}} 'drop {:fixed {2 "CljM.drop"}}
    'get-in {:fixed {2 "CljM.getIn" 3 "CljM.getIn3"}} 'assoc-in {:fixed {3 "CljM.assocIn"}}
    'select-keys {:fixed {2 "CljM.selectKeys"}} 'find {:fixed {2 "CljM.findV"}}
    'zipmap {:fixed {2 "CljM.zipmap"}} 'repeat {:fixed {1 "CljM.repeat" 2 "CljM.repeatN"}}
    'subs {:fixed {2 "CljM.subs" 3 "CljM.subs3"}} 'keyword {:fixed {1 "CljM.keyword" 2 "CljM.keyword2"}}
    'merge {:args "CljM.merge"} 'concat {:args "CljM.concat"} 'str {:args "CljM.str"}
    'max {:args "CljM.max"} 'min {:args "CljM.min"} 'hash-set {:args "CljM.hashSet"}
    'list {:build "vlist"} 'vector {:build "vvec"} 'hash-map {:hash-map true}
    'conj {:conj true} 'disj {:disj true} 'range {:range true} 'into {:into true}
    ;; higher-order
    'map {:hof {2 {:op "CljM.map" :fns {0 1}} 3 {:op "CljM.map2" :fns {0 2}}}}
    'mapv {:hof {2 {:op "CljM.mapv" :fns {0 1}}}}
    'filter {:hof {2 {:op "CljM.filter" :fns {0 1}}}}
    'filterv {:hof {2 {:op "CljM.filterv" :fns {0 1}}}}
    'remove {:hof {2 {:op "CljM.remove" :fns {0 1}}}}
    'keep {:hof {2 {:op "CljM.keep" :fns {0 1}}}}
    'mapcat {:hof {2 {:op "CljM.mapcat" :fns {0 1}}}}
    'reduce {:hof {2 {:op "CljM.reduce" :fns {0 2} :fn0 0} 3 {:op "CljM.reduce3" :fns {0 2}}}}
    'some {:hof {2 {:op "CljM.some" :fns {0 1}}}}
    'every? {:hof {2 {:op "CljM.every" :fns {0 1}}}}
    'not-any? {:hof {2 {:op "CljM.some" :fns {0 1}}} :negate true}
    'not-every? {:hof {2 {:op "CljM.every" :fns {0 1}}} :negate true}
    'group-by {:hof {2 {:op "CljM.groupBy" :fns {0 1}}}}
    'sort-by {:hof {2 {:op "CljM.sortBy" :fns {0 1}}}}
    'update-vals {:hof {2 {:op "CljM.updateVals" :fns {1 1}}}}
    'merge-with {:hof {1 {:op "CljM.mergeWith0" :fns {0 2}}
                       2 {:op "CljM.mergeWith1" :fns {0 2}}
                       3 {:op "CljM.mergeWith2" :fns {0 2}}}}
    'update {:update true} 'update-in {:update-in true}}
   (update-vals
    '{nil? "CljM.nilQ" some? "CljM.someQ" not "CljM.not" identity "CljM.identity" inc "CljM.inc"
      dec "CljM.dec" abs "CljM.abs" zero? "CljM.zeroQ" pos? "CljM.posQ" neg? "CljM.negQ" count "CljM.count"
      string? "CljM.stringQ" keyword? "CljM.keywordQ" number? "CljM.numberQ"
      int? "CljM.intQ" integer? "CljM.integerQ" nat-int? "CljM.natIntQ" pos-int? "CljM.posIntQ" neg-int? "CljM.negIntQ"
      map? "CljM.mapQ" vector? "CljM.vectorQ"
      seq "CljM.seq" first "CljM.first" rest "CljM.rest" next "CljM.next" second "CljM.second"
      last "CljM.last" butlast "CljM.butlast" peek "CljM.peek" pop "CljM.pop"
      empty? "CljM.emptyQ" vec "CljM.vec" set "CljM.set" reverse "CljM.reverse"
      keys "CljM.keys" vals "CljM.vals" frequencies "CljM.frequencies" distinct "CljM.distinct"
      sort "CljM.sort" name "CljM.name" seq? "CljM.seqQ" seqable? "CljM.seqableQ" list? "CljM.listQ" set? "CljM.setQ"
      coll? "CljM.collQ" sequential? "CljM.sequentialQ" boolean? "CljM.booleanQ"
      symbol? "CljM.symbolQ" char? "CljM.charQ" true? "CljM.trueQ" false? "CljM.falseQ"
      boolean "CljM.boolean" even? "CljM.evenQ" odd? "CljM.oddQ"
      key "CljM.key" val "CljM.val" map-entry? "CljM.mapEntryQ" empty "CljM.empty"
      record? "CljM.recordQ"}
    fixed1)))

(def string-ops
  "clojure.string functions → their models (as core-ops)."
  {'join {:fixed {1 "CljM.join" 2 "CljM.join2"}} 'blank? (fixed1 "CljM.blankQ")
   'trim (fixed1 "CljM.trim")
   'upper-case (fixed1 "CljM.upperCase") 'lower-case (fixed1 "CljM.lowerCase")
   'starts-with? {:fixed {2 "CljM.startsWithQ"}} 'ends-with? {:fixed {2 "CljM.endsWithQ"}}
   'includes? {:fixed {2 "CljM.includesQ"}}})

(def fn-makers
  "clojure.core functions that build functions: modelled in function position only."
  '#{partial comp complement constantly juxt})

(def classified
  "clojure.core functions refused with a specific reason."
  (merge (zipmap '[println print prn pr printf newline flush spit slurp tap> print-str
                   println-str prn-str pr-str with-out-str rand rand-int rand-nth shuffle
                   gensym random-uuid] (repeat :side-effect))
         (zipmap '[atom swap! reset! swap-vals! reset-vals! volatile! vswap! vreset! deref
                   ref ref-set alter commute agent send] (repeat :mutable-state))
         (zipmap '[eval load-string read-string load-file] (repeat :eval))
         (zipmap '[re-find re-matches re-pattern re-seq re-matcher re-groups] (repeat :regex))
         (zipmap '[iterate cycle repeatedly] (repeat :lazy-infinite))
         (zipmap '[apply run! transduce sequence eduction reduce-kv keep-indexed
                   map-indexed partition-by sort-by-key trampoline] (repeat :higher-order))))

