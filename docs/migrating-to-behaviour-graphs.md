# Migrating to the behaviour-graph forms

writ's spec forms are one model now (see
[the design](superpowers/specs/2026-12-10-behaviour-graph-dsl.md)). Four
forms are gone, and each fails with a message that points here:

| Retired | Now |
|---|---|
| `(graph g {rules})` | `(graph {rules})`, `:never` and `:before` as `never` and `before` |
| `(machine m {...})` | `(graph {:step f ...} state {event state} ...)`, a graph of values |
| `(invariant g :state [v] pred)` | `(at State (fn [v] pred))` |
| `(flow f [params] chain ...)` | `(calls f [params] chain ...)` |
| `(ann f sig {:when .. :else .. :cases .. :changes .. :by .. :tested ..})` | `(ann f sig)` with `when`, `changes`, `by`, and `:tested` in the graph |

Nothing checks less than it did. Each new form registers what the old one
did and the same checks run on it: the laws keep their names and their
propositions, a graph of values is still run on every state and event,
and a chain is read off the fn's source as before.

## The script

```
jolt bin/migrate_behaviour.clj path/to/x_spec.clj ...
```

rewrites each file in place and prints `migrated path` for each one it
changed. Text outside the forms it rewrites is left as it was. A spec still
in the oldest form, `(graph g {:states .. :edges ..})`, goes through
`bin/migrate_graph.clj` first. The `writ.spec :refer` vector follows the
forms used.

It leaves two things to you, each kept as it was under a `;;
TODO(migrate):` line, which the script prints too: an `invariant` whose
state keyword names no type the file declares (a state of a type from a
spec it `:uses`, or of a compound type such as `:list-nat`), for which
you write the `at` with the state's type; and an ann with two `:cases`
into one target, which a guard per target cannot say apart (no spec in
the repo has one).

A behaviour spec, one whose `spec` gives `:in` or `:out`, has nothing to
migrate: its `(graph step {...})` is already the new form, and the script
leaves it alone.

## A graph of types

The graph whose states are types and whose steps are the anns is as it
was. Only the form that holds its rules changed: it opens with the rules
map, and `:never` and `:before` are patterns.

```clojure
;; before
(graph signal
  {:start  [Green [:Green 0]]
   :never  [[Red Yellow]]
   :before [[Yellow Red]]})

;; after
(graph {:name signal :start [Green [:Green 0]]})
(never Red Yellow)
(before Yellow Red)
```

`:name` names the graph in its laws (`signal:yellow:tick`), so proofs,
hints and baselines that cite them still apply. A graph named for its
target's last part, the default, needs no `:name`: `(graph light {})` in
the spec of `my.light` is `(graph {})`. The other keys are unchanged:
`:start`, `:final`, `:tested`, `:witnesses`, `:actors`, `:model`, `:runs`
and `:depth`. A graph of types has no rows; its edges are the anns.

## An ann's step options

What an ann's options said of its step is said by step forms of their
own, the same `when` and `changes` a behaviour spec has, and `by`:

```clojure
;; before
(ann withdraw [Open Nat -> Open]
  {:when (fn [a amt] (<= amt (second a)))})
(ann pay-in [Open User Nat -> Open] {:by #{:clerk :owner}})
(ann award [Fresh Pos -> Active] {:changes [:points]})
(ann withdraw [Open Nat -> (Or Open Overdrawn)]
  {:cases [{:when covered?, :changes [:balance], :to Open}
           {:when short?, :changes [:status :fee], :to Overdrawn}]})
(ann stop [Green Nat -> Red] {:when (fn [l n] (pos? n)) :else Yellow})
(ann keep-if [All 'small? -> Small] {:tested "why"})

;; after
(ann withdraw [Open Nat -> Open])
(when withdraw (fn [a amt] (<= amt (second a))))
(ann pay-in [Open User Nat -> Open])
(by pay-in #{:clerk :owner})
(ann award [Fresh Pos -> Active])
(changes award [:points])
(ann withdraw [Open Nat -> (Or Open Overdrawn)])
(when withdraw {Open covered?, Overdrawn short?})
(changes withdraw {Open [:balance], Overdrawn [:status :fee]})
(ann stop [Green Nat -> Red])
(when [Green stop] (fn [l n] (pos? n)) :else Yellow)  ; stop has another ann
(ann keep-if [All 'small? -> Small])
(graph {:tested {[All keep-if] "why"}})
```

A form names the step by its fn, which is every ann of it that is a
step, or by `[State fn]` when the fn has more than one ann; the script
does the latter wherever the file has more than one ann of the fn. A
map of the step's targets to guards is a step of cases, in the order the
map gives them, so `#1` and `#2` keep their meaning. `:tested` on an ann
is `:tested {[State f] "why"}` in the graph, which the script adds to
the graph form, or writes one. The edges these make are the ones the
options made, so every law keeps its name and proposition: the repo's
demo and trial specs give the same laws, word for word, before and after.


`(never A B)` says no path leads from `A` to `B`, and `(before A B)` that
every path from `:start` to `B` passes `A`: the rules `:never [[A B]]` and
`:before [[A B]]` were. In a spec without `:in` or `:out` these two are
the patterns there are, over two types or two values; the others
(`always`, `once`, `after`, `leads-to`, scopes) range over the runs of a
behaviour graph.

## Invariants

```clojure
;; before
(invariant gauge :hot [g] (even? (second g)))

;; after
(at Hot (fn [g] (even? (second g))))
```

The state is named by its type, not its keyword. The predicate may also
name a one-line spec fn of one argument. It is the same obligation: every
step that may land in the state carries it, a `[State value]` start must
hold it, and every step out of the state may assume it.

## Machines

A machine is a graph whose states are values and whose single step is one
fn. Its rows are the table, one per state, and the first row's state is the
start:

```clojure
;; before
(machine screens
  {:step next-screen
   :start [:Logo]
   :transitions {[:Logo]  {[:Timeout] [:Title]}
                 [:Title] {[:Confirm] [:Gameplay], [:Configure] [:Options]}
                 ...}
   :final  [[:Title]]
   :never  [[[:Title] [:Logo]]]
   :before [[[:Gameplay] [:Ending]]]})

;; after
(graph {:name screens :step next-screen :final [[:Title]]}
  [:Logo]  {[:Timeout] [:Title]}
  [:Title] {[:Confirm] [:Gameplay], [:Configure] [:Options]}
  ...)
(never [:Title] [:Logo])
(before [:Gameplay] [:Ending])
```

It is checked as the machine was: the step fn is run on every state and
every event, and each answer must be the row's, or the same state where the
row lists nothing; every state must be reachable from the start, and a
`:final` state from each. `:states` and `:events` still list the values
when the step fn's ann doesn't give them. A start with no transitions has
an empty row, `[:Idle] {}`. `:name` names the graph in the report (`graph
`screens`: 42 transitions checked`); it is the step fn otherwise. A spec may
have a graph of types and graphs of values side by side; a `never` or
`before` of two values goes to each graph of values that has both states.

`(spec/mermaid 'my.spec {:graph 'screens})` draws it, as `{:machine
'screens}` did.

## Flows

`calls` says which fns a fn calls; with the fn's parameters and chains
after them it says what they are given, which is what `flow` said:

```clojure
;; before
(flow handle [req]
  [req normalize respond :result])

;; after
(calls handle [req]
  [req normalize respond :result])
```

The chains mean what they did, and are checked the same way. Between the
steps of a behaviour graph you need neither: the data chain checks what
each step is handed (see the README's "The data chain and frames"). A
chain is still the way to say how data moves inside one fn, a step
included.
