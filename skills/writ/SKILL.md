---
name: writ
description: >-
  Use when writing a writ spec -- the problem statement as a behaviour
  spec (a header with :in/:out and a graph of steps whose outcomes lead
  to other steps, checked against the code's own routing) and checkable
  laws about what code means and how it calls (writ.spec:
  spec/graph/outcomes/refine/brand/question/ann/loop-spec/recommends/data/law/lawful/inverse/fails/rejects/assume/calls/
  at/never/before/plan/elicit/obligations/attest) -- or its proof namespace
  (proof-of/lemma/hint/decreases-via), or the plain Clojure implementation it
  constrains, or when reading a writ.spec report or any
  "Writ:" error (purity, termination, ordering, arity, types, tagged data,
  failing, unproved, vacuous, gapped or inconclusive laws, behaviour
  graph outcomes and routing, graph rules, call graph mismatches, kernel
  checks). Also for the annotated writ.defn surface (w/defn, ^:many,
  w/match, w/law, w/proof).
---

# writ

writ checks plain Clojure against a spec of what the code is for. A spec
namespace is the problem statement in checkable form: a behaviour spec's
graph of steps and outcomes, signatures for the public fns, and laws
about what their results mean. The implementation never mentions writ. `(writ.spec/check 'my.spec)` runs Bend's static rules over
the implementation's source using those types, runs the laws, and then
checks that the laws actually pin the code down. It returns a report that
names what is wrong. writ runs on jolt; writ.spec uses test.check.

## Who owns what

- The spec (`spec`, `ann`, `data`, `law`) is the contract. A person or an
  agent may write it; once written, it is the contract. Do not weaken a
  law, loosen an `ann`, lower a `:require`, or delete any of them to get a
  check to pass. If the spec looks wrong, say so and ask. Do not answer or
  downgrade a blocking `question` yourself. `(spec/attest record 'my.spec)`
  compares a recorded check with the spec now and names every way it got
  weaker.
  A spec may hold itself to a record, `(spec my.ns {:baseline "path"})`:
  the check then fails on any weakening. Never write a new record to get
  a check through; that is the owner's call.
- The implementation is yours. Change it until `check` reports `:ok`.
- If you are asked to write the spec, write the intent: see
  [What a spec should say](#what-a-spec-should-say).
- A report that fails is the next thing to fix. Read the whole message: it
  names the rule or law, the input, and the values.

## Writing a spec, in order

A program of steps gets a behaviour spec: a header and a graph. A fn
whose meaning is a property of its result (a sort, a codec) gets an
`ann` and laws, as in [A spec of laws](#a-spec-of-laws). Most specs have
both: the graph for the program, laws for what its steps compute.

1. The header: `(spec my.ns "doc" {:in {...} :out {...}})`, what the
   program takes and the outcomes a run ends in. Add `{:require :proved}`
   to ask for proof. See [Behaviour specs](#behaviour-specs).
2. The graph: one line per step, `step {outcome next, ...}`, each
   outcome to the next step or to an outcome in `:out`. The first step
   is the entry. Write it before any law.
3. Laws for what each step must compute, over the step fns. An `ann`
   for each public fn that is neither a step nor the fn that routes the
   graph; a public fn with no `ann` fails the check, so a helper the plan
   doesn't name should be private (`defn-`). Record anything the problem
   statement leaves open as `(question id "...")`; add `{:blocking
   true}` when the next piece of work depends on the answer. Never
   invent the answer.
4. Ask what the problem statement leaves to chance (see
   [What to ask](#what-to-ask)). When a person asked for the feature,
   show them the header and graph and have them confirm it before
   writing code. (`(spec/plan 'my.spec)` prints signatures, laws and
   the older graph forms, but not yet a behaviour graph.)
5. Run the check now, before any code: with the target not written yet,
   `check` checks the spec alone. The behaviour graph must be sound
   (every step reached, every step able to reach an outcome in `:out`,
   every outcome in `:out` reached, no spec containing itself), each type
   must make values that fit it, each example must fit its fn's
   signature and `:requires`, each law must call the target, and each
   law that calls a fn on its own variables is run at that fn's
   examples, so ``law `x` contradicts the example (f 2) => 7`` shows a
   wrong law or a wrong example while both are cheap to fix. The report
   says `no implementation yet` and is never `:ok`.
6. Then the implementation: a fn per step returning `[outcome value]`,
   routed however suits the code. If a law holds but isn't proved, write
   a lemma or hint in the proof namespace (see
   [The proof namespace](#the-proof-namespace)); never weaken the law.

`machine`, `flow`, `invariant` and a `graph` named by a symbol with a map
of rules are retired: each fails pointing at
`docs/migrating-to-behaviour-graphs.md`, and `jolt
bin/migrate_behaviour.clj x_spec.clj` rewrites a spec. Their checks live
on in the graph of types or values of a spec without `:in`/`:out` (see
[The state graph](#the-state-graph)) and `calls` with chains (see
[Data paths](#data-paths)). For a program of steps, write a behaviour spec.

## Behaviour specs

The spec is the blueprint: it says what the program takes, the outcomes
it ends in, its steps, and which outcome of each step leads where. A
reader learns what the program does from the spec alone, and writ checks
the code does that. The spec does not shape the code: steps are ordinary
fns (private is fine), and the code routes between them however it
likes. writ reads each step's outcomes and the routing from the source.

### From header to a passing check

```clojure
(ns shop.tickets-spec
  (:require [writ.spec :refer [spec graph]]))

(spec shop.tickets
  "Sell a seat to whoever pays for it."
  {:in    {:seat Int, :paid Int}            ; the map the first step takes
   :out   {:booked  {:seat Int, :receipt Int} ; the outcomes a run ends in
           :refused Any}
   :entry sell})                            ; the fn that routes the graph

(graph
  reserve {:held pay, :taken :refused}      ; step {outcome next-step-or-:out-key}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})
```

```clojure
(ns shop.tickets)

(def ^:private taken #{1 2})

(defn- reserve [{:keys [seat paid]}]
  (if (contains? taken seat)
    [:taken {:seat seat}]
    [:held {:seat seat :paid paid}]))

(defn- pay [{:keys [seat paid]}]
  (if (>= paid 50)
    [:paid {:seat seat :receipt paid}]
    [:short {:seat seat :owed (- 50 paid)}]))

(defn- issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn sell [order]
  (let [[o v] (reserve order)]
    (case o
      :taken [:refused v]
      :held (let [[o2 p] (pay v)]
              (case o2
                :short [:refused p]
                :paid (let [[_ t] (issue p)] [:booked t]))))))
```

```
writ.spec: shop.tickets-spec against shop.tickets: ok
  5 of 8 laws proved (0 for every input, 5 on particular values); tested (the spec asks for no proof): tickets:reserve, tickets:pay, tickets:issue (each on at least 1000 inputs that met its hypothesis)
```

Then say what a step computes with ordinary laws, naming the step as the
code does, private or not:

```clojure
(law a-paid-seat-carries-what-was-paid
  (forall [o {:seat Int, :paid Int}]
    (let [[tag v] (pay o)]
      (=> (= :paid tag) (= (:receipt v) (:paid o))))))
```

### The rules

- **Header.** `:in` or `:out` makes a behaviour spec. `:in` is a map of
  keywords to types; `:out` maps each outcome to a shape (the shapes are
  not checked yet). `:entry`, `:depth`, and the usual `:require`,
  `:uses`, `:test`, `:baseline`.
- **Graph.** A step is a fn of the target (a multi-arity fn counts by
  its one-argument arity) or another behaviour spec named by its target
  namespace, whose outcomes are its `:out` keys (the edges must map
  exactly those; the outer spec checks only its own steps). A step, and
  the fn that routes the graph, need no `ann`. Static checks: every step
  is a fn, every edge goes to a step or an `:out` key, every `:out` key
  is reached, every step is reached from the first and can reach an
  `:out` key, no spec contains itself.
- **Outcomes, read from the code.** A step tags its result: `[:found
  v]`, `(vector :found v)`, or a `data` constructor named for the
  outcome (`[:NotFound]` for `:not-found`). The value after the tag goes
  along the edge. writ follows each return path (`if`, `cond`, `case`,
  `let`, `do`, `loop`, `try`, the target's own fns the step calls, locals
  to what they were bound to); every tag a path gives needs an edge, and
  every edge a path that gives it. A computed tag, or a value from a call
  writ does not read, falls back to the laws alone, with a note.
- **`outcomes`, for plain returns.** `(outcomes pay {:paid (fn [r]
  (contains? r :receipt)), :short (fn [r] (contains? r :owed))})`: the
  outcome is the one whose predicate holds, and the edge passes the
  result itself. Give exactly the step's outcomes. A predicate may be a
  spec fn of one expression.
- **States as outcomes.** An outcome may be a refinement or a `data`
  constructor, `(graph settle {Paid receipt, Due remind} ...)`: the
  result is in the outcome when it is of that type. A keyword beside
  states needs its own predicate in `outcomes`.
- **Routing.** writ finds a driver (the `:entry` fn, else `run`,
  `handle` or the target's last name, when it calls a step), or steps
  that call each other, or both, or nothing (the caller routes; nothing
  to check). It reads the routing code's paths, narrowing each step's
  result by the tests of its tag or predicates. Every transition must be
  an edge and every edge a transition; two fns sending one outcome to
  different places is an error; the driver's first call must be the
  first step. A test that doesn't decide the outcome (a driver's `(if
  (:receipt p) ...)` over a step read by predicates) becomes a law,
  `g:step#route`.
- **Loops.** A loop is read round with its bindings' values, so a loop
  over a list of steps, a state keyword with `case`, a state map with
  `cond`, or a queue of events is read state by state. It terminates if
  it descends, has a measure, or its states bound it: no path comes back
  to a state it was in within 32 rounds, and every `recur` is on a path.
  A loop that can come back to a state (retry the next seat) is a static
  error. `test/writ/spec_demo/ticket_*.clj` routes the same graph each
  of these ways.
- **Laws.** Per step `g:step` (every input that reaches it gives one of
  its outcomes) and per edge `g:step:o` (some input gives `o`); with
  `outcomes` also `g:step#cases` (no two predicates hold at once). `g` is
  the target's last name.
- **What reaches a step.** The first step ranges over `:in`; a step with
  an `ann` of one parameter over that type; any other over what reaches
  it, composed from `:in` path by path (the upstream step, its outcome
  test, its value; or the caller's code path and argument where steps
  call each other). These are ordinary laws: proved, tested, and
  kernel-checkable. A graph loop whose edges pass the input on unchanged
  adds `g:step:o#same` and composes over the paths that don't go round.
- **`:out` shapes.** Each edge to an outcome of the spec gets
  `g:step:o:out`: what it carries has that outcome's `:out` shape.
  Leave a shape `nil`, give `:out` as a vector `[:done :error]`, or
  leave `:out` out, and writ derives it: the outcomes the edges reach,
  each shape inferred from the steps' code, or `Any` where it can't
  tell (the plan says which).
- **Nested specs.** The outer spec reads a nested one through its
  interface, never its code: a step after it ranges over any value of
  the `:out` shape of the outcome leading there, refined by `ensures` on
  the nested step. Those laws rely on the nested spec's interface: the
  check runs its check, the report lists the laws resting on it
  ("relies on the interface of N ... n laws here rest on it"), and if
  it fails the outer check fails too ("... stands on nothing; fix it
  first"). Fix the inner spec first.
- **Loops that change their value.** A step on such a loop with a type
  to range over (the first step's `:in`, an `ann`, or a shape writ
  infers and the loop keeps) is its root: the steps after it range over
  any value of that type meeting the root's `at`, the loop invariant.
  `g:root#loop` (the loop keeps the type) and the root's `at` law (over
  `:in` and what comes round) make it an induction. State an invariant
  with `(at root pred)`; on the first step that is allowed when an edge
  leads back to it.
- **Walked runs.** A step composition can't reach (a loop that changes
  its value and has no root leads to it, more than 16 paths, or none
  from the first step) walks runs from `:in` through the real fns
  instead, each at most `:depth` steps (10000). Walked laws are only
  tested. A run cut off at `:depth` makes its law `:inconclusive`, which
  fails the check.
- **Steps at once.** `{:ok (all a b)}` starts a and b at once; `(join a
  b) {:ok next, :error :failed}` waits for them: `:ok` when each gives
  `:ok` (passing on `[va vb]`), else the first other outcome and that
  step's value. `(join [a b] {:ok [:ok :ok], :partial [:ok :error]})`
  names outcomes by combination (`_` any) and passes on the vector.
  `(any a b)` races them; the run goes on by the winner's own edges.
  Every branch must reach its join; a branch runs fns, not specs.
  Routing reads futures, pmap, pcalls/pvalues, core.async thread/go,
  `alts!!` races, futures delivering to one `let` promise derefed once
  after them, and sequential calls alike, checking what the code does
  with the results, in a driver or in the step whose edge forks (it must
  call every step it starts, then the next step with what the join
  passes on, or return `[o v]` tagged with the join's outcome). Laws
  after a join compose through each branch (kernel route); a pattern's
  law composes over every order the branches may run in (so it may be
  proved), and walks (tested only) where a branch loops or the orders
  pass 512.
- **The data chain.** A driver must pass each step the previous step's
  outcome value as it is (the first step the driver's input as it
  was), and return it tagged with an `:out` key; one that alters,
  drops part of or invents it is a static error naming the path. A
  driver may call a nested spec by the fn that runs it (that spec's
  driver, or its first step where its steps call each other). Every key
  a step reads of its input, and every key of a nested spec's `:in`,
  must be brought by something that reaches it (`:in`, or what an
  upstream edge passes on): a key no path brings is a static error. A
  key only some paths bring is taken to be optional. A join passes on
  `(Tuple ...)` of its steps' values, so `[[user orders]]` reads are
  checked; what comes from code writ can't read is not (the plan says
  so).
- **`passes`.** `(passes reserve {:held (fn [v] (assoc v :fee 5))})`
  lets a driver hand on `(f v)` along that edge, and only that: a law
  per driver path, `g:reserve:held#passes`. The next step's laws, the
  shapes, walks and writ.run all see `(f v)`. Not on an edge into a
  join, a nested step, or an edge a step routes itself.
- **Frames.** Each step's frame, per outcome, is read from its code:
  the keys it `assoc`s/`dissoc`s/`update`s, the paths it `assoc-in`s,
  and for a new map the keys it changes or leaves out of the input's
  inferred shape. The plan shows it. A `changes` cap the frame breaks is
  a static error naming the path; where writ can't read the frame
  (a `merge` of a computed map, a value from a call) the `changes` law
  alone checks it.
- **writ.run.** Code that would rather not route calls
  `(writ.run/run 'the.target resources input)`: it follows the graph
  (tagged outcomes, `outcomes` predicates, states, nested specs, loops,
  `all` in futures, `any` racing, joins combined as the spec says),
  returns `[outcome value]`, and stops with an error naming the step
  and result when an outcome has no edge. Steps stay one-argument fns;
  `resources` is bound to `writ.run/*resources*`. The routing check
  sees the call and reports the routing is the graph (nothing to
  check). Each run's trace, a `writ.trace` (below), rides on the
  result (`writ.run/trace-of`) and goes to `:record` or
  `writ.run/*record*`; `:digest f` maps the values kept (the meta says
  `:digested true`), `:digest :none` drops them, `:depth n` caps a run.
- **Traces.** One EDN format, `writ.trace`, ITF's shape: `{:writ/trace 1
  :meta {:source :kind :target :in :end :error ...} :vars [sym ...]
  :states [{:kind :step :step s :value x} {:kind :outcome :step s
  :outcome o :value v} {:kind :end :out o :value v} {:kind :par
  :branches [[state ...] ...]} ...] :loop nil-or-index}` (`:loop i`: a
  lasso, states i.. repeat forever; a state var is a symbol key named
  in `:vars`; `:nested` a nested spec's trace; `:own` a step's own
  value where `passes` changes it). writ.run's runs, a failing law's
  run (the law result's `:run`), a pattern the graph breaks, a leads-to
  loop, and `recorded` runs are all in it. `writ.trace/problems`
  validates, `read-traces` reads EDN, `show` prints `a :ok -> b :paid
  -> :booked`.
  `(writ.run/record-runs "runs.edn" #(...))` appends runs for
  `recorded`. Never make code use writ.run to satisfy writ.
- **Plan and diagram.** `(spec/plan 'my.spec)` shows a behaviour graph
  without running a law: the interface, each step's binding, edges and
  how its outcomes are read, the keys it reads and its frame per
  outcome, the laws each step gets with whether they
  compose from `:in` or walk runs and why, the routing and the routes
  left to laws, the loops and how each stops, and any static errors:

  ```
  validate-session  fn `validate-session`
    :authorized -> fetch-profile
    :unauthorized -> :error
    outcomes: the tags its code returns, :authorized and :unauthorized
    laws over what parse-request passes on, composed from :in (1 path), so they may be proved
      onboarding:validate-session             every result is in one of its outcomes, :authorized or :unauthorized
      onboarding:validate-session:authorized  some input gives :authorized
  ```

  `(spec/mermaid 'my.spec)` draws it as a `stateDiagram-v2`, a nested
  spec as a composite state.

### When to use `step`, `:step`, `outcomes`, `:entry` or `:depth`

- `step`: only when the code does a step under another name, or as a
  chain of fns: `(step hold reserve)`, `(step charge [price settle])`
  (charge is `(settle (price s))`). The step is then read, routed and
  proved as that call; a driver's `(settle (price x))` routes it. Don't
  map a step the target has a fn of that name for.
- `:step f` in the header, with `(step locked (fn [s] (= :locked (:phase
  s))))`: for code with one fn that moves the program's state and no fn
  per step. Each such step is a state; its outcomes are the states its
  edges lead to (one edge to `:out` is "in no state"; more take
  `outcomes`), and `g:step:at` says what reaches it is in it.
- `(spec/split 'my.spec)`: when a graph has grown past what a reader
  holds. It proposes single-entry parts as nested specs, with their text
  and the outer graph's; it writes nothing, and the code still has to
  move.

- `outcomes`: only when a step returns plain values (maps) and you
  can't or shouldn't tag them. Tagged returns are simpler: writ reads
  them from the code and needs nothing more. Don't add `outcomes` to a
  step that tags its results; the predicates replace the reading.
- `:entry`: when the routing fn is not named `run`, `handle` or the
  target's last name. Without it such a driver is not found, and with
  steps that don't call each other the graph counts as routed elsewhere,
  so nothing about the routing is checked.
- `:depth`: only for walked runs (the report's "its laws walk the graph"
  note). Lower it to make a spec with a loop that may not end fail fast
  as `:inconclusive`; raise it when a long but finite run is cut off.
  A check's `{:depth n}` wins over the spec's.

### Reading a behaviour report

Static errors come first, one per line, and no law runs until they are
fixed: the graph's own, then the steps' outcomes, then the routing, then
the data chain (frames against `changes`, keys read against what
arrives). Then
the laws, as in [Reading a report](#reading-a-report): step laws are
`:proved` or `:tested`, edge laws are `exists` and `:witnessed`, and a
cut-off walk is `:inconclusive`. With `{:kernel true}`, composed step
and route laws can be `:kernel-checked`; edge laws (`exists`) are not
attempted, and walked laws are not kernel-checked. Notes under the first line, never failures:

- `` step `s`: its outcomes are not read from its code (...) `` - a
  computed tag or an unread call; the laws test the outcomes. Tag the
  returns with literals if you want them read.
- `` step `s`: a loop leads to it, ..., so its laws walk the graph from
  :in and are only tested `` - a loop that changes its value and has no
  root; give a step on it an `ann` of one parameter (or tag the values
  so writ infers their shape) and it composes from there.
- `` relies on the interface of N, which N-spec checks: it passes ... ``
  - the laws listed hold only as the nested spec's check does.
- `` step `s`: ..., so it has no laws over what reaches it; an ann of its
  input gives it some `` - steps call each other and no path composes;
  `(ann s [T -> Any])` of one parameter gives the step laws over `T`.
- `` `f` takes a path whose route writ cannot check, ... `` - the path's
  tests read more than the step's result; route on the tag instead.

### Fixing behaviour failures

- ``step `s` can return :x, which has no edge: <path>`` - the code has an
  outcome the graph lacks. Fix the code if the outcome is a mistake;
  if the program really has it, the graph is the owner's to change: say
  so.
- ``step `s` maps :x, but no return path of its code gives it`` - the
  code never produces an outcome the graph promises. Add the path.
- ``step `s` returns no tagged value, as <path>: tag its returns ...`` -
  return `[:outcome value]`, or the spec gives `outcomes`.
- `` `f` sends s's :o to `t`, but the graph sends it to `u`: <path> `` -
  the routing takes an edge the graph lacks. Route `:o` to `u`.
- `` the graph sends s's :o to `u`, but no path of `f` does `` - a
  missing arm, usually a `case` without that outcome. Add it.
- `` s's :o goes to `t` in `f`, ..., and to `u` in `g`, ... `` - the
  driver and a step both route `:o`, differently. Route it in one place.
- `` `f` calls `t` first, but the graph starts at `s` `` - call the
  first step first.
- `` `f` passes `t` x, which alters the outcome value of ... `` /
  ``... which drops part of the outcome value of ...`` / `` `f` passes
  `t` x, which holds no step's result: it invents ... `` / `` `f` passes
  `s`, the first step, x, not its input as it was `` / `` `f` returns
  v, whose value is no step's outcome value `` / `` `f` returns v, which
  is tagged with no outcome in :out `` - pass along, and return, the
  value after the step's tag (`(let [[o v] (step x)] ...)`), tagged with
  an `:out` key; don't rebuild it. If the next step needs something
  else, the step before it should pass it on, or the graph needs a step
  that computes it.
- `` step `s` reads :k of its input, but nothing that reaches it brings
  :k: ... `` - an upstream step dropped `:k`, or `:in` lacks it. Pass it
  on in the step before (or add it to `:in`); if the read is a typo,
  fix the read.
- `` `N` takes :k, by its :in, but nothing that reaches it brings :k ``
  - what reaches nested spec `N` must carry its `:in` keys.
- `` `changes s` lets it change only ... when it gives :o, but its code
  changes :k: <path> `` - the step writes or drops a key outside its
  frame. Keep it (`(assoc in :new v)` instead of a new map); if the
  cap is wrong, it is the spec owner's to change.
- `` the graph sends s's :o to `t`, but `s` does not call it, and no fn
  of the target routes it `` - steps that call each other must make every
  edge themselves, or a driver must route the rest.
- `` `:entry f`: `ns` defines no fn `f` `` - name the routing fn.
- ``Writ: `recur` in `run` does not descend ...; its loop comes back to a
  state it was in ...`` - the loop can revisit a state. Make it
  descend, give a measure, or make each state one-way.
- ``law `g:s:o` fails ... no generated input makes it`` - no input takes
  that edge. Usually the code is wrong; if the edge truly can't happen,
  the graph is: say so.
- ``law `g:s` fails for in = ...`` - on that input the step's result is
  in none of its outcomes (or, with `outcomes`, in none of the
  predicates, or it threw).
- ``law `g:s#cases` fails`` - two predicates hold of one result. The
  predicates are the spec's; tell its owner.
- ``law `g:s#route` fails`` - the driver's own test sends a result
  somewhere its outcome's edge doesn't go. Route on the outcome.
- ``law `g:s` is inconclusive: the run from ... took N steps without
  reaching an outcome in :out`` - the graph loops on that input. Fix the
  loop in the code, or raise `:depth` if the run is long but ends.
- ``from step `s` no outcome in :out can be reached: it loops ...``,
  ``step `s` cannot be reached from `e` ``, ``no edge reaches :o`` - the
  graph itself is unsound; that is the spec owner's to fix.
- ``passes on X, every step's value, where `(join a b)` may give :error``
  - the code passes on both results where the join passes on the first
  non-:ok step's value. Branch on each result's tag, or give the join a
  combination.
- ``the branch `(all a b)` starts at `a` reaches no join from `x` `` /
  ``... but `p` leads to it from outside the branch`` - the graph's `all`
  is unsound; each branch must run to its join on its own.

### Step laws: ensures, when, changes, at

In a behaviour spec (a header with `:in`/`:out` and a `graph` of steps),
say more about a step than its outcomes only where the graph doesn't:

```clojure
(:require [writ.spec :refer [spec graph ensures when changes at]])

(ensures fetch-profile {:found (fn [s s'] (= (:user-id s) (-> s' :profile :id)))})
(when validate-session {:authorized (fn [s] (seq (:token s)))})
(changes fetch-profile {:found [:profile]})
(at fetch-profile (fn [s] (not (neg? (:user-id s)))))
```

- `s` is the step's input, `s'` what it passes on along the edge (the
  value after the tag; the result itself under `outcomes`).
- `ensures`: `(fn [s s'] ...)` for every outcome, or `{outcome rel}`.
  Law `g:step:ensures` / `g:step:outcome:ensures`.
- `when`: `{outcome guard}`, guard `(fn [s] ...)` or `(fn [s s'] ...)`.
  One way: giving the outcome while the guard is false fails. Law
  `g:step:outcome:when`. A guard that is an `and` also gets
  `g:step:outcome:when.N`, some input reaching the step fails clause N
  while the others hold; a clause that fails it rules out nothing, so
  drop it. Outside a spec's top level it is `clojure.core/when`.
- `changes`: `[:k [:path :k]]` for every outcome or `{outcome [...]}`; every
  other key of the input map passes through unchanged. Law
  `g:step:changes` / `g:step:outcome:changes`, and a static error where
  the frame read from the code already breaks it. Without `changes` the
  frame is inferred and shown in the plan; cap it only where it matters.
- `at`: `(at step pred)`, or `(at pred)` for every step but the first.
  `at` on the first step is refused unless an edge leads back to it: its
  input is `:in`, which no code makes, so narrow `:in` instead. On a
  loop's root, `at` is the loop invariant. Law `g:step:at`.
- Every law ranges over the inputs that reach the step, composed from
  `:in`, or walked (tested only) where the step's outcome laws walk.
  Steps that call each other are checked on the code path taking each
  edge.
- Nested spec step: `ensures` is checked against its `:in`/`:out`
  interface only (`g:N:outcome:ensures`, one per outcome); if it fails,
  the inner spec's `:out` doesn't promise it. `at` is checked over what
  reaches it. `when`/`changes` on it are refused; put them in that spec.
- Each law kind, the step and its outcomes are checked statically: a
  step the graph lacks, an outcome the step lacks, a form given twice.

### State vars: vars

Steps that share atoms, refs or volatiles declare them, each with the
shape of its value; then the laws range over them:

```clojure
(:require [writ.spec :refer [spec graph vars ensures changes at]])

(vars {cash Nat, sales Nat})
(ensures take-cash {:paid (fn [s s' v v'] (= (:cash v') (+ (:cash v) (:amount s))))})
(changes take-cash {:paid [:drawer cash sales]})   ; keys and the vars it may update
(at give-cash (fn [s v] (pos? (:cash v))))         ; v: the vars as the step is entered
```

- `v`/`v'` are maps of the vars' values keyed by name (`:cash`),
  before and after the step. Without `vars`, a 4-arity `ensures` or a
  2-arity `at` is a static error.
- Declare every atom/ref/volatile the target holds; an undeclared one,
  a name that is no reference, an agent or a value not of its shape is
  an error. So is a var that is not a cell of its own: a validator or
  watch on it, two vars holding one reference, a reference inside its
  value. Remove the watch, or keep that state out of the steps. Each var is drawn from its shape for every law and put back
  after. `g:step:vars`: a step that updates a var leaves it of its shape.
- A frame must name every var the step's code updates (static error
  otherwise). Updates are read through the call graph; code writ can't
  read (a var used as a value, a fn literal or loop over one) is noted
  in the report and gets no kernel check.
- `all` branches may share a var only to read it; an `any`-raced step
  may update none. Anything else is refused: put the shared update in a
  step after the join.
- With `{:kernel true}` a law over vars is checked by the kernel on the
  code rewritten to pass the vars as a map; it is slow (tens of
  seconds to minutes per law), so give `:budget-ms` room.
- `writ.run` records `:vars` per step; `recorded` replays a step that
  only updates declared vars with them set as recorded.

### Inductive invariants: invariant

```clojure
(:require [writ.spec :refer [spec graph vars invariant ann]])

(invariant even-total (fn [s v] (even? (:total v))))      ; every step entered
(invariant counting {tick (fn [s] (<= 0 (:n s)))          ; per step,
                     :done (fn [r] (= 0 (:n r)))})         ; and per :out outcome
(invariant never-three (fn [s v] (not= 3 (mod (:total v) 4))) :by [even-total])
```

- Laws: `g#invariant:n:init` (first step's inputs, vars from the
  target's `(def x (atom <data>))`), `g#invariant:n:step:outcome` per
  transition into a claimed position (fork branch `src:o->branch`, join
  `a&b:o`, nested spec over its interface's outcome shape), and
  `g#invariant:n` (runs from `:in`, within `:depth`).
- An obligation failing is NOT INDUCTIVE: the report shows `a
  counterexample to induction` trace (`:cti`, `:reachable :unknown`).
  Strengthen with `:by [other-invariant (fn [s v] ..)]`, or fix the
  code if the state is reachable. The runs law failing is a REAL
  VIOLATION (`the run: ...`, `it reaches ... which breaks it`): fix the
  code or the invariant.
- A step with no carrier (looping step with inferred `Any`): add an
  `ann` or the invariant stays `:unproved`. Same for a nested spec when
  `vars` are declared, and a fork whose branches update vars.
- `:proved` needs the routing laws it rests on proved too (`g:step`,
  `#route`, `#cases`, `#loop`, `#same`, `#passes`); tested routing or no
  `:entry` caps it at `:tested`; a driver updating a var outside the
  steps makes it `:unproved`.
- `{:kernel true}`: the composition is checked as Quint's `holds%`
  (`writ.lean.reachable`); kernel-checked only when every obligation is.
- Outside a behaviour spec `invariant` is retired: use `at`.

### Properties over runs: never, always, once, before, after, leads-to

Say what every run of the graph must do only where the graph doesn't
already show it:

```clojure
(:require [writ.spec :refer [spec graph never always once before after leads-to]])

(before validate-session fetch-profile)            ; b only after a
(never :error (after :fetch-profile/found))        ; with a scope
(never (fetch-profile (fn [s] (neg? (:user-id s))))) ; a value predicate
(after (fetch-profile (fn [s] (= 1 (:user-id s)))) :done)
(leads-to parse-request (or :done :error))
```

- Events: `step` (entering it), `:step/outcome` (`:app.payment/paid`
  for a nested spec), `:out-key` (the run ending there), `(or e ...)`,
  `(e pred)` (pred of the value there), `(fn [v] ...)` (any point).
- Patterns: `(never p)`, `(never a b)` = `(never b (after a))`,
  `(always p)` (every step entered), `(once p)`, `(before a b)`,
  `(after a b)` (every a followed by b on finished runs), `(leads-to a
  b)` (as after; a loop that may avoid b makes it a walked law).
- Scope, last argument: `(globally)` (default), `(before r)`, `(after
  q)`, `(between q r)`, `(after q :until r)`.
- The graph decides first: a pattern no path breaks holds (a note, no
  law); one every way to an edge breaks is a static error naming the run
  (`pattern `g#never` ... is broken by the graph whatever the values:
  ...`). Fix the graph or the pattern.
- Otherwise a law `g#kind` (`g#kind.k` with several of a kind):
  composed from `:in` where the steps compose (provable,
  kernel-checkable), else walked (tested; cut-off runs are
  `:inconclusive` unless already decided). A failure shows `the run:
  step :outcome -> ... -> :out`: read the run, then fix the step whose
  outcome breaks the pattern, or the pattern.
- Where the steps call each other only the graph-decided patterns are
  checked; the rest get a note.

### Events from outside: on

```clojure
(:require [writ.spec :refer [spec graph on always]])

(graph pack {:packed await, :empty :refused}
       await {:collected ship, :lost :refused}   ; wait step: no fn
       ship {:shipped :delivered})
(on await {:collected {:with {courier #{:post :van}}
                       :by (fn [v {:keys [courier]}] (assoc v :courier courier))}
           :lost {:when (fn [v] (> (:items v) 10))}})
(on [pack await] {:cancel :cancelled})   ; or (on :any ...)
(on system {:with {p procs}} {...})       ; one draw shared by its events
```

- An event: `{:to :when :by :with}`; `:when`/`:by` take `(fn [v])` or
  `(fn [v params])`. `:with` sets: `#{}`, `(interval a b)`, `(cross s t)`,
  `(powerset s)`, `(maps-of s t)`, `Int`, `Nat`, or `(fn [v] set)`.
- A wait step: a graph row whose every outcome is an event of an `on`
  naming it, no `:to`. `:out {}`: runs never end (TLA+-style); depth 20.
- Laws: `g:step:event` (witnessed), `g#deadlock` (tested, when there are
  wait steps), patterns searched over every state per input (sets of at
  most 100, 20000 states), else sampled as quint's simulator does.
- `writ.run` `:env` fn of `{:step :value :events}` → nil or `[event
  params]`, or `:simulate` + `:seed`. Traces mark events `:env true`
  `:with`; `recorded` checks event, sets, guard and `:by`.
- Invariants: each event is a transition, `g#invariant:n:step:event`
  (every parameter value, guard => `:by` keeps it); type a wait step with
  `(ann wait [State -> Any])`. A `:with` over `Int`/`Nat` or a spec with
  vars leaves the invariant `:unproved`.
- Static errors: unknown step, an event that leads nowhere, `:to` on a
  wait row's event, a step mixing events into code outcomes, events at a
  fork or join, an event twice at a step, a `:with` that is no set.

## What to ask

Code decides every case one way or another; a spec should say which way
someone chose. Before the plan is confirmed, go through these with the
spec's owner, and turn each answer into a law, a state or a step, or a
`(question ...)` when nobody knows yet. Never pick an answer yourself.

- The core method: what the result is, stated so two people would compute
  the same thing.
- Units and precision: what a number counts, how exact it must be, how it
  rounds.
- Order and ties: which comes first when two are equal, and whether order
  matters at all.
- Thresholds: whether a boundary value is in or out (`<` or `<=`).
- Empty and edge inputs: an empty collection or string, zero, a negative
  number, nil, the largest value that can arrive.
- Missing values: what an absent optional key or value means.
- Surplus and shortfall: too much, too little, not enough to go round.
- Scope: what the code is not responsible for, and who is.
- The whole life: whether what happens can be undone, cancelled,
  repeated, paused, or expire.

`(spec/elicit 'my.spec)` lists the kinds its types raise, with the fns or
graphs each is about; `plan` prints them last. Those are prompts, not
failures: a law over every input may already answer one.

## The state graph

In a spec without `:in` or `:out`, the graph's states are types (here)
or values (see [Graphs of values](#graphs-of-values)), and `graph` opens
with a map. For a program of steps, write a behaviour spec instead.

```clojure
(refine Green  [l (Tuple Keyword Nat)] (and (= :Green (first l)) (<= (second l) GREEN)))
(refine Yellow [l (Tuple Keyword Nat)] (and (= :Yellow (first l)) (<= (second l) YELLOW)))
(refine Red    [l (Tuple Keyword Nat)] (and (= :Red (first l)) (<= (second l) RED)))

(ann tick [Green -> (Or Green Yellow)])        ; each ann is a step: from the
(ann tick [Yellow -> (Or Yellow Red)])         ; state it takes to the states
(ann tick [Red -> (Or Red Green)])             ; its result may be in

(graph {:name signal                          ; names its laws (default: the target's last part)
        :start [Green [:Green 0]]})            ; a state, or [State value]; also :final [S]
(before Yellow Red)                            ; also (never A B)
```

- An ann from a declared type (refinement, brand, `data`) into one is a
  step. Its state is the first parameter of a declared type, else the
  first: `(ann insert [Nat Sorted -> Sorted])` steps from `Sorted`. A fn
  that steps from several states gets an ann for each; its signature is
  their join, a call must fit one of them, and its result that one's.
- A `data` constructor is a state with no refinement written: with
  `(data Door (Opened Nat) (Shut Nat))`, `(ann close [Opened -> Shut])`
  is a step. Don't write `(refine Opened [d ..] (= :Opened (first d)))`
  for a constructor; a refinement of that name replaces it.
- An ann whose result is plain (a query, a count), or that builds a value
  from plain types, is a signature only. So is one over the type the
  states refine: `(ann pay [Parcel Nat -> Parcel])` beside `(ann pay
  [Placed Nat -> Paid])` says `pay` takes any parcel, and the step says
  where a placed one goes. Sign the wide one when laws call the fn
  outside its steps' states; a call no ann fits fails.
- The graph form holds only rules, naming states by type, and has no
  rows: the anns are its steps. A state's keyword is its type's name in
  lower case (`InStock` is `:in-stock`), in law names. With no rules,
  leave the graph out, or write `(graph {:name g})` to name it (else it
  takes the target's last part). The old forms, `(graph g {rules})` and
  `(graph g {:states .. :edges ..})`, are refused;
  `jolt bin/migrate_behaviour.clj x_spec.clj` rewrites them.
- `(refine Name [x Base] pred)` is a type: values of Base where pred
  holds. Use it in `ann`, `forall`, states, other refinements. It defines
  `Name?`. Refine the parts (a Paddle, a Ball) rather than folding random
  Ints into range inside laws. A rule across a whole value that a random
  one rarely meets (a total that is the sum of the items, counts that
  match what they count) starves the generator: give the refinement
  `{:build f}`, `(refine Receipt [r ...] pred {:build settle})`, where
  `settle` is a spec fn that makes any base value one that meets pred.
  `(refine Name Base)` with no predicate is an alias: a state named for
  what a plain type means in the problem.
- A tuple result leads back round: with `(refine Added (Tuple Links
  String))`, `first` steps from `Added` to `Links`, and the step into
  `Added` is judged through it, `g:links:add.first`.
- A step into refinements is a law named `graph:state:fn`: every value
  of the state goes, by the fn, into one of the targets, and the fn never
  throws. It is tested and proved like any law, and reads as the target's
  predicate of the call, `(ascending? (isort xs))`.
- Each target of such a step is also a law, `graph:state:fn->target`:
  some value of the state lands there. A step the code never takes fails,
  so don't list targets "just in case"; list the steps the problem has.
- A refinement that only names a record, `(refine Member [m {...}] true)`,
  is a plain state: a step into it is data flow, with no law of its own.
- Two aliases of one type fail the check as states (`Unsorted` and
  `Sorted` both `(List Nat)` say nothing apart). Make the meaningful one
  a refinement, defined with the helpers the laws use:
  `(refine Sorted [xs (List Nat)] (ascending? xs))`, and the step into
  it is the sort's law. A step may not land in an alias beside refined
  states either.
- A parameter written `'name` is not a type but the spec's own value of
  that name, passed as is: `(ann scan [Mailbox (Vec Any) 'yes Nat ->
  (Or Missed Taken)])` hands `scan` the spec's `yes` guard, since a fn
  cannot be generated. Such an ann is a step only; it types nothing.
- `:tested {[State f] "why"}` in the graph lets a step off proof, and
  `:tested {State "why"}` every step out of a state, as `{:require :tested
  :because "why"}` does for a law. A report says so when such a step gets
  proved after all, so the marker can go.
- `:start` and `:final` in the graph form, and `(never A B)` (no path
  from A to B) and `(before A B)` (every path from the start to B passes
  A), are rules of the graph itself. With every step proved, `never` and
  `before` hold for every run of the code. Reachability and `:final` say each step can happen, not that a
  run from the start gets there. A state reached from the start with no
  steps out must be listed in `:final`.
- `(at State (fn [v] pred))`: what every value of the state holds,
  whichever step it came by. Each step landing there carries it, and a
  `[State value]` start must satisfy it. Each step out of the state may
  assume it, so an invariant kept by induction is kept; with a bare
  `:start State`, steps out of the start state assume nothing, since it
  may begin at any value. One the refinement already implies is vacuous
  and fails.
- The anns are the edges. What a step does beyond its types is said by
  the step forms `when`, `changes` and `by`, each naming the step by its
  fn (every ann of it that is a step) or `[State fn]` (the ann from
  State), with one value or a map of the step's targets to values. An
  ann's options map takes only `:requires`, `:ensures` and `:decreases`;
  the old step options fail, and `jolt bin/migrate_behaviour.clj`
  rewrites them.
- A guarded step: `(ann withdraw [Open Nat -> Open])` and `(when withdraw
  (fn [a amt] (<= amt (second a))))`. The guard takes the fn's own
  arguments, in the fn's order. The step law holds under the test;
  `g:s:f:refused` says a refused step keeps the state (the default) or
  lands in the `:else` type, `(when [Green stop] guard :else Yellow)`;
  `g:s:f:when` says some value passes the guard; for an `and` test,
  `g:s:f:when.N` says clause N fails while the others hold. Guard what
  the problem refuses, rather than folding the refusal into the targets.
  A guard may name a spec fn of one expression that takes the step's
  arguments in order, `(when withdraw may-withdraw?)`, so the laws use
  the same predicate instead of restating the guard.
- Who may act: `:actors {:type User :role :role}` on the graph names the
  argument that acts and the key holding its role, and `(by close
  #{:owner})` the roles that may take a step. It is a guard, joined after
  the step's own `when`, so a step by anyone else must be refused and
  keep the state; `plan` lists who may do what.
- A frame, on a record state: `(changes award [:points])`. `g:s:f:frame`
  says the step changes only those keys and keeps every other one, named
  by the record or not, as it was. It can go with `when`, and then holds
  under the guard. An entry may be a path into the state, its parts the
  step's own arguments: `(changes lend [[:copies (arg 2)] [:members (arg
  1)]])` says `lend` touches only that copy and that member, in place of
  a law per step saying it.
- A step of cases: `(ann withdraw [Open Nat -> (Or Open Overdrawn)])`,
  `(when withdraw {Open covered?, Overdrawn short?})` and `(changes
  withdraw {Open [:balance]})`. Each case, in the map's order, has its
  own laws (`g:s:f#1`, `#2`); no case holding refuses the step; and
  `g:s:f:cases` says no two cases hold at once. One guard per target.
- `:model {:view f :steps {step model-step ...}}`: f takes a state to a
  simpler value, and each model-step does to that value what the step
  does, taking the step's other arguments. Each such step gets the law
  `g:s:step:model`, `(= (f (step s ...)) (model-step (f s) ...))`.
- `:runs N` (with `:depth D`, default 20) walks N seeded runs from a
  `[State value]` start through the real fns: every landing must be in an
  allowed state and hold its invariants, and every final state the graph
  reaches must be reached by some run. A guarded step searches for
  arguments its guard takes (the state's own integers among them), and a
  final state the seeded runs miss gets runs walked toward it. "no run
  reached :s ... the guard of f from :x refused all N of its steps" means
  the guard cannot hold from the states a run reaches: check the guard
  and the start value.

## A spec of laws

```clojure
(ns my.sort-spec
  (:require [writ.spec :refer [spec data ann law graph refine]]))

(spec my.sort {:require :proved})                ; the namespace it constrains

(defn ascending? [xs] (or (empty? xs) (apply <= xs)))   ; the spec's own
(defn occurrences [x xs] (count (filter #(= x %) xs)))  ; vocabulary

(refine Unsorted (List Nat))                     ; the problem's states
(refine Sorted [xs (List Nat)] (ascending? xs))

(ann isort  [Unsorted -> Sorted])                ; steps, and their laws:
(ann insert [Nat (List Nat) -> (List Nat)])      ; "isort sorts" and
(ann insert [Nat Sorted -> Sorted])              ; "insert keeps it sorted"

(graph {:name sorting})                          ; names the graph

(law permutation (forall [x Nat, xs (List Nat)]
                   (= (occurrences x (isort xs)) (occurrences x xs))))
(law insert-adds (forall [x Nat, xs (List Nat)]
                   (= (occurrences x (insert x xs)) (inc (occurrences x xs)))))
```

- `(spec ns)` comes first; `(spec ns {:require :proved})` makes every law
  need a proof, not just passing tests. Prefer it for new specs.
- `(ann f [A B -> R])`: the parameter count must match the fn. A fn of
  several fixed arities gets an `ann` per arity, `(ann clamp [Int ->
  Int])` and `(ann clamp [Int Int Int -> Int])`; writ reads it as a defn
  per arity, `clamp%1`, `clamp%3`, and a law about one arity calls it
  with that many arguments. `(ann f [A B -> R] {:requires (fn [a b] test) :ensures
  (fn [a b r] test)})` adds what the arguments must meet and what the
  result meets given them; `:ensures` becomes the law `f:ensures`, and
  both are checked on every call while laws run. A private helper that recurses over a collection needs an
  `ann` too, or writ cannot tell the collection is finite.
- `(data Tree Leaf (Node Tree Nat Tree))`, or `(data Box [a] (Wrap a))`
  with type parameters.
- Types: `Nat Int Bool String Char Keyword Symbol Float Double Unit Any`,
  `(List T) (Vec T) (Set T) (Map K V) (Tuple T ...) (Opt T)`, `(-> A R)`,
  records such as `{:id Nat, :nick (Opt String)}`, `(Index :id Member
  :unique [:email])` (a map of records keyed by their :id, no two sharing
  an email, nil counting as one), and declared data. A fn type takes at
  most eight arguments.
  `(List T)` is any seq: list, vector, lazy seq or nil. `(Opt T)` is a T
  or nil.
  A keyword, string, integer or boolean is a type of that one value:
  `(refine Status (Or :open :overdrawn))`, `{:status :open, :fee Nat}`.
  Write a choice of keywords this way, not as a predicate over `Keyword`:
  the static check then rejects a misspelled keyword in the code.
  A generated `String` is mostly letters and digits, sometimes printable
  ASCII with whitespace. A generated `Int` stays within -50..50 and a `Nat` within 0..50 (the
  default `:max-size`), so a quantified law never reaches a value like
  `-127`. Anchor such values with a law that names them. A quarter of the
  time a `Keyword`, `Int`, `Nat` or `Any` is instead one of the literals the
  target's code mentions (with each integer's neighbours), and an `Any` is
  sometimes a vector tagged with one of its keywords, so a branch on
  `(= :normal reason)` or `(case (first ret) :reply ...)` is reached.
  A record's `Keyword` field, inside a refinement too, is drawn mostly
  from the keywords the code and the spec test or set that field to,
  `(= :ready (:status j))`, `(assoc j :status :dead)`: a `:status
  Keyword` is often `:ready`, so a law about ready jobs is met without
  building them. A law's scalar variable, a `Nat`, `Int` or `Keyword`
  quantified beside a structured one, is a third of the time a value
  found inside it, one under a key of its own name first: in
  `(forall [s Stock, sku Nat, id Nat] ...)` `sku` is often a lot's `:sku`
  and `id` a lot the stock holds. An `Index` of records now and then has
  a record that is a copy of another but for its key: two lots alike but
  for their ids, where a tie-break decides. Laws still meet such cases
  more surely when they build them; a tie-break deserves a law that
  makes the tie.
- A law is built from:
  - `(= a b)`
  - `(and P ...)`
  - `(=> P Q)`; a case where `P` does not hold is skipped. Inside an
    expression, `(every? (fn [k] (=> P Q)) ks)`, it is a value: true
    where `P` does not hold. When no
    generated input meets `P`, the solver looks for inputs that do: the
    law is refuted there, or its proof stands on them
  - `(forall [x T, y U] P)`
  - `(exists [x T] P)`. Over `Nat` or `Int`, with a body of bounds on x
    (helpers of one expression read through), it is read as the bounds
    meeting, and proved or refuted; any other nested `exists` is sampled
  - `(throws? e)`: evaluating `e` throws, lazy seqs in its value
    realised. A signature broken by the law itself is rethrown, not
    counted. Refer it from `writ.spec`.
  - any expression, which holds when it is truthy

  A free name refers first to the target's public fns, then to the spec's
  helpers, then to the target's private fns and defs (unless the spec's
  namespace resolves the name itself), then to clojure.core; in a proof
  namespace its own defns come first. So a law, and every law writ
  makes, may call a `defn-` or read a `def ^:private` of the target: the
  code need not make anything public for the spec. A spec helper may not
  share a name with a target public fn: the check fails and says to
  rename the helper.
  A law may quantify over fn types: `(forall [p (-> Nat Bool)] ...)`
  draws pure fns, each answering the same arguments the same way, and a
  counterexample prints one as the calls it answered.
- `(calls f [g str/join])`: `f`'s direct calls are exactly this set.
  Multi-arity fns and macros are read too: a macro calls what it calls as
  it expands and what its expansion names. Name another namespace's fns
  in full (`ensemble.signal/on-signal`) when that namespace is not written
  yet, so the spec loads, and `plan` runs, before the code exists. A
  simple name is a target fn; a qualified one is a fn of another
  namespace, through the spec's aliases. Called or passed as a value both
  count. clojure.core, host members, self-recursion and locals that
  shadow a fn do not. `(calls f {:through [g] :not [h]})` states reach
  instead: `f` reaches `g` through any chain of calls, into the project
  namespaces `f`'s namespace requires as well (not clojure.* or jolt.*),
  and never reaches `h`. See [The call graph](#the-call-graph).
- `(calls f [param ...] [link link ...] ...)`: the path data takes through
  `f`. See [Data paths](#data-paths).

## Helper recommendations

Use `recommends` when a spec helper's result is meaningless at some inputs:

```clojure
(defn drop-last* [xs]
  (if (seq xs) (vec (butlast xs)) nil))
(recommends drop-last* [xs]
  (seq xs))
```

A reached call with `[]` fails with `recommends drop-last* (seq xs), but was
called with [[]]`, plus the law/example that reached it. Predicate exceptions
also fail. `check`, `check!`, `instrument`, and `vet` enforce recommendations;
unused helpers do nothing, and `unstrument`/nested checks restore original vars.

Recommendations are execution-triggered only: no symbolic obligations, no new
proof precondition, and no change to target `:requires`. `plan` displays them.
Helpers must be defined in the spec namespace with one fixed arity;
referred/core vars, target fns, multi-arity and variadic helpers, and automatic
datatype accessors are outside this version.

## Termination

Most recursion and loops need **no termination annotation**. Escalate only
as far as the checker asks:

1. **Nothing.** Structural descent (destructure a value, or a guarded `dec`,
   `rest`, `next`...) is tried first. With integer (`Nat`/`Int`) parameters
   or loop bindings, writ then reads a measure off the code's own `if` tests,
   so `(if (< i n) (recur (+ i 2)) ...)` gets `(- n i)`. It keeps a measure only
   when one decreases at *every* self-call or `recur`, with a certificate that
   replays.
2. **`ann :decreases`** when no guard names the measure. It works for a
   recursive fn and its function-tail `recur`.
3. **A lemma** in the proof namespace when a generated termination law will
   not prove. Cite it with `decreases-via` for all of a fn's calls, or with a
   `hint` on one generated law name.
4. **`loop-spec`** when a loop needs an invariant to prove `:ensures`, or a
   measure no guard gives.

When even step 1 fails, the error says `... does not descend ...; or give it a
:decreases measure`.

### `ann :decreases`

```clojure
;; (defn upto [n i] (if (not= i n) (inc (upto n (inc i))) 0))
(ann upto [Nat Nat -> Nat]
  {:requires (fn [total at] (<= at total))
   :decreases [(- n i)]})     ; not= gives no measure; < would
```

Write one only when the check says a call `does not descend`: an ordering
guard such as `(< i n)` gives its measure, and `rest`, `next`, `drop`, `dec`
under a test descend structurally. The `:requires`/`:ensures` contract fns
are positional, so `total`/`at` are just names for the first and second
arguments. The **measure**, however, uses the implementation's own
parameter names (`n`, `i`) and their `let` aliases. A measure is a nonempty vector, compared lexicographically: with
`[m n]`, either `m` decreases, or `m` stays equal and `n` decreases. The
decreasing component must stay nonnegative at the callee. The proof may use
path guards and the caller's `:requires`. Recursive arguments must also meet
the callee's `:requires` and keep `Nat` parameters nonnegative, so the proof
never becomes vacuous.

- **Linear fragment** (integer literals, `+`, `-`, `inc`, `dec`, `*`/`quot`/
  `mod`/`rem` by an integer literal): proved directly by the solver at static
  check. An invalid call reports the substituted measure and a counterexample.
- **Anything else** (`(count xs)`, `(* n n)`, ...): each self-call becomes a
  proof-required law `f:decreases:1`, `f:decreases:2`, ... (walk order). The
  law holds the call's guard path, `:requires`, arguments and lexicographic
  decrease. `:prove false`, `:require :tested` and runtime sampling cannot
  downgrade it. Unproved, the report shows the stuck goal and what to add:

```clojure
;; proof namespace
(lemma count-rest
  (forall [xs (List Nat)]
    (=> (seq xs)
        (and (<= 0 (count (rest xs))) (< (count (rest xs)) (count xs))))))
(decreases-via walk-list {:use [count-rest]})      ; every call of walk-list
(hint walk-list:decreases:1 {:use [count-rest]})   ; one call; wins over decreases-via
```

`decreases-via` takes `hint`'s options (`:use :induct :vary :strategy :fuel`)
and needs an `ann :decreases` or a `loop-spec` `:decreases`. For a nonlinear fact the prover cannot reach,
`(assume name prop)` in the spec and cite it in `:use`; `assumptions-used`
then shows the trust. Next-entry `:requires` and `Nat` preservation become
companion laws when outside the linear fragment. Unreachable recursive
branches need no runtime witness. Generated laws replay in bundles and are
excluded from impostor adequacy.

Termination, like the types, is proved for arguments of the declared types.
An `Int` parameter handed a ratio (`(/ n 2)` is gradually typed) is caught by
runtime instrumentation, not statically. `plan` prints the measure. Named
local fns always use structural descent. Top-level fns that call each other
through a `declare` are checked as a group: one parameter of each, the same
in every call, never grows on a call within the group and shrinks on every
cycle; an explicit measure is refused there.

A `loop` that neither descends nor has a measure still terminates when its
states bound it: read round with its bindings' values, no path comes back
to a state it was in within 32 rounds, and every `recur` is on such a path.
That is how a driver looping over a behaviour graph's steps passes
(`(loop [state :reserve, x order] (case state ...))`). The error says so
when it doesn't: ``its loop comes back to a state it was in, its bindings
[state x] read as before, so its states do not bound it``. Examples:
`test/writ/spec_demo/measured_parity_spec.clj`,
`termination_count_spec.clj`, `termination_square_spec.clj`.

### `loop-spec`

```clojure
(ann count-to [Nat -> Nat]
  {:ensures (fn [n r] (= r n))})

(loop-spec count-to [i sum]
  {:invariant (fn [i sum] (and (<= i n) (= sum i)))})   ; :decreases read off (< i n)
```

Write only what writ cannot find. It proves every `Nat` binding stays
nonnegative and reads the measure off the guard, so don't restate
`(<= 0 i)` or `:decreases [(- n i)]`; give a measure only when the error
asks for one.

Bindings are positional (they need not match the implementation's names), and
the invariant and measure may use them and the fn's parameters. Both keys are
optional, but at least one must be given. `:invariant` defaults to `true`.
`:decreases` defaults to a guard-read measure, kept only if it certifies;
otherwise the error asks for one. Measures use the linear fragment above.
Invariants use it plus comparisons, `and`, `or`, `not`, `if` and `let`.

Supported shape: one tail `loop` whose body branches through `if`, `cond`,
`when`, `case`, `let` and `do` to tail `recur`s and recur-free returns, at
least one of each, both before and after macroexpansion. Each `recur` and
exit carries its path (the tests on the way; a `case` arm's as
`(= scrutinee constant)`), so `(if (pos? i) (if (even? i) (recur ...) (recur
...)) acc)` and a `case` event loop with a `recur` per arm are fine. A
`recur` anywhere else (a test, a `let` init, a `do` statement, inside an
exit), a `doseq` in an exit or a macro that writes `recur` breaks the shape.
A binding gets an integer measure only when it starts at an integer literal,
an integer parameter, or core integer arithmetic on those. Binding counts
must match. Nested or multiple loops, early exits, local fns and nonlinear
invariants produce a clear error, not a skipped proof. A path test the
solver can't read (`(seq ys)`, `(= state :idle)`) is left out of the
certificates' hypotheses.

A `:decreases` outside the linear fragment (`(count ys)`, `(* i i)`), or any
measure of a fn named by `decreases-via`, becomes proof-required laws
`f:loop-decreases:N`, one per `recur` in source order (each under
`:requires`, the invariant and that `recur`'s path tests), hinted by
`decreases-via f` or `hint f:loop-decreases:N` like `f:decreases:N`. A
binding they read must keep its type round the loop at every `recur`
(integer arithmetic on a `Nat`/`Int`, `rest`/`next` on a list, or
unchanged), else it is refused; a path test on a binding they can't
quantify is left out. If a law fails on a value, the fn's other laws are
not run ("may not terminate"). Examples:
`test/writ/spec_demo/loop_lemma_spec.clj`, `loop_events_spec.clj`.

Writ certifies **entry**, and at every `recur` under its path
**preservation** (including every inferred `Nat` binding staying
nonnegative) and **termination** (unless deferred to the laws above), and at
every exit **exit** (the invariant plus its path imply `:ensures`, with that
return expression substituted for the result). Then `f:ensures` is `:proved`; runtime trials and impostors still
run. Bundles carry the source form, the completed contract (including an
inferred measure) and every certificate, and replay them without search.
Diagnostics name the stage, and with several `recur`s or exits which one
and its path (`at recur 1 of 2, (recur i (inc k)) when (pos? i) and (>= i 2)`):

- `loop invariant fails on entry`: initial bindings vs. invariant.
- `loop invariant is not preserved`: the `recur` arguments vs. the invariant.
- `recur does not decrease the loop measure`: the first changed component
  must be nonnegative and smaller.
- `recur does not keep a Nat binding nonnegative`: fix the value, or bound it
  by the guard or invariant.
- `loop exit does not satisfy :ensures`: the guard, invariant, return
  expression or postcondition; the counterexample blames none uniquely.

Examples: `test/writ/spec_demo/loop_count_spec.clj`,
`loop_inferred_spec.clj`, `loop_stride_spec.clj`, `loop_arms_spec.clj`,
`loop_arms_let_spec.clj`, and `test/writ/loop_test.clj`.

## Building on another spec

Build a larger workflow on a component that has a spec of its own:
prove the component once, then use it as a trusted piece.

```clojure
(spec my.shop {:uses [my.auth-spec]})
```

- `my.auth-spec` is checked first. If it fails, this spec fails too, with
  its report: a workflow on a broken component stands on nothing.
- Each of its proved laws is a lemma here, cited by its full name
  (`my.auth-spec/a-wrong-password-does-not`); a law of it only tested is
  not imported, and the report says so.
- Its signed fns are taken at that spec: calls to them from this target
  are typed by their signatures, checked against their `:requires` while
  the laws run (charging a session the workflow never authenticated
  fails, naming the component's contract), and not unfolded in proofs
  here, so the workflow's proofs rest on the component's laws and stay
  true for any implementation that meets its spec.
- Put a protocol the component imposes in its `:requires`
  (`(ann charge [Session Nat -> Nat] {:requires (fn [s _] (authed? s))})`):
  that is what a caller is held to. Each signed fn of this target that
  calls such a fn, itself or through its own helpers, gets the law
  `f:keeps-requires`: it never throws, a broken `:requires` among the
  throws. Tested, a call that breaks it fails; proved, every call meets
  it, from what the component's proved laws say.
- Imported laws are not laws of this spec and judge no stand-in: the
  workflow's spec must still say what it means. Specs may not use each
  other in a cycle.
- A helper of this spec states what the component means in its own
  words (a `clashes?` of its own, say); it does not call the
  component's fns. The component's code may not exist yet when the spec
  is first checked, and a model that calls it would judge the workflow
  by the very code it builds on. Laws, and the target, call the
  component; `(calls f {:through [comp.core/g]})` says the target must.

## Assumptions

The code may call what writ does not check (`clojure.string`, a
library, another namespace) without any of this: such a call runs in the
laws' tests as it is, and its result is taken as Any. To have its types
checked, or to let the prover reason about it, say what the spec takes
as given:

writ knows the signatures of the pure string `clojure.string` fns
(`trim`, `lower-case`, `upper-case`, `capitalize`, `blank?`,
`starts-with?`, `ends-with?`, `includes?`, ...) and the one-type `Math`
members (`sqrt`, `cbrt`, `exp`, `log`, `pow`, `floor`, `ceil`, `hypot`,
trig): calls to them are typed and listed as assumptions with no
`assume` written. Don't restate them. Assume the rest:

```clojure
(assume str/join [(List String) -> String])          ; a signature, via the spec's alias
(assume trim-is-idempotent                           ; a law about such fns only
  (forall [s String] (= (str/trim (str/trim s)) (str/trim s))))
```

A signature types the calls statically and is checked where the fn
returns while laws run, on the code's calls and the laws', not writ's
own or the dependency's calls to itself. A law is tested
against the real fns every check and cited by the prover like a lemma,
without proof. An assumption may not call the target's fns, directly or
through a spec helper. Every report lists what is assumed, and
`attest` counts a new assumption as weakening the spec, so assume what the
dependency documents, not whatever closes a proof.

- ``assumption `x` does not hold of the code it is about`` - the claim
  about the dependency is false; fix the claim, not the code.
- ``assumption `x` calls `f`, a fn of target`` - state what the target
  does as a law instead.
- A law left tested as "outside the prover: `frequencies`" can rest on an
  assumption about it: `(assume clojure.core/frequencies [...])` and a
  law about it, which the prover then cites. The signature types every
  plain `frequencies` call in the code, unless the namespace excludes it
  from core or refers another fn by that name.
- ``assumes a signature for `ns/f`, which does not resolve`` - require
  the namespace in the spec and name the fn through its alias.

A pure static member of a host class is assumed the same way, and the
code may then call it, which the static check otherwise rejects:

```clojure
(assume Math/abs [Double -> Double])    ; java.lang.Math/abs is the same member
```

The signature types the calls, and the laws run against the real member,
but what it returns is not checked (a member has no var to wrap). Assume
only pure members. Members of `System`, `Runtime` and `Thread` and the
random sources are refused: they are effects, which belong in the shell.
Prefer the core fn where there is one (`abs`, not `Math/abs`).

## Laws that need an invariant

Some laws hold only because of what the code's results always look like.
`(= (simplify (simplify e)) (simplify e))` is true because a simplified
expression has no rule left to apply, and no rewriting finds that. Say
the invariant, and the law follows:

```clojure
(defn simplified? [e] ...)        ; no rule of simplify applies anywhere in e

(law simplify-makes-a-normal-form (forall [e Expr] (simplified? (simplify e))))
(law simplify-leaves-a-normal-form
  (forall [e Expr] (=> (simplified? e) (= (simplify e) e))))
(law simplifying-twice-is-simplifying-once
  (forall [e Expr] (= (simplify (simplify e)) (simplify e))))
```

The prover proves the two lemmas by induction and the law by citing
them; put them before it. Write the predicate as the code's cases read
the data -- a `case` on the tag, the conditions each rule tests -- and
orient the second lemma so it rewrites the call away, `(= (simplify e) e)`.

## The proof namespace

When a law holds but isn't proved, add what the prover needs in
`my/sort_proof.clj` (found by name for `my.sort-spec`), not in the spec:

```clojure
(ns my.sort-proof
  (:require [writ.spec :refer [proof-of lemma hint]]))

(proof-of my.sort-spec)

(lemma insert-keeps-sorted          ; a law about the code; must be proved
  (forall [x Nat, xs (List Nat)]
    (=> (my.sort-spec/ascending? xs) (my.sort-spec/ascending? (insert x xs)))))

(hint sorted {:induct xs :use [insert-keeps-sorted]})
```

- A lemma must hold and be proved, or the check fails; it then helps
  prove the spec's laws. It never counts as one of them, and never
  judges a stand-in, so it can't strengthen a weak spec.
- A lemma may be about clojure.core alone, and its hypothesis may name a
  variable its conclusion doesn't: the prover takes it from the goal's
  facts. `defn` helpers (an invariant such as `bst?`) may live in the
  proof namespace too.
- A hint: `:induct` a variable first, `:vary [acc]` to let the induction
  hypothesis hold at any acc (a fold's accumulator), `:use` only these
  lemmas and laws, `:strategy` `:symbolic` / `:induction` / `:rewriting`,
  `:fuel` more rewrites. It only steers the search.
- The prover reads the target and the project namespaces it requires, so a
  pure core split over several namespaces is proved as one. A value of
  type `Any` is modelled as an integer, a constant, a boolean, nil, or an
  opaque value that can only be passed along and compared. A numeric test
  or a lookup on an opaque value is some boolean or some value the solver
  may choose, which only adds models; arithmetic on one is left to
  testing. A vector literal is known to be a vector and a `list`, `cons`,
  `map` or `rest` result known not to be, so `vector?`, `sequential?` and
  `get` on them are decided. A constant's kind (keyword, symbol, string,
  char) is known, so `keyword?` and `symbol?` are decided too.
- Maps are modelled: literals, `assoc`, `dissoc`, `merge`, `get`, `(:k m)`,
  `(m k)`, `contains?`, `count` and equality by entries, keys symbolic or
  not; `keys` and `vals` are unordered, so `every?` over them works and an
  order-sensitive use gives up.
- A map of unknown size (a `(Map K V)` or `(Index :k R)` variable) and a
  vector of unknown length (a `(Vec T)`) are read as arrays: `assoc`,
  `dissoc`, `assoc-in`, `update`, `update-in`, `get`, `get-in`,
  `contains?`, `conj`, `first`, `rest`, `nth` and `count` on them, and
  equality of two maps changed from one, are proved for any size.
  `every?`, `some`, `not-any?`, `filter`, `remove`, `map`, `seq` and
  `empty?` over a map's entries, keys or vals, or over such a vector, are
  read as quantified tests, so a refinement's rule over every member is
  used where a step touches it. `count` of such a map or of a filter of it,
  and `(reduce + 0 xs)` or `(apply + xs)` of its vals, are arithmetic:
  "opening an account adds one" is proved. State laws over a whole store
  with these forms and they are likely to be proved.
- A recursive definition is unfolded, exactly, while a literal drives it --
  a pattern walked to its end, a vector of known length -- up to a depth
  and a count. Past them, a fn with a signature is left uninterpreted: some
  value of its return type, equal for equal arguments, so what follows
  from the type alone (a `Nat` result is at least 0) is still proved; the
  rest needs a lemma or induction.
- Induction on an integer is tried only where the code recurses on it.
- A branch that gives up is dropped when the solver shows its path cannot
  be taken under the law's hypothesis, so `(=> (not (vector? x)) ...)`
  proves even though the code's vector branch walks elements the prover
  cannot see. An unknown answer (`vector?` of an opaque value, its `first`)
  is the same each time it is asked of the same value.
- Pipelines are read by position: the count of a `map`, `mapv`,
  `map-indexed`, `range` or `repeat`, and the element at any index of a
  `map` over sequences or a `range`, without running the steps that do
  not reach it; a lookup past an `assoc` drops what the other keys hold.
  Two sequences are equal when their counts are and their elements at
  every index are, and the prover proves it that way. So a law over a
  whole output, `(= (mapv :w xs) (mapv :w (tag xs)))`, and a law at an
  index, `(= (:w (nth (tag xs) i)) (:w (nth xs i)))`, are both likely to
  be proved. `even?`, `odd?`, a lookup in a constant map and arithmetic
  on one of a few literals (a rate from a table) are read too.
- The usual reasons a law isn't proved: recursion that needs a lemma about
  a helper (write the lemma), a law about a recursive fn stated over its
  whole output where a pointwise statement would do, or a form outside
  the prover (the report names it; restate the law if you can).

## Graphs of values

`(graph {:step f :final [..]} s {e s'} ...)` states that `f` steps a state
machine by the table: each row is a state and the state each event takes
it to, the first row's state the start; `(never a b)` and `(before a b)`
over two values are its path rules. Use it when the code's meaning is a
table: screens, protocol states, lifecycles. `f` is run on every state x
event (from its `ann` when those are data with field-less constructors,
or `:states`/`:events`); an unlisted pair must keep the state. The table
must reach every state from the start, reach a `:final` state from every
state, never lead from `a` to `b` (`never`), and reach `b` only through
`a` (`before`). `:name` names it in the report (else the step fn); a
start with no transitions has an empty row, `[:Idle] {}`. It was
`machine`.

- ``(f s e) is x, but the table says y`` - the code is wrong for that
  pair; fix the code. If the table is what's wrong, say so.
- ``from s no final state can be reached``, ``a must never lead to b, but
  it does: ...``, ``b must be reached only through a, but ... avoids it``
  - the table breaks its own rules; that is the spec's owner's to fix.
- ``(never a b)` names a state no `graph` of values has`` - a rule names
  a value no row or event leads to; fix the value.
- `(spec/mermaid 'my.spec {:graph 'name})` draws it.

## The call graph

Laws say what the code computes; `calls` says how it is put together.
Use it where the structure is part of the intent: a handler goes through
the layer that owns a rule (`respond` decides validity, so `handle` must
call `respond`, not `valid?`), a helper is reused rather than inlined, a
pure core never reaches an IO namespace. An implementation that inlines
or bypasses passes every law and still fails `calls`.

- Start from the code's actual graph: `(spec/call-graph 'my.ns)` returns
  `{f #{g ...}}` for any namespace, effect code included. It reads the
  source and checks nothing.
- `(spec/mermaid 'my.ns)` renders it as a mermaid flowchart;
  `(spec/mermaid 'my.spec)` draws the target with the spec's `calls`
  over it, marking unlisted calls `not in spec` and absent ones `missing`.
- The static rules use the graph whether or not a spec has `calls`:
  definitions refer only to those above them, so there are no cycles but
  self-recursion, and `scan` reports every caller of a fn writ cannot
  check ("it uses `f`, which writ cannot check").
- `(effects shell/serve #{:io})` pins what a fn does beyond its result:
  `:io`, `:state`, `:time`, `:random`, `:host` (unplaced interop), `#{}`
  for none. writ infers the set through everything the fn calls, and the
  check fails when they differ either way. Pin each shell fn, and the
  core's entry points as `#{}`. `(spec/effects-of 'ns/f)` shows the set.
- Run the shell against fakes: `(fake shell/charge! (fn [card amt] :ok))`
  per effect fn, then `(shell-law name (forall [x T ...] body))` where the
  body does `(let [r (run (shell/f x))] ...)` and reads `(:result r)`,
  `(called r shell/charge!)` (argument vectors) and `(before? r f g)`.
  `(faults name (forall [x T ...] (shell/f x)) {shell/charge! :PaymentDown})`
  fails each fn in turn and requires `[:PaymentDown ...]` back, not a throw.
  An effect left unfaked (other than `:state`) fails the law unrun. Refer
  `fake shell-law faults run called before?` from `writ.spec`.
- `(spec/record 'my.spec "calls.edn" #(...))` logs the target's outermost
  signed calls as `{:fn :args :result}`; `(recorded "calls.edn")` in the
  spec checks each against the ann, contracts and fails forms, and
  replays it: a different result now fails. Re-record to accept a change.
  In a behaviour spec the file may also hold whole runs, each a
  `writ.trace` (`:value` optional; the older `{:run target :trace
  [{:step s :v x} ...]}` shape is read too), from writ.run or written
  by hand; a trace that does not validate fails: every move must be an
  edge (`recorded run of T: the run goes to `issue`, but the graph sends
  reserve's :held to `pay``), and each temporal pattern is checked on
  it, three-valued: a run cut short, or one whose missing values decide
  a predicate, is `:inconclusive`, which fails; never a pass. The values
  a run kept are held to the step laws: each step's `ensures`, `when`,
  `changes` and `at` (the same predicates as its laws), and, for a step
  read by `outcomes`, that its predicates read the outcome it gave, in
  nested runs and branches too (`recorded run of T breaks
  `signup:fetch-profile:found:ensures` at position 6: fetch-profile,
  given .., gave :found with ..`). A law whose values the run did not
  keep, or digested (`:digested true`), is reported not checked, never
  passed; a digested run's values decide no pattern either. What ends
  a run must have its outcome's `:out` shape (`g:step:o:out`), values
  must pass along the edges unchanged (first step gets `:in`), and
  every pure step is replayed on its recorded input and must give the
  recorded outcome and value (``pay` replays otherwise at position 4:
  ... but the code now gives ..`). A step with effects, one reading
  `writ.run/*resources*`, or one whose source writ cannot read, is not
  replayed, and the report says why (a `step`-mapped step by its fns, a
  state by the `:step` fn). With `passes`, an outcome's `:v` is what the
  edge hands on and `:own` the step's value: laws but `:out` read
  `:own`, and `:v` must be what `passes` makes of it.
- Effects as values: the core's `start` gives `[:Do request state]` or
  `[:Done result]`, its `step` takes `[state reply]` and gives the next.
  Laws use `(drive (start x) step (fn [req] reply))`, which gives
  `{:result :requests}`; failures are replies. The shell is a loop held by
  `(runner shell/f {:start start :step step :perform shell/perform!})`:
  it calls all three and does no effect but through perform.

## Data paths

```clojure
(calls handle [req]                  ; handle's params, by position
  [req normalize respond :result]    ; req goes to normalize, its result to respond,
  [normalize :result])               ; respond's to the result; the answer uses normalize
```

A link is a parameter, a fn (what it returns) or, last, `:result`. `a`
reaches fn `b` when some call to `b` is passed a value that comes from
`a`, directly or through other calls; `a` reaches `:result` when the
return value comes from it, a branch's test included. Lambdas passed to a
fn get the call's other arguments, as do fns passed by name; loops carry
what `recur` passes. `(calls f [g ...])` says which fns are called; the
chains say what they are given, which catches a fn that calls every layer
but hands one the raw input. It was `flow`.

Write chains for each fn that composes steps: a handler, a `step` that
dispatches, a policy built from smaller rules. Between the steps of a
behaviour graph the data chain already checks what each step is handed;
chains are for inside one fn. `f` may be a fn of another namespace, such
as the effect shell (`(calls server/app [req] [req core/handle
:result])`); there, simple names are that namespace's fns.
`(spec/flow-facts 'my.ns 'f)` shows what the check reads.

## What a spec should say

A spec says what makes an answer right, in the problem's terms, for every
input. It is not a set of examples (that is a test) and not a description
of the algorithm (that is the code).

- **Characterise the result.** For a sort: the output is ordered and is a
  permutation of the input. Nothing else satisfies both.
- **Compare with a model.** Where a simple reference exists, say the code
  agrees with it: `(= (to-list (build xs)) (sort (distinct xs)))`. The
  model may be slow; it only runs in the check.
- **Relate operations.** Round trips (`decode` after `encode`), inverses
  (`pop` after `push`), and exact effects (`insert` adds one `x`).
- **Keep invariants.** Say what every operation preserves.
- **Measure with the spec's own helpers.** Never use the implementation's
  fns to judge its results. A law that checks the code with the code is
  circular.
- **Name the family, not its laws.** A comparator, an equivalence, a
  merge, a normaliser, a getter/setter pair or a codec has a contract
  writ already knows: `(lawful by-age :order)`, `(lawful merge :monoid)`,
  `(lawful normalize :idempotent)`, `(lawful [get-x set-x] :lens)`,
  `(inverse decode encode)`. Types come from the `ann`s. A family says
  what kind of fn it is, not which one, so still pin it down with a law.
- **Declare every failure.** `(fails withdraw :Insufficient (fn [bal amt]
  (< bal amt)))`: `withdraw` returns that tag exactly when the condition
  holds (both ways), and some input reaches it. Declare them in the order
  they take precedence; the first that holds wins. With a `data` return
  type the tag must be one of its constructors. Once a fn has one `fails`,
  every constructor it returns must be named by a `fails`, a law calling
  it or an ann of it; the check runs it and reports one that is not.
- **Name the likely mistake.** `(rejects isort (fn [xs] (sort (distinct
  xs))))` makes the check fail unless some law tells that implementation
  apart. Use it for the nuance in the problem statement a quick reading
  would drop: duplicates kept, ties stable, a bound inclusive.
- **Brand values that share a base type but not a meaning.** `(brand
  Cents Nat)`, `(brand Qty Nat)`: the static check then fails where a
  Qty reaches a Cents argument, field or result, a swap laws often miss.
- **Give an example or two.** `(example price [6000] 12000)` is checked as
  a law, and the other laws must pin `price` down at 6000 as well: a
  stand-in that agrees everywhere but there must break one of them. A
  law is run there when it calls the fn on its variables, or on a value
  built of them that the example's arguments fit: `(size [:add a b])`
  is run at `(example size [[:add [:num 1] [:var :x]]] 3)` with `a` and
  `b` taken from it. Keep the examples; add the law that reaches them.
- **Reach for the strong kinds of law.** Hughes ("How to Specify It!",
  2019) planted eight bugs in a search tree: laws that only said the
  result was valid caught three; every bug was caught by each of these:
  - a postcondition: what the result is, `(= (lookup k (insert k v t)) v)`;
  - a metamorphic law: how results of related inputs relate,
    `(= (count (union a b)) (count (union b a)))`;
  - a model: the code agrees with a simple reference,
    `(= (to-list (insert k v t)) (sorted-insert k v (to-list t)))`;
  - an inductive set: laws for each way a value is built, which together
    leave one answer.
  A law that says only what kind of value comes back, `(seqable? (isort
  xs))`, is one the report names: it "tells none of `isort`'s stand-ins
  from the real fn".
- **Write the model so the prover can read it.** A proved law holds for
  every input; a tested one only for the inputs generated, and a bug on
  one input in a hundred gets past the tests now and then. Say what a
  model means with arithmetic, `and`/`or`, records and `exists` over
  bounds rather than building sets or ranges: "two spans overlap when some
  unit t is in both", `(exists [t Nat] (and (holds? a t) (holds? b t)))`,
  is proved or refuted. So is a set of integers made by `range`, and its
  intersection, union and difference with another, its count and its
  emptiness: `(seq (set/intersection (set (range s1 e1)) (set (range s2
  e2))))` is read as two intervals meeting. `frequencies`, most string fns
  and `conj` onto a value not known to be a vector are not read, and a law
  through them is only tested. "tested, not proved" in a report is a
  prompt to restate the law in what the prover reads.

writ rejects a spec that does not do this:

- A law is `:vacuous`, and fails, when it calls no fn of the target or
  when writ.norm proves it without the code. `(= (isort xs) (isort xs))`
  and `(= (+ n 0) n)` are vacuous. Rewrite it to say what the code does.
- A **gap** is reported when every law holds but a trivial stand-in for a
  signed public fn would also satisfy them all. The stand-ins are a
  constant, an argument passed through, the real result reversed,
  missing its first element, plus one, or swapped for another value of the
  return type, and, when every law fixes an argument to literals, one that
  agrees with the real fn on those literals and differs everywhere else.
  The fix is a law that the
  stand-in breaks, and that states intent: add `permutation` so that
  "always returns ()" fails. Never special-case the stand-in in the code.

Rejecting every stand-in is necessary, not sufficient. Still ask whether
the laws say everything the problem statement says.

## The implementation

Plain Clojure, with no writ require and no annotations. writ rejects:

- Effects and interop: I/O, atoms and refs (but a behaviour spec's
  declared `vars`), futures, `eval`, `throw`,
  `new`, `.method`, `reify`, static members such as `System/getenv` or
  `Math/abs` (use `abs`), reflection. A pure static member writ knows
  (`Math/sqrt`) or the spec assumes a signature for, `(assume Math/abs
  [Double -> Double])`, may be called; see [Assumptions](#assumptions).
- Top-level forms other than `ns`, `comment`, `def`, `defn`, `declare`, a
  fields-only `defrecord` (its type given by the spec's `record-type`) and
  a closed `defmulti` with its `defmethod`s on literal dispatch values: no
  `defprotocol`, `deftype`, `defmacro` or bare expressions. A multi-arity
  fn is read as a defn per arity; arities may call each other one way only,
  and a multi-arity fn may not be passed as a value or have a variadic
  arity.
- A reference to a definition further down, unless a `(declare g)` above
  introduces it. Fns call each other only through a `declare`.
- Recursion that does not provably descend. Each recursive call or `recur`
  must pass a strict part of one parameter, under a test on it:
  - `(rest xs)` or `(next xs)` under `(seq xs)` or `(empty? xs)`, and only
    on a collection typed finite, which the `ann` provides
  - `(dec n)` under `(pos? n)`, or `(zero? n)` on a `Nat`; a chain
    `(dec (dec n))` needs each depth guarded
  - `(- n k)`, `k` a literal, under a comparison proving `n >= k`, such
    as `(if (< n k) base (f (- n k)))`
  - fields from destructuring or `first`/`nth` under a non-nil test,
    including a `case` on `(first t)`
  - a field of a field, `(rest (rest xs))` or a nested `match`, with each
    read guarded at its own depth; a test on a deeper read guards the
    reads above it
  - `[:Tag f1 f2]` rebuilt from a matched field's own fields, each at its
    own index, which is no larger than that field
  - otherwise, on integer parameters or loop bindings, a measure writ reads
    off the guards (`(< i n)` gives `(- n i)`) and proves at every call; or
    one you give with `ann :decreases` / `loop-spec`. See
    [Termination](#termination).

  A test inside `and` counts in the then branch, and each test of an `or`
  is false in its else branch. Recursion with no structural measure
  (`(quot n 62)`) takes a fuel parameter first: `(loop [fuel 11, n n] (if
  (and (pos? fuel) (pos? n)) (recur (dec fuel) (quot n 62)) ...))`.

  Parameters before the shrinking one pass through unchanged, so
  accumulators go after it, in the parameters and in `loop` bindings.
  `doseq` and `for` expand to such loops; their collection needs a type
  too.
- Calls with the wrong arity, and calls to non-fns.
- Arguments that do not fit a callee's `ann`, or a body that does not fit
  the fn's own return type.

### Data values

A spec data value is a vector headed by its constructor keyword. Build it
as a literal and take it apart with `case` on the tag:

```clojure
(defn insert [x t]
  (case (first t)
    :Leaf [:Node [:Leaf] x [:Leaf]]
    :Node (let [[_ l v r] t]
            (cond (< x v) [:Node (insert x l) v r]
                  (> x v) [:Node l v (insert x r)]
                  :else t))))
```

The `case` must list every constructor, or carry a default, and name no
others. A default beside every constructor's arm fails as dead, and so
does an arm for a constructor no ann of the fn steps from, when there is
a default to take its place. A clause destructures only its constructor's fields, or reads
them by position, `(second t)` or `(nth t 2)`; a clause of several
constructors, `(:add :mul) ...`, reads a field where they agree on its
type. A literal `[:Node ...]` carries exactly the declared fields, of
fitting types. Two types may share a constructor's name when they give
it different fields -- an expression's `(add Expr Expr)` and an
instruction's `(add)`: a literal is of the type whose fields it has. Read the tag with `case (first t)` only: `first`,
`second` or `nth` of a data value outside a clause that fixed its
constructor is rejected. A case with no default never reaches its
no-match throw on a value of the type, so its last test is no coverage
note.

The prover reads a value of a data type -- a variable of it, or a call
whose signature's return type it proved from the code -- by its
constructor: under a test of the tag, its fields have their declared
types, and when the tests rule out every constructor but one, it is
that one. Laws like `(= (simplify [:mul [:num 0] x]) [:num 0])` or
`(= (evaluate [:add a b] env) (+ (evaluate a env) (evaluate b env)))`
are proved, not only tested.

### Records

A map with keyword keys is a record type: `{:id Nat, :email String, :nick
(Opt String)}` is a map with those keys, each value of its key's type. An
`(Opt T)` key may be absent or nil; every other key must be there. Keys it
does not name may be there too. Name a record with a refinement, and
carve states out of it the same way:

```clojure
(refine Member [m {:id Nat, :email String, :points Nat, :nick (Opt String)}] true)
(refine Fresh  [m Member] (zero? (:points m)))
```

The code builds and reads records as plain maps: literals, `(:k m)`, `get`,
`assoc`, `dissoc` and `{:keys [...]}` destructuring. The static check reads
them by key: a literal must carry every required key with a value of its
type, a read must name a key the record has, and an `(Opt T)` key read
may be nil, so it is not a `T`, default or not: `(:nick m "")` is nil when
the key holds nil; write `(or (:nick m) "")`. The prover works through
`get`, `assoc`, `dissoc` and `contains?` on literal keys, and symbolic
evaluation runs on records, so a step over a record state is proved
never to throw.

### defrecord, multimethods and arities

```clojure
;; the code
(defrecord Point [x y])
(defn shift [p dx] (assoc p :x (+ (:x p) dx)))

(defmulti area first)
(defmethod area :square [[_ side]] (* side side))
(defmethod area :rect [[_ w h]] (* w h))

;; the spec
(record-type Point [x Int, y Int])
(ann shift [Point Int -> Point])

(data Shape (square Nat) (rect Nat Nat))
(ann area [Shape -> Nat])
```

`test/writ/spec_demo/points_spec.clj` and `figures_spec.clj` run these.

- A fields-only defrecord is read as `->Point` and `map->Point`, signed
  from the fields. A `Point` is built by `map->Point`, and a map with the
  same keys is not one, so a fn signed to return a `Point` that builds
  `{:x .. :y ..}` afresh fails where it returns. No methods, protocols,
  `(Point. ..)` or `(.x p)`.
- A closed multimethod is read as one fn dispatching with `case`, so a
  missing method is a missing `case` clause, found before anything runs.
  Dispatch values are literals; no `:hierarchy`, class dispatch, methods
  of different arities, variadic methods, or methods from another
  namespace.
- A fn of several fixed arities is a defn per arity, `f%n`; each call
  goes to the arity its argument count names, and a report writes
  `` `clamp` (arity 1) ``.

## Running the check

```clojure
(require '[writ.spec :as spec])
(spec/check 'my.sort-spec)                        ; report map
(spec/check 'my.sort-spec {:seed 42})             ; replay a failure
(spec/check 'my.sort-spec {:target 'my.sort2})    ; same spec, other impl
(spec/check! 'my.sort-spec)                       ; throws with the message
(spec/sample '(List Nat) {} 5)                    ; what a type generates
(spec/sample 'my.spec/Order 5)                    ; ... one the spec declares, refinements built
(spec/scan 'my.ns)                                ; which fns a spec could cover
(spec/call-graph 'my.ns)                          ; {f #{g ...}}, read from source
(spec/mermaid 'my.spec)                           ; the graph, with the spec's calls; a behaviour graph
(spec/mermaid 'my.spec {:graph 'g})               ; a graph of types or values as a state diagram
(spec/mermaid 'my.spec {:graph 'g})               ; a state graph as a state diagram
(spec/plan 'my.spec)                              ; the plan, for a person to confirm
(spec/flow-facts 'my.ns 'f)                       ; what a `calls` chain reads from f
(spec/instrument 'my.sort-spec)                   ; runtime arg/return checks
(spec/obligations 'my.spec)                       ; every obligation, with ids, from the spec alone
(spec/check 'my.spec {:record "rec.edn"})         ; write a record of the check
(spec/attest "rec.edn" 'my.spec)                  ; how the spec got weaker since the record
```

`(spec my.sort)` defines `writ-check`, a clojure.test test that runs the
check, so the test runner checks the spec namespace with no wrapper
(a runner that picks namespaces by name must match `-spec` too).
`{:test {:seed 42}}` passes check options; `{:test false}` drops it.
By hand: `(let [r (spec/check 'my.sort-spec)] (is (:ok r) (:message r)))`.
Other options are `:trials`, the test.check runs per law (default 100;
a law the prover does not prove gets up to 900 more, within 20s,
`:more-trials false` turns that off),
`:max-size`, the largest generated size (default 50; a collection inside
another gets its square root), `:parallel false`, which runs the laws one
at a time instead of a thread per processor, and
`:adequacy false`, which skips the gap check while a spec is being drafted.
`:depth` caps a behaviour graph's walked runs (over the spec's own), and
`:kernel true` takes the laws on to writ's kernel (below).
A report's `:timings` says where the time went, in milliseconds
(`:static :tests :prover :more-trials :adequacy :graphs :total`), and each
tested law carries `:test-ms`.

### Kernel-checked laws

`(spec/check 'my.spec {:kernel true})` takes each law writ proved or
tested to writ's port of Lean 4's kernel. The law becomes a theorem about
writ's model of Clojure, run on the target's source; a law the kernel
checks gets `:kernel {:status :kernel-checked}`, any other `:not-checked`
with a `:reason` (`:unsupported-type`, `:unsupported-form`, `:throws`,
`:out-of-scope` for an `exists` or a nested `forall`, `:budget`, 60 s a
law by default, `{:kernel {:budget-ms n}}`). It changes no `:status`, so a
tested law the kernel checks does not meet `{:require :proved}`; the one
exception is a fn's totality law `f:total`, which then meets `{:require
:total}`. `{:require :kernel}` on a spec or a law asks for the kernel's check
itself and runs the kernel without `{:kernel true}`; an `exists` law can't
meet it. The model reads private fns and defs, each arity of a
multi-arity fn, closed multimethods, defrecords (a record is never `=` to
a map), defs of constant data, tagged-vector reads (`(nth r 1)`, `(first
r)`, `[o v]`) and recursive fns called on literals, and refuses a fn
whose source it can't read. The first law of a process waits about a
minute while the kernel admits Lean's Init. It is slow; use it to firm
up a spec that already passes, not while drafting.

### Proof bundles

`(spec/check 'my.spec {:bundle "my-proof.edn"})` writes the check's proofs
to a file; `(writ.bundle/verify "my-proof.edn")` checks them again. Verify
loads the spec: it first refuses the bundle if any source it names (the
spec, target, proof namespace, used and nested specs and what they require)
differs from the classpath, then requires the spec, makes every law the check
runs with the check's own code, and refuses by name a law the bundle proves
that the spec does not give, states differently, or replays against other
code, assumptions or flags than the check would give it. `:statuses` says
what the check said of every law; a law only tested carries no proof. So
verify runs project code, like a check: run it only where you would run the
check, and with the project on the classpath.

Verify also checks each assumption the bundle says held again: an assumed
signature must resolve outside the target, and an assumption law must stay
off the target and pass its trials again, seeded as the check's were; one
that does not is refused (`:assumption-failed`). Trials are not proof, so the
result lists every assumption under `:trusted`, with the laws resting on it.
A behaviour spec over a nested spec carries that spec's own bundle under
`:nested`, verified with it; a missing, extra or forged one, or one whose
check failed a law, is refused (`:nested-mismatch`, `:nested-rejected`,
`:nested-failed`), and so is a used spec's bundle whose check failed a law
(`:dependency-failed`). A proof's `:hint`, `:fuel` and cited lemmas are not
compared with a fresh check: replay runs no search, so they cannot make a
wrong proof pass; each cited lemma must itself be verified.

## Reading a report

Only `:ok` (the check's exit status) says pass or fail. The first line
says `ok` or `FAILED`; the indented lines under it are a summary and
notes, which never fail a check on their own; each failure follows them
as a block of its own, after a blank line. A note such as "was never
false" or "not a step of any graph" is about the spec: when you own only
the implementation, pass it on to the spec's owner rather than change
code for it.

While the laws run, each test in the code (an `if`, and the `and`, `or`,
`cond`, `when` and `case` that expand to one) notes which way it went. A
test no law took both ways is listed: `` `place-order`: (priced? items
prices) was never false``. Each is a case the laws never try: if it can
happen, add a law that says what the code does then (often an input the
law built to meet a hypothesis leaves it out); if it cannot, the branch is
dead. Each operand of an `and` or `or` is run in every trial too, the
value the code sees unchanged, so a case one operand alone decides is
seen: `` `orderable?`: in (and (priced? ...) (stocked? ...)), (priced?
...) was never false while the others were true`` means no law tried an
unpriced item that was in stock, so nothing says what happens then. A
nil test that guards the operands after it is not named.
`{:coverage false}` skips it.

`:static` fails first. A static failure is a single `Writ:` message, and no
law runs until it is fixed. After that, each law has a `:status`:

- `:vacuous`: true of any implementation; the spec must change.
- `:proved`: passed its tests, and the prover derived it from the code for
  every input, and the proof checker replayed the derivation. `:proof`
  says how; `:lemmas` names the other laws it cited. Proved laws are
  lemmas for each other, in any order, so a spec whose laws build on each
  other (`insert-keeps-sorted`, then `sorted`) gets more of them proved.
- `:evaluated`: a law with no quantifiers, run once.
- `:tested`: passed test.check's trials. This is evidence, not proof.
  `:unproved` says why the prover did not prove it: a form outside its
  model (`conj` onto a non-vector, `frequencies`, most string fns), the
  proof checker rejecting the
  proof (a writ bug; report it), or no proof found. That is not a failure.
  A law written with modelled forms and the spec's own helpers is more
  likely to be proved.
- `:witnessed`: an `exists` law, and a value was found.
- `:inconclusive`: a law over walked runs of a behaviour graph, one of
  which reached `:depth` before an outcome in `:out`. It fails the
  check; see [Fixing behaviour failures](#fixing-behaviour-failures).
- A failure "found by the solver, when no test did" is a real
  counterexample: the solver found values that break the law, and running
  the code on them confirmed it. Fix the code at those values.
- `graph `g`: ... ` lines: steps proved, each of their targets reached,
  and steps checked as data flow; `graph `g` breaks its own rules` is the
  graph's own `never`, `before`, `:final` or reachability failing; fix
  the graph or the code, whichever is wrong, and say which.
- `not a step of any graph: f` on a passing report: a signed
  public fn the plan doesn't place. Fine for a helper laws need to name;
  otherwise it belongs on the graph or in a flow.
- `:lemmas` in the report: the proof namespace's lemmas; each must be
  `:proved`.
- `:unproved`: the spec (`(spec ns {:require :proved})`) or the law
  (`{:require :proved}`) requires proof, and the law is only tested. Get
  it proved: restate it with forms the prover models, or add the lemma it
  needs as its own law. Only if it truly cannot be proved yet, mark the
  law `{:require :tested :because "why"}`; the reason shows in every
  report.
- `:failed`: see the message.

Each law also has `:evidence`, a set of `:writ-proof` (proved, evaluated,
witnessed), `:test` and `:kernel` (checked by writ's kernel as written), and
the report's `:proof` counts them:
`{:require :tested :proved 6 :general 4 :tested 1 :laws 7}`. `:general`
is how many of the proved laws are `forall` laws, true for every input;
the rest hold on particular values (a closed law, an `exists` witness), and
the summary line says so: `6 of 7 laws proved (4 for every input, 2 on
particular values)`. A spec whose proofs are mostly particular values says
little beyond its examples, however many laws it proves.

A passing report lists, per signed fn, how many laws call it and how many
stand-ins of each kind they rejected:
`` `classify-read`: 5 laws, 3 impostors rejected (2 constant, 1 perturbed) ``.
Only constants rejected, or no fn laws at all, means the spec barely
touches that fn even though it passed.

```
law `permutation` fails for
  x  = 9
  xs = [9 9]
  (occurrences x (isort xs)) => 1
  (occurrences x xs) => 2
  (shrunk from {x 9, xs [0 6 13 ...]}, failing on test 20)
  (replay with {:seed 42})
```

The counterexample is already shrunk. Work out why the implementation
gives the left-hand value for that input: here, a duplicate is dropped.
Each line under a predicate law shows what one argument evaluated to. A
vector in `xs` means the input was a vector: the code must accept any seq.
While laws run, the target's fns are instrumented, so a line like
`` `insert` returns (List Nat), but returned ... `` points at the fn that
produced a badly typed value. After a fix, rerun with the same `:seed` to
confirm it, then without one.

## Fixing rejections

### Spec and law failures

- ``law `x` is vacuous: it calls no fn of ns`` / ``writ.norm proves it
  without looking at the implementation`` - the law is true of any code.
  Restate it as a claim about what the target's fns return.
- ``the spec does not pin down `f`: every law still holds when it ...`` -
  the named stand-in satisfies the spec. Add a law about `f`'s meaning
  that the stand-in breaks. If you own only the implementation, report the
  gap to the spec's owner; the code is not at fault.
- ``the call graph of `f` is not the one the spec gives`` - `f` calls a
  fn the spec does not list, or does not call one it lists, or (map form)
  does not reach a `:through` fn or reaches a `:not` one, with the path.
  Route the call through the named fn (don't inline it, don't skip a
  layer). If the graph in the spec is wrong, say so; don't edit `calls`
  to match.
- ``the flow of `f` is not the one the spec gives`` - ``` `b` is never
  given anything that comes from `a` ``` means pass `b` what `a`
  returns (or the parameter `a`), not something else; ``` `f` never calls
  `b` ``` means the step is missing; ``what `f` returns does not come from
  `a` `` means `a`'s result is computed and dropped. Fix the wiring.
- ``law `g:s:f->t` fails ... the graph says a f can take s to t, but no
  generated s does`` - the code never takes that step. Usually the code
  is stuck (a missing transition); if the step truly cannot happen, the
  graph is wrong: say so.
- ``graph `g`: :a and :b are both T, so nothing tells them apart`` - make
  one (or both) a refinement that says what it means.
- ``` `x` is defined by the spec and by ns ``` - rename the spec's helper;
  a law would otherwise judge the code with the code.
- ``` `f` is public, but the spec gives it no signature ``` - sign it if
  the plan has it; make it private (`defn-`) if it is a helper.
- ``the spec says `f` calls `g`, but ns defines no fn `g` `` / ``the spec
  gives `f` a call set, but ns defines no fn `f` `` - define it or fix
  the spelling; the spec names the structure.
- ``law `f:total` fails for ...`` - `f` throws on an input its ann admits
  (the line shows what it threw). Fix the code, or, if that input is truly
  outside what `f` is for, narrow its domain with `:requires` or a
  refinement in the spec; don't add a `throws?` law to make the obligation
  go away unless throwing there is the intended behaviour.
- ``law `x` fails for ...`` - the implementation is wrong for that input;
  see [Reading a report](#reading-a-report).
- ``law `x` is thinly tested: its hypothesis held in N of M trials`` - the
  law ran its conclusion on few inputs. A common cause is drawing indices
  as free `Nat`s behind `(< i (count xs))`: two such indices meet a
  rare case (a tie between two entries) almost never. Quantify over the
  positions inside the law instead, `(every? (fn [[i j]] ...) (for [i
  (range (count xs)) j (range (count xs))] [i j]))`, so every trial checks
  every pair.
- ``the hypothesis never held in N trials`` - no generated input satisfied
  the `=>` premise, and the solver found none either, so the law tested
  nothing. Tell the spec's owner: the premise may be unsatisfiable, or
  its inputs need building to fit (a refinement, or values folded into
  range in the law).
- ``writ could not generate a value of refinement `R` `` - its predicate
  rejects nearly every candidate, so its values would be the few small
  ones a draw happens on. Refine its parts so values are built to fit, or
  give it `{:build f}`.
- ``` `f` returns values outside R: fix it first ``` - the laws listed
  fail because `f` broke its return refinement; the message names the
  clause of the predicate it breaks and the part of the value that breaks
  it. Fix `f`, and the other failures often go with it.
- ``law `x`: (<= a b) was never false in N trials, nor at an input the
  solver found`` - a clause of the law that only ever went one way tests
  one side only. Build inputs that turn it (a refinement, a value in the
  law), or drop it if it always holds. A note, not a failure; a
  comparison the law asserts outright is never named, since it is false
  only where the law fails. Tell the spec's owner.
- ``no witness among N generated values`` - the `exists` law found no
  value. Either the implementation is wrong, or the witness is too rare to
  generate.
- ``cannot generate values of type `T` `` - the law quantifies over a
  function type or an undeclared name.
- ``the spec gives `f` a signature, but `ns` defines no fn `f` `` - define
  `f`, or check its spelling. The spec names the API.
- ``` `ann f` gives N parameter type(s) but `f` takes M ``` - match the
  signature. The spec is the contract.
- ``` `f` is multi-arity; `ann` gives a single signature ``` - sign each
  arity with an `ann` of its own parameter count.
- ``` `f` argument N (x) expects T, got v ``` / ``` `f` returns T, but
  returned v ``` - an instrumented call saw a value outside the signature.
- ``cannot find the source of `ns` on the classpath`` - the target file is
  not under a source path.
- ``is not a spec namespace`` - the namespace has no `(spec target)` form.

- ``graph `g` breaks on its runs`` - a run from the start, through the
  real fns, left the graph, broke an invariant, or never reached a final
  state. The path and seed replay it. Fix the code at that value; if no
  run reaches a final state only because runs are short, raise `:depth`.
- ``invariant `g :s` is vacuous`` - the state's refinement already says
  it; state what a landing must keep that the type does not.
- ``law `g:s:f:refused` fails`` - where the guard fails, the code changed
  the state; a refused step must leave it as it was (or go to `:else`).
- ``the guard of f from s never holds`` / ``clause ... never fails on its
  own`` - the guard is wrong or has a clause that says nothing; that is
  the spec's owner's to fix.
- ``the spec is not finished: open question `q` blocks ...`` - ask the
  spec's owner; write the answer in as laws or states, then remove the
  question.
- ``laws `a` and `b` cannot both hold`` - no code satisfies both; the
  solver shows it. Do not change the code: ask which law is meant.

- ``writ bug: law `x` was proved (...) but a test refutes it`` - the
  prover is wrong, not your code. Report it with the seed, and rerun with
  `{:prove false}` meanwhile.

### Tagged data

- ``the `case` on `t` (Tree) does not handle :Leaf`` - add the clause, or a
  default.
- ``:Nod is not a constructor of Tree (Leaf, Node)`` - fix the keyword.
- ``Node takes 3 field(s) but is built with 2`` - build `[:Node l v r]`.
- ``field N of Node expects T but is given U`` - that field has the wrong
  value. Check the field order in the `data` declaration.
- ``field N of C expects a, which field M made T, but is given U`` - a type
  parameter was given two different types.
- ``Node has 3 field(s), but `t` is read at position 4`` - destructure at
  most the tag plus the fields.
- ``has data type Tree; take it apart with `(case (first t) ...)` `` - read
  a data value only through a `case` on its tag.

### Records

- ``` `m` is a record with keys :email, :id, and has no key :point``` -
  a misspelt key, or one the type should name. Add it to the record, as
  `(Opt T)` if it may be absent.
- ``returns {...} but its body has type {...}: the body leaves out :points``
  - build the map with every key the record requires.
- ``:points is Nat, but the body gives String`` - that key's value has the
  wrong type.
- ``returns String but its body has type (Opt String): it may be nil`` -
  an optional key was read, and it may hold nil even with a default.
  Write `(or (:nick m) "")`, or branch on it.

### Structural rules (plain and annotated code)

- ``` `declare`/`defonce`/`defmulti`/`defrecord`/... is not supported in a book ``` -
  a book checks def, defn, data, law and proof forms only; rewrite the value
  as a plain def or defn.
- ``` `require`/`println`/... is not supported in a book ``` - unknown
  top-level forms are rejected, not skipped: a name used only there would
  escape the ordering rule. Only `ns`, `comment`, `def`, `defn`, `data`,
  `law` and `proof` belong at book top level.
- ``` `def` inside a body is not supported ``` - a book defines names at the
  top level only, in book order; hoist the definition.
- ``` duplicate case test constant ``` - a constant may match in only one
  clause (or one group); Clojure rejects duplicates at compile time, and a
  book is never compiled, so writ checks it.
- ``` `.` / `.foo` is host interop or effect code ``` - pure
  data-and-functions code only; rewrite without interop.
- ``` `set!` mutates a var ``` - writ checks pure code. Rewrite without
  mutation.
- ``` `recur` in `f` must be in tail position ``` - recur only compiles in
  tail position; move it to the tail or use a named self-call.
- ``` `recur` in `f` rebinds N value(s) but is passed M ``` - the frame
  contract, checked before quantities and the descend marking, so a
  wrong-arity recur is never masked by an affinity error.  recur rebinds
  exactly its frame: the loop's slots or the defn's parameters. Match the count.
- ``` `throw`/`new`/`.foo` is host interop or effect code ``` - writ checks
  pure data-and-functions code only; no host calls, no mutation, no effects.
- ``` `Math/abs` is host interop or effect code ... (assume Math/abs [A -> R]) ```
  - a static member. Use a core fn if there is one; if the member is pure,
  the spec may assume its signature (see [Assumptions](#assumptions)).
- ``` duplicate parameter in `f` ``` - parameters are binders: rename one, or
  use `_` for a parameter you ignore (it may repeat).
- ``` def `x` must carry a value ``` - a book is never evaluated, so a def
  without a value would smuggle an unbound name into scope; write `(def x nil)`
  if you mean nil.
- ``` case test must be a compile-time constant ``` - quote the symbol
  (`(quote foo)`) to compare against it; bare symbols read like binders but
  are constants.
- ``` `Just`/`MaybeInt` is declared more than once ``` - a data type and its
  constructors are book-level names and may not collide with a def or defn.
- ``` `map` is used in `f` but is defined later ``` - the book defines its own
  `map`, so the core one no longer resolves: move the definition earlier or
  rename it.
- ``` `recur` in `f` cannot cross a `try` ``` - move the `loop` inside the
  `try`; recur compiles only inside the try's own loop.
- ``` a rest parameter must be followed by exactly one rest name ``` - `[x &]`,
  `[& a b]` and `[& &]` are malformed; write `[x & xs]`.
- ``` `f` takes 2 argument(s) but is passed 1 ``` - a book is never evaluated,
  so writ checks call arity itself; match the fn's (or constructor's) fixed
  arity, or its variadic minimum.
- ``` `f` takes at least 1 argument(s) but is passed 0 ``` - a variadic fn
  still requires its fixed parameters.
- ``` a keyword or set is called with no arguments ``` - the collection to
  read is missing; write `(:k m)` (a default is optional).
- ``` `a` and `b` are mutually recursive ``` - Bend's defs reference earlier
  names only, so no descent can be checked across a cycle of local fns;
  break the cycle or make each side self-recursive with descent.
- ``` a catch clause must be `(catch Class binder body*)` ``` - the catch
  clause needs a class symbol, a simple binder symbol and a body; a
  destructuring binder like `[x]` is not accepted.
- ``` the `finally` clause must be last in a `try` ``` - nothing may follow
  finally; catch clauses come before it.
- ``` only catch or finally clauses can follow a catch in a `try` ``` - a
  plain body form after a catch is not valid try syntax.
- ``` a `letfn` spec must be `(name [params] body*)` ``` - each spec needs a
  name, a params vector, and its body; ``` `letfn` requires a vector of fn
  specs ``` - the specs form itself must be a vector.
- ``` Wrong number of args to if, had: N ``` - `if` takes exactly a test,
  a then, and optionally an else; a fourth branch is not extra data.
- ``` Wrong number of args to var, had: N ``` / ``` The argument to `var`
  must be a symbol ``` - `var` takes exactly one symbol.
- ``` Bad binding form: `x` ``` - a binder (parameter, let/loop local,
  catch binder, letfn name) must be a simple symbol: no namespace, no
  dots.
- ``` First argument to def must be a symbol ``` / ``` Cannot def
  namespace qualified symbol ``` / ``` Too many arguments to def ``` - a
  def carries a name, an optional docstring, and one value.
- ``` requires a vector of parameters ``` - write `[x y]`, not `x` or
  `(x y)`; a list of arity vectors is the multi-arity error instead.
- ``` `g` takes 2 argument(s) but is passed 1 ``` / ``` takes at least 1
  argument(s) ``` - a call to a local fn (letfn, let-bound, anonymous)
  does not match its parameter vector; the same rule the book-fn arity
  gate enforces.
- ``` an anonymous fn takes 2 argument(s) but is passed 1 ``` - the fn
  literal in call position; give it its arguments.
- ``` `let` requires a vector for its bindings ``` / ``` `loop` requires
  a vector for its bindings ``` - write `(let [x 1] ...)`, not a bare
  form.
- ``` `case` requires at least one clause or a default ``` / ``` Wrong
  number of args to case, had: 0 ``` - a case with nothing to match can
  only ever throw.
- ``` First argument to defn must be a symbol ``` / ``` Cannot defn
  namespace qualified symbol ``` - a book is one namespace; defn names
  follow the same rules as def names.
- ``` a collection or symbol is called with no arguments ``` - a vector,
  map, set or quoted symbol is a lookup fn; give it the collection to
  read. ``` a lookup call ... takes at most the collection and a
  default ``` - two arguments is the maximum.
- ``` Unsupported special form: unquote ``` / ``` Unsupported special
  form: unquote-splicing ``` - an unquote that survives reading is always
  an error (syntax-quote consumes the legal ones at read time; the host
  throws the same message).
- ``` def `x` reads itself through a call in its own value ``` - the
  name is unbound during its own init, so using it as a call argument
  throws at load on the host.  Unforced storage (`(def v [1 v])`) is
  legal, and a self-reference inside a fn body is recursion.
- ``` a type parameter in `P` must be a simple symbol ``` - `(data P
  [a] ...)` binds type parameters; like any binder they are simple
  symbols, so [1 2], [foo/bar] and [a.b] are rejected.
- ``` Wrong number of args to quote, had: N ``` - quote takes exactly
  one form; jolt evaluates (quote a b) without complaint but the JVM
  compiler rejects it, so writ enforces the JVM contract.
- ``` cond requires an even number of forms ``` - cond (and cond-> /
  cond->>) takes test/expr pairs; a dangling test with no expr is a
  shape error.
- ``` `1` in `f` is not a function ``` - numbers, strings, characters,
  booleans and nil can never be called.
- ``` `x` in `g` is not a function; a constant defined in this book
  cannot be called ``` - a def bound to a constant (a number, string,
  docstring-as-value, nil, collection, or a quoted fn form) is not
  callable at any arity. Wrap
  the fn in an actual fn value, or call something else.
- ``` `get` takes between 2 and 3 argument(s) but is passed 1 ``` /
  ``` `map` takes at least 1 argument(s) but is passed 0 ``` - the call
  does not match any arity of the clojure.core fn; the table comes from
  core's own :arglists, and a book def of the same name wins over it.
- ``does not descend: no argument is a structurally smaller part of its own
  parameter`` - recurse on a part destructured from that parameter, or on
  `dec`/`rest`/`next` of it. A computed value, the bare parameter, or a part
  of a DIFFERENT parameter does not count structurally; for integer
  counters whose guard gives no usable measure, state one with
  `ann :decreases` (or `loop-spec` for a `loop`).
- ``shrinks `x` without a guard`` - test the column first: `(if (zero? x) ..)`
  on a Nat, `(pos? x)`, `(seq xs)`, `(empty? xs)`, or a truthiness test.
  ``must be a finite collection`` means `x` has no finite type: sign the fn
  with `ann` in the spec.
- ``refers to itself as a value`` - a self-reference must be a call head.
- ``argument N before the shrinking one must be passed unchanged; put `xs`
  first in the parameters`` (or ``the `loop` bindings``) - do what it says:
  the accumulator rides after the shrinking one.
- ``a macro's loop in `f`, such as a `doseq`, does not descend`` - the loop
  is the macro's, not yours; the message names the collection it walks.
  Usually that collection needs a finite type from `ann`.
- ``is not supported: in the code a spec covers, writ checks def, defn
  and declare forms, defrecords of fields and closed multimethods`` - a
  `defprotocol`, `deftype`, `defmacro`, a defrecord with
  methods, an open multimethod or a bare expression cannot sit in the
  target (`declare`, a fields-only defrecord and a closed multimethod
  can); `scan` lists them. Move them out, or leave that namespace
  unspecified.
- ``takes N type argument(s), got M`` - fix the type's arity.
- ``expects T for argument N but is passed U`` / ``returns T but its body has
  type U`` / ``has type T, which is not a function`` - the code disagrees
  with the types in its `ann` (or annotation). Fix the code, not the `ann`.
- ``is defined later or is not a known name`` - move the def earlier, or
  qualify the name.
### Annotated surface only (writ.defn)

These come from `w/defn`, `w/match`, `w/law` and `w/proof`, which the
example books use.

- `` `f` is recursive: mark it ^{:writ/descend true} `` - add the attr map, or
  rewrite without recursion.
- ``` a match arm must be `(pattern result)` ``` - each arm is exactly
  a pattern and its result; a bare symbol, a 1-element or 3-element arm
  is a shape error, as is a `match` with no arms at all.
- ``` `:-` in `f` must be followed by a return type ``` / ``` `:-` in `f`
  must be followed by a type ``` - a dangling annotation arrow; the type
  after `:-` is missing, so the annotation would silently vanish.
- ``is used more than once but is declared affine`` - add `^:many` to that
  binder. It may be a parameter, a local, or a pattern binder.
- ``is used once but is declared erased`` - drop `^:zero`, or stop using the
  binder.
- ``is used once but is declared erased`` on a `^:zero` local's init or an
  argument to a `^:zero` param - Clojure evaluates dead code, so those uses
  count (Bend erases them; writ cannot).
- ``shadows a parameter`` / ``duplicate binder`` - rename the local.
- ``the scrutinee of a `match` must be a parameter or a pattern binder`` -
  match a bound name, not the computed value.
- ``is reusable (^:many) but its type is not Data`` - drop `^:many`, or
  instantiate the type at Data arguments.
- ``is reusable (^:many) but has no type`` / ``no type writ can infer`` -
  annotate the binder with a Data type (`:- Nat`, `^Nat`).
- ``is captured by a fn passed to `map`, which may be called more than once``
  - mark the captured binder `^:many`, or pass it as an argument.
- ``destructured into overlapping binders`` - read each key once, or make the
  source `^:many`.
- ``law `x` is not filled: no proof discharges it`` - add the proof.
- ``discharges no law`` - the proof names a law that is not declared.
- ``re-proves law`` - delete the duplicate proof, a law is discharged once.
- ``cites law `x` before it is proved`` - move that proof after `x`'s own
  proof.
- ``duplicate law name`` - rename one of them.

## The annotated surface

`writ.defn` puts the annotations in the code and adds Bend's full
discipline on top of the rules above. Its `w/law` forms need a `w/proof`
gate that proves only identities, like `(= (status req s) (status req s))`;
a spec namespace rejects those as vacuous. Don't copy them into a spec.

- `(w/defn f [a :- Nat, ^:many b :- Nat] :- Nat body)`: `:-` gives types.
  An unmarked binder is affine: used at most once, with zero allowed.
  `^:many` makes it reusable, which requires a Data type. `^:zero` makes it
  erased, never used. Quantities cover every binder, locals and pattern
  binders included. Branches join, and sequential uses add.
- Recursion needs `^{:writ/descend true}` on the defn.
- Type variables go in the attr-map: `{:writ/forall [a, b :- Data]}`.
- `w/data` values are `:Nil` or `[:Cons h t]`, and only `w/match` takes
  them apart. It is exhaustive; a trailing lowercase arm catches the rest.
  The scrutinee must be a parameter or pattern binder. It also matches
  `Nat`, `Bool` and `(List T)`.
- Every `(w/law name prop)` needs exactly one `(w/proof name law term)`.
  The terms are `refl`, `(pair ..)`, `(fn [x] ..)` and `(witness t pf)`.
  `refl` needs both sides convertible under writ.norm, which has no
  induction and does not unfold your own fns. It can only prove identities;
  checking behaviour is what writ.spec is for.

## In this repo

```sh
rm -rf ~/.jolt/aot-cache .jolt   # the AOT cache can serve stale namespaces
jolt -M:test                      # engine suite, four processes at a time
jolt -M:test --run writ.behaviour-test   # one namespace, in this process
WRIT_TEST_PART=0/7 jolt -M:test   # part 0 of 7, as CI splits the suite
cd examples && jolt -M:test       # the example programs and their specs
```

When a test run disagrees with a direct `jolt -e` of the same code, clear the
AOT cache before debugging. That is a known jolt issue, not a writ bug.

`test/writ/spec_demo/` holds worked specs, a sort and a tree, each with
broken implementations and the reports they produce, and the behaviour
specs: `onboarding`, `enrol` (a nested spec), `signin` (`outcomes`),
`invoice` (states as outcomes), `relay` (a computed tag), `orbit`,
`spiral` and `drift` (graph loops), `ticket-hunt` (a loop invariant),
`badge-desk` (an inner spec that breaks its `:out`), `cloakroom` (a
derived `:out`), and the `ticket-*` sales, one graph routed every
way writ reads, with broken ones (`gap`, `detour`, `clash`, `spin`).
`examples/` has five programs on real libraries (raylib pong, life and a
screen manager, a ring-chez URL shortener, an http-client fetcher), each
a pure core, a spec, an effect shell and broken cores; its README walks
through what each report says. Model a new behaviour spec on the
`ticket-*` demos, and laws on the examples.

## Source map

- `writ.spec` spec namespaces, law checking with test.check, instrument;
  `writ.spec.behaviour` behaviour specs, `writ.spec.returns` a step's
  return paths, `writ.spec.routing` the routing between steps,
  `writ.spec.recorded` recorded calls and runs; `writ.run` the optional
  executor that follows a behaviour graph and records its runs
- `writ.prove` proofs of laws from the code: `.term` the value model,
  `.rewrite` the rules (checked against the runtime), `.translate` Clojure
  to terms
- `writ.book` runs every rule over a namespace's forms
- `writ.check` quantities, termination, ordering, effects, arity
- `writ.loop` loop invariants, termination measures, exit proofs and replay
- `writ.types` types and tagged data, `writ.kind` well-kindedness
- `writ.lower` the AST, `writ.uses` occurrence analysis
- `writ.match` `w/match`, `writ.norm` conversion behind `refl`,
  `writ.law` propositions and the proof gate
- `writ.defn` the annotated macros, `writ.core` its entry points
- `writ.kernel` the port of Lean 4's kernel; `writ.lean.clj-model` the
  model of Clojure and the law route the `:kernel` option takes
