# writ

writ checks plain Clojure against a spec of what the code is for. The spec
is the problem statement written so a machine can check it: signatures for
the public functions, and laws that say what their results mean. It lives
in its own namespace, and the code never mentions writ.

It is built for code an LLM writes. The spec is the intent: what the
program takes, the steps it goes through, which outcome of each step
leads where, and what each step means. An agent, or a person, writes it
first; then the implementation. writ is the gate
between them. Its report says what to fix: the rule that was broken, or
the law that failed, the smallest input that fails it, and the value each
side produced.

A spec is not a test suite. Tests pin down examples: this input gives that
output. A spec states what must hold for every input: the output is
ordered, and it has the same elements as the input. That is the meaning of
a sort, not a sample of it. writ also checks the spec itself. It rejects a
law that any implementation would satisfy, and it reports a function the
laws don't pin down, naming a trivial stand-in that would pass.

The static rules come from [Bend](https://github.com/HigherOrderCO/Bend):
pure code only, recursion that provably terminates, definitions in order,
types that fit. Behaviour is checked two ways. The laws run, through
[test.check](https://github.com/clojure/test.check), on inputs generated
from the spec's types. And writ proves them from the code: by rewriting
and induction, or by running the code on symbolic values and handing the
result to a solver. A proof holds for every input, not the ones a test
happened to try. Every proof is replayed by a small checker before it is
reported, and the solver's answers come with certificates that checker
verifies, so the search is never trusted. The report says which laws are
proved and which are only tested, and a spec can demand proof.

writ runs on [jolt](https://github.com/jolt-lang/jolt).

## The workflow

```
src/my/shop.clj           the implementation: plain Clojure, no writ
test/my/shop_spec.clj     the contract: the header, the graph, laws
test/my/shop_proof.clj    optional: lemmas and hints that help the prover
```

1. Write the header: what the program takes, `:in`, and the outcomes a
   run ends in, `:out`. See [Behaviour specs](#behaviour-specs).
2. Write the graph: one line per step, mapping each outcome of the step
   to the next step or to an outcome of the spec. This is the blueprint
   the code is built from.
3. Say what each step must compute, as laws over the step fns. Sign the
   public fns that are not steps with `ann`, and give a fn whose meaning
   is a property of its result, a sort say, laws of its own (see [An
   example](#an-example)). Ask for proof with `{:require :proved}`.
4. Run the check before any code exists. With no implementation, `check`
   checks the spec alone: the graph's soundness, the types, the examples
   and the laws (see [Before the code](#before-the-code)).
5. Write the implementation as ordinary Clojure: a fn per step, each
   returning `[outcome value]`, routed however suits the code.
6. Run the check. If it fails, the report says what to fix. If a law holds
   but is not proved, help the prover with a lemma or a hint in the proof
   namespace; don't weaken the law.
7. Keep the spec in the test suite, so it gates every change. A spec
   namespace is a clojure.test namespace: the test runner checks it.

A spec written with the retired forms, a `graph` named by a symbol with
a map of rules, `machine`, `invariant` or `flow`, fails with a message
pointing at [the migration doc](docs/migrating-to-behaviour-graphs.md),
and `jolt bin/migrate_behaviour.clj path/to/x_spec.clj` rewrites it.

writ is a test dependency. The spec and the check live on the test
classpath, so production code never loads writ.

Note the quoting. `(spec my.shop)` is a macro inside the spec, so the
target namespace goes in unquoted. `(spec/check 'my.shop-spec)` is an
ordinary fn call, so the spec namespace it checks is quoted.

```clojure
;; deps.edn
{:aliases
 {:test {:extra-paths ["test"]
         :extra-deps {io.github.jlt-commons/writ
                      {:git/url "https://github.com/jlt-commons/writ"
                       :git/sha "<sha>"}}}}}
```

## Behaviour specs

A behaviour spec is the blueprint of a program: what it takes, the
outcomes it ends in, the steps it goes through, and which outcome of
each step leads where. A person or an agent reads the spec and knows
what the program does without reading the code. writ checks that the
code does exactly that, by test and by proof.

The spec does not shape the code. There is no framework: the steps are
ordinary fns, and the code routes between them however it likes, with a
driver fn, with steps that call each other, or with a loop over events.
writ reads each step's outcomes and the routing from the code's source,
and checks both against the graph. Code that would rather not route at
all can hand the graph to `writ.run`, a small executor (see [Running
the graph](#running-the-graph-writrun)).

### A worked example

Selling a ticket: reserve the seat, take the payment, issue the ticket.
The spec comes first:

```clojure
(ns shop.tickets-spec
  (:require [writ.spec :refer [spec graph]]))

(spec shop.tickets
  "Sell a seat to whoever pays for it."
  {:in    {:seat Int, :paid Int}
   :out   {:booked  {:seat Int, :receipt Int}
           :refused Any}
   :entry sell})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})
```

The header says what goes in and the outcomes a run ends in. Each line
of the graph is a step, a fn of the target, and a map from its outcomes
to the next step or to an outcome in `:out`. The first step is the
entry. `:entry sell` names the fn that routes the graph.

The implementation is plain Clojure. Each step returns `[outcome
value]`, and `sell` routes on the tag:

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

`(spec/check 'shop.tickets-spec)` reads the outcomes each step's code
returns and the routes `sell` takes, finds them to be the graph's, and
then runs the laws the graph stands for:

```
writ.spec: shop.tickets-spec against shop.tickets: ok
  5 of 8 laws proved (0 for every input, 5 on particular values); tested (the spec asks for no proof): tickets:reserve, tickets:pay, tickets:issue (each on at least 1000 inputs that met its hypothesis)
```

`tickets:pay` says every input that reaches `pay` gives `:paid` or
`:short`; `tickets:pay:paid` says some input gives `:paid`. The graph's
name in a law is the target's last name. A `sell` that forgets to turn
away a taken seat, and pays for it anyway, here in `shop.tickets-lost`
and checked with `(spec/check 'shop.tickets-spec {:target
'shop.tickets-lost})`, fails before any law runs:

```clojure
(defn sell [order]
  (let [[_ v] (reserve order)
        [o2 p] (pay v)]
    (case o2
      :short [:refused p]
      :paid (let [[_ t] (issue p)] [:booked t]))))
```

```
writ.spec: shop.tickets-spec against shop.tickets-lost: FAILED

`sell` sends reserve's :taken to `pay`, but the graph sends it to :refused: [:refused p], when (= o2 :short), where [_ v] is (reserve order) and [o2 p] is (pay v)
the graph sends reserve's :taken to :refused, but no path of `sell` does
```

The steps here are private. A step, a driver and the defs they read may
all be private: the graph names them as the code does.

### The header

```clojure
(spec target.ns "doc" {:in {...} :out {...} :entry f :depth n})
```

A header with `:in` or `:out` makes a spec a behaviour spec. The doc
string is optional, and `:require`, `:uses`, `:test` and `:baseline`
work as in any spec.

- `:in` is a map of keywords to types: the map the first step takes.
  Inputs of the first step are drawn from it.
- `:out` maps each outcome a run can end in to the shape of its value.
  Every outcome in `:out` must be reached by some edge, and what each
  edge to it carries must have its shape: a law, `g:step:o:out`, per
  such edge (see [The laws](#the-laws-of-a-behaviour-spec)). Give
  `:out` as a vector of outcomes, `[:done :error]`, or leave a shape
  out (`nil`), or leave `:out` out altogether, and writ derives it: the
  outcomes are the keywords the edges reach, and each shape is the one
  writ infers from the code of the steps whose edges reach it, or `Any`
  where it cannot tell, which the plan says.
- `:entry` names the fn that routes the graph, when it is not called
  `run`, `handle` or the target's last name (see [Routing](#routing)).
- `:depth` caps the steps a walked run takes (see [The
  laws](#the-laws-of-a-behaviour-spec)); 10000 unless given.
  `(spec/check 'my.spec {:depth n})` overrides it for one check.

### The graph

```clojure
(graph
  step {outcome target, ...}
  ...)
```

A step is a fn of the target (public or private; a multi-arity fn counts
by its one-argument arity), or another behaviour spec named by its
target namespace. An outcome is a keyword, or a state (below). A target
is the next step or an outcome in `:out`. A step needs no `ann`, and a
fn the graph names, or the fn that routes it, is not reported as
unspecified.

These are checked before anything runs, each reported by the step it is
about:

- every step is a fn of the target;
- every edge leads to a step or to an outcome in `:out`, and every
  outcome in `:out` is reached by some edge;
- every step is reached from the first, and from every step some
  outcome in `:out` can be reached:

  ```
  from step `validate-session` no outcome in :out can be reached: it loops validate-session -> fetch-profile -> validate-session
  ```

- a spec does not contain itself, directly or through other specs;
- the outcomes of each step's code are the graph's ([Outcomes](#outcomes));
- the code's routing is the graph's ([Routing](#routing)).

### Outcomes

A step says which outcome it came to with a tagged return: `[:found
profile]`, `(vector :found profile)`, or a `data` constructor named for
the outcome (`[:NotFound]` for `:not-found`). The value after the tag is
what the edge passes to the next step.

writ reads each step's return paths without running it. It lowers the
fn, follows `if`, `cond`, `case`, `let`, `do`, `loop` and `try` to each
value returned, into the target's own fns the step calls, and through a
local to what it was bound to. A path that throws returns nothing. Every
outcome a path gives must have an edge, and every edge's outcome must be
given by some path:

```
step `validate-session` can return :expired, which has no edge: [:expired {:error :expired}], when (not (seq (:token session)))
step `validate-session` maps :unauthorized, but no return path of its code gives it
```

A step that returns plain values on every path, maps say, is told to tag
its returns or give its outcomes with `outcomes`.

Some paths can't be read: a tag the code computes, as `[(get queues
(:priority msg) :normal) msg]`, or a value from a call writ does not
follow (a fn of another namespace, an argument). Then the step's
outcomes are checked by its laws alone, an edge no path gives is
reported only when every path was read, and the report says so:

```
step `classify`: its outcomes are not read from its code (the tag is computed, (get queues (:priority msg) :normal)); relay:classify and its edges' laws test them
```

**Predicates.** A step whose code returns plain values gives each
outcome a predicate on its result with `outcomes`, a fn form or the name
of a spec fn of one expression:

```clojure
(graph
  find-account {:found check-pin, :unknown :refused}
  check-pin    {:ok :signed-in, :bad-pin :refused})

(defn failed? [r] (contains? r :error))

(outcomes find-account {:found (fn [r] (contains? r :account)), :unknown failed?})
(outcomes check-pin    {:ok (fn [r] (contains? r :user)), :bad-pin failed?})
```

The step's outcome is the one whose predicate holds, and the edge passes
the result itself. `outcomes` names a step of the graph and gives
exactly its outcomes. A driver that tests the result its own way,
`(if (:receipt p) ...)`, is checked against the predicates by a law (see
[Routing](#routing)).

**States.** An outcome may be the name of a refinement or of a `data`
constructor in place of a keyword. The result is in the outcome when it
is of that type:

```clojure
(graph
  settle  {Paid receipt, Due remind}
  receipt {:sent :closed}
  remind  {:sent :chased})

(refine Paid [i {:status Keyword, :amount Nat}] (= :paid (:status i)))
(refine Due [i {:status Keyword, :amount Nat, :owed Nat}] (= :due (:status i)))
```

A state is an outcome predicate written once, as a type, and gets the
same laws. A keyword outcome beside a state needs its own predicate in
`outcomes`.

### Nested specs

A step may be another behaviour spec, named by its target namespace. Its
outcomes are that spec's `:out` keys, and the edges must map exactly
those:

```clojure
(spec writ.spec-demo.enrol
  "Sign a user up, then give them a seat."
  {:in  {:request {:user-id Int, :token String}}
   :out {:enrolled {:email String}
         :refused  (Or {:reason Keyword} {:error Keyword})}})

(graph
  writ.spec-demo.onboarding {:done seat, :error :refused}
  seat                      {:seated :enrolled, :full :refused})
```

The outer spec checks only its own steps; the nested spec is checked in
its own namespace. A spec may not contain itself, directly or through
others.

The outer spec reads the nested one through its interface alone, never
its code: a step after it ranges over any value of the `:out` shape of
the outcome that leads there, refined by any `ensures` on the nested
step. So `enrol:seat` is composed, not walked:

```clojure
(forall [onboarding__done {:profile {:email String, :name String}}]
  (let [out (seat onboarding__done)] ...))
```

An `ensures` on the nested step adds its `:in` as a binder,
`onboarding__done__in`, and the relation as a hypothesis.

What the outer spec says of those steps then rests on the nested spec
keeping its interface: its `:out` laws and its outcome laws. The check
runs the nested spec's own check, reports it, and marks each law that
rests on it:

```
relies on the interface of writ.spec-demo.onboarding, which writ.spec-demo.onboarding-spec checks: it passes, its :out laws 4 tested; 6 laws here rest on it, so hold only as it does: enrol:seat, ...
```

and where that check fails, the outer check fails with it, naming the
laws that stand on nothing (`badge-desk` nests `badge`, whose `lookup`
hands on a number where `:out` promises a `String`):

```
the spec relies on the interface of writ.spec-demo.badge, which writ.spec-demo.badge-spec checks, and that check fails, so what rests on it (badge-desk:hand-over, ...) stands on nothing; fix it first:
```

### Routing

writ finds where the code routes the graph, in one of three places:

- **A driver**: the fn `:entry` names, else a fn named `run`, `handle` or
  for the target's last name that calls a step.
- **The steps**: no driver, and the steps call each other; a step's call
  of another is a transition, and a tagged return ends the step.
- **writ.run**: a fn of the target calls `(writ.run/run 'the.target
  ...)`. The executor follows the graph, so the routing is the graph and
  there is nothing to check; the report and the plan say so.
- **Nowhere**: neither. The caller routes the graph, and there is
  nothing to check.

A driver and the steps may share the routing. In
`test/writ/spec_demo/ticket_relay.clj`, `run` calls `reserve`, and
`reserve`, once the seat is held, calls `pay` itself. Both are read into
one relation, each transition attributed to the fn that makes it, and
what `run` gets back from `reserve` is whatever `reserve` hands on to, so
`run`'s test of `:paid` is a transition from `pay`.

The routing code is read the way the steps' outcomes are: its return
paths, each narrowed by the tests on the way. A test of a step's tag
(`case`, `=`, `cond`) or of its predicates decides which outcomes the
step's result can still have there. Then:

- every transition the code makes must be an edge of the graph, and
  every edge a transition the code makes, else a static error naming the
  path (as in the worked example);
- two fns that send one outcome to different places are a static error
  naming a path of each:

  ```
  reserve's :held goes to `pay` in `reserve`, ..., and to `issue` in `run`, ...
  ```

- the driver's first call of a step must be of the first step;
- the driver passes the first step its input as it was, each later step
  the outcome value of the step before it (the result itself, for a
  step read by predicates), and returns `[outcome value]`, an outcome in
  `:out` with a step's outcome value, else a static error that says how
  it fails (see [The data chain](#the-data-chain-and-frames));
- a test that doesn't decide the outcome, such as a driver's `(if
  (:receipt p) ...)` over a step read by predicates, leaves the route to
  a law, `g:step#route`: over the driver's input, the path's tests never
  meet a result whose edge goes elsewhere;
- a path whose tests read more than the step's result can't be checked,
  and the report names it.

**Loops.** A loop is read round with its bindings' values, and a
collection whose shape the code shows is taken apart whatever its items
are. So a loop that dispatches on a state keyword, on a map of its state
with `cond`, or over a queue of events is read state by state:

```clojure
(defn run [order]
  (loop [state :reserve, x order]
    (case state
      :reserve (let [[o v] (reserve x)]
                 (case o :held (recur :pay v) :taken [:refused v]))
      :pay (let [[o v] (pay x)]
             (case o :paid (recur :issue v) :short [:refused v]))
      :issue (let [[_ v] (issue x)] [:booked v]))))
```

A loop must still terminate. It descends, or has a measure, read off its
guard or given, or else its states bound it: read round, no path through
it comes back to a state it was in within 32 rounds, and every `recur`
in it is on a path. Then its states are finitely many and none repeats,
so it stops. A loop that can come back to a state, such as one that
retries `reserve` on the next seat, is a static error:

```
Writ: `recur` in `run` does not descend: no argument is a structurally smaller part of its own parameter (destructure it, or use dec/rest/next of it under a test); its loop comes back to a state it was in, its bindings [state x] read as before, so its states do not bound it; or give it a :decreases measure (in the fn's `ann`, or a `loop-spec` for a `loop`)
```

**Nested specs.** A driver calls a nested spec by the fn that runs it:
that spec's own driver, or its first step where its steps call each
other. In `test/writ/spec_demo/box_office.clj`, `run` calls
`(desk/sell v)`, the driver of `writ.spec-demo.ticket-desk`, and the
call is the nested step `writ.spec-demo.ticket-desk` of the graph; its
result is tagged with that spec's `:out` keys.

`test/writ/spec_demo/ticket_*.clj` has the ticket sale routed each of
these ways, with its spec beside each: a driver with `case` (`desk`,
`gap`, `detour`), steps that call each other (`chain`), both (`relay`,
`clash`), and loops over a list of steps (`loop`), a state (`state`,
`spin`), a map of it (`turn`) and a queue of events (`queue`).

### The laws of a behaviour spec

Each fn step is two kinds of law:

- `g:step`: every input that reaches the step gives one of its outcomes.
- `g:step:o`, one per edge: some input gives outcome `o`. An edge the
  code never takes for any input fails, even when a path for it exists:

  ```
  law `onboarding-never:parse-request:bad` fails
    the graph says parse-request can give :bad, but no generated input makes it
  ```

A step read by predicates also has `g:step#cases`: no two predicates
hold of one result (`#cases.1`, `#cases.2`, ... with more than two). A
route the code decides by data has `g:step#route` (`#route.1`, ...).
`g` is the target's last name.

**What reaches a step.** The first step's laws range over `:in`. A step
with an `ann` of one parameter ranges over that type. Every other step's
laws range over what reaches it, composed from `:in`: each path from the
first step to it, hop by hop, the upstream step, the test of the edge's
outcome and its value; or, where the steps call each other, the caller's
code path and the argument it passes. So `tickets:pay` is, but for the constructor tags (`:Held`) it also
accepts,

```clojure
(forall [in {:seat Int, :paid Int}]
  (let [r (reserve in)]
    (if (and (vector? r) (= :held (first r)))
      (let [out (pay (nth r 1))]
        (and (vector? out) (contains? #{:paid :short} (first out))))
      true)))
```

an ordinary law, which writ tests and proves, and the kernel route can
check, like any other.

A loop of the graph whose every edge passes on the step's input
unchanged brings nothing new, so the steps on it range over the paths
that don't go round it, with a law, `g:step:o#same`, that the step does
pass its input on.

A loop that changes what it passes round has a root: a step on it with
a type to range over, the first step (`:in`), one with an `ann`, or one
whose inputs keep the shape writ infers for them, round the loop too.
What reaches the root is any value of that type that meets the root's
`at`, the loop's invariant, and the steps after it compose from there.
Two laws show the loop keeps both: `g:root#loop`, that what comes round
to the root from such a value is of its type again, and the root's `at`
law, over `:in` and over what comes round:

```clojure
(graph
  reserve {:held pay, :taken reserve}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(at reserve (fn [s] (<= 0 (:seat s))))
```

Here `ticket-hunt:pay` ranges over `reserve__in`, any `{:seat Nat, :paid
Int}` with a seat not below 0, and `ticket-hunt:reserve:at` holds
because `reserve` hands on the next seat up.

**Walked runs.** A step that composed paths can't reach is checked by
walking the graph instead: runs from `:in` through the real fns, each at
most `:depth` steps. That happens when a loop that changes the value it
passes round, and has no root, leads to the step, when more than 16
paths lead to it, or when no path from the first step does. Walked laws
are only tested, and the report names each such step:

```
step `circle`: a loop leads to it, circle -> circle, so its laws walk the graph from :in and are only tested
```

Where the steps call each other, a step's result is not its outcome, and
no walk can stand in: such a step has no laws over what reaches it, and
the report says an `ann` of its input gives it some.

A run that reaches `:depth` before an outcome in `:out` passes nothing:
the law it was for is `:inconclusive`, which fails the check at any
`:require`:

```
law `drift:circle` is inconclusive: the run from {:n -1} took 50 steps without reaching an outcome in :out, at step `circle` (raise :depth or check for a loop)
  A run that does not finish neither passes nor fails a law.
```

### Reading the report

The check stops at the static checks first: the graph's own (targets,
soundness, nesting), then the outcomes of the steps' code, then the
routing, then the data chain. Each error names the step or the fn, and the code path. No law
runs until they pass.

Then each law gets a status as any law does (see [Running the
check](#running-the-check)): a step law `g:step` is `:proved` or
`:tested`, an edge law `g:step:o` is an `exists` and is `:witnessed`,
and a law whose walked run was cut off is `:inconclusive`, which fails.
With `{:kernel true}` the composed step and route laws are taken to the
kernel like any other; an edge law, an `exists`, is not attempted, and a
walked law calls writ's own walker, which the kernel route does not
model:

```
writ.spec: shop.tickets-spec against shop.tickets: ok
  5 of 8 laws proved (0 for every input, 5 on particular values); tested (the spec asks for no proof): tickets:reserve, tickets:pay, tickets:issue (each on at least 1000 inputs that met its hypothesis)
  3 of 8 laws checked by writ's kernel
    proved by the kernel, though writ only tested them (3; their status is still writ's): tickets:reserve, tickets:pay, tickets:issue
    not checked, neither proved nor tested by writ (5): tickets:reserve:held, tickets:reserve:taken, tickets:pay:paid, tickets:pay:short, tickets:issue:issued
```

A kernel-checked law keeps writ's status, so it does not meet
`{:require :proved}`.

The lines under the first are notes, which never fail a check on their
own. A behaviour spec adds four:

- `` step `s`: its outcomes are not read from its code (...) ``: the
  outcomes are checked by the laws alone (see [Outcomes](#outcomes)).
- `` step `s`: a loop leads to it, ..., so its laws walk the graph from
  :in and are only tested ``: see [Walked runs](#the-laws-of-a-behaviour-spec).
- `` step `s`: ..., so it has no laws over what reaches it; an ann of its
  input gives it some ``: where the steps call each other.
- `` `f` takes a path whose route writ cannot check, ... ``: a path whose
  tests read more than the step's result.

### What a step computes

The graph says where each outcome leads; laws say what a step computes.
Write them as for any fn, naming the step by its name, private or not:

```clojure
(law a-paid-seat-carries-what-was-paid
  (forall [o {:seat Int, :paid Int}]
    (let [[tag v] (pay o)]
      (=> (= :paid tag) (= (:receipt v) (:paid o))))))
```

### Step laws: ensures, when, changes, at

A step can be given more than its outcomes. Each of these forms is
optional, and each is a law over the inputs that reach the step, the
same ones its outcome laws range over: composed from `:in` through the
steps before it, or walked where those laws walk.

```clojure
(ns writ.spec-demo.signup-spec
  (:require [writ.spec :refer [spec graph ensures when changes at]]))

;; on :found, the profile is the requesting user's
(ensures fetch-profile {:found (fn [s s'] (= (:user-id s) (-> s' :profile :id)))})

;; a session is authorized only when it has a token
(when validate-session {:authorized (fn [s] (seq (:token s)))})

;; finding a profile adds it, and changes nothing else
(changes fetch-profile {:found [:profile]})

;; no request with a negative user id gets as far as the lookup
(at fetch-profile (fn [s] (not (neg? (:user-id s)))))
```

- `ensures` relates the step's input `s` to what it passes on along its
  edge `s'` (the value after the tag, or the result itself for a step
  read by `outcomes`). Give one relation for every outcome,
  `(ensures step (fn [s s'] ...))`, or a map of outcomes to them. Laws:
  `signup:fetch-profile:found:ensures`, or `signup:fetch-profile:ensures`.
- `when` is a guard: the step may give the outcome, and so take its
  edge, only when the guard holds of its input, `(fn [s] ...)`, or of its
  input and result, `(fn [s s'] ...)`. An input that reaches the step
  and gives the outcome while the guard is false is a counterexample.
  It is one way, not an iff, so the code may still refuse where the guard
  holds. Law: `signup:validate-session:authorized:when`. A guard whose
  test is an `and` also gets a law per clause, `...:authorized:when.1`,
  `.2`, ...: some input that reaches the step fails the clause while the
  others hold. A clause that never does rules out nothing the others and
  the graph do not, and fails it. The law itself is the refusal (where
  the guard fails the step does not take the edge), and the edge's own
  law, `g:step:o`, that some input takes it, is the some-value-passes law
  a graph of types' guard has.
- `changes` is a frame: the keys, or paths to keys, of the map the step
  is given that it may change; everything else it passes on as it was.
  A vector for every outcome, or a map of outcomes to vectors. Laws:
  `signup:fetch-profile:found:changes`, or `signup:fetch-profile:changes`.
- `at` says what holds of every value that reaches a step, and
  `(at pred)` with no step says it of every step but the first, whose
  input is `:in` (say that in `:in`'s type). Law: `signup:fetch-profile:at`.

A predicate is a fn form or the name of a spec fn, as for `outcomes`.
`when` is still `clojure.core/when` everywhere but the top level of a
behaviour spec, so referring it costs nothing. A step that breaks one
fails with the input that reaches it:

```
law `signup-slip:validate-session:authorized:when` fails for
  in = {:request {:token "", :user-id -1}}
  validate-session may give :authorized only when (seq (:token s)) holds, but an input that reaches it gives it while the guard is false
```

Where the steps call each other, the laws are read off the code path
that takes each edge: the test of the input on that path, and the
argument it passes on. Where a call of a step gives back what a step it
calls gives, the driver may test it by that step's tag or its
predicates; where two such steps share a tag, a route law is of the
step whose own code gives it. On a nested spec, `ensures` is checked against
that spec's interface alone, over every value of its `:in` and of the
outcome's `:out` shape: if the interface does not promise it, the
outer spec cannot rely on it. `at` on a nested spec is checked over
what reaches it in the outer graph. A guard or frame on a nested spec
belongs in that spec, and is refused here.

### The data chain and frames

What passes between the steps is checked from the code too, before any
law runs.

**What a driver hands on.** The value passed along an edge is the
step's result: the first step gets the driver's input as it was, each
later step the outcome value of the step before it, and the driver
returns an outcome value as it is. A driver that changes it between the
steps is a static error naming the code path and how it changes it
(`test/writ/spec_demo/ticket_forged.clj`):

```
`pad` passes `pay` (assoc v :paid 100), which alters the outcome value of (reserve order), where the graph passes it on as it is: ...
`trim` returns [:refused (select-keys p [:seat])], whose value drops part of the outcome value of (pay v), where the graph passes it on as it is: ...
`forge` passes `pay` {:seat (:seat order), :paid 100}, which holds no step's result: it invents the value the graph passes on to `pay`: ...
`skim` passes `reserve`, the first step, (assoc order :paid 0), not its input as it was: ...
```

The same holds round a loop, into and out of a nested spec, and through
a join (see [Steps that run at once](#steps-that-run-at-once)). If a
step needs something the step before it doesn't pass on, that step
should pass it on, the graph needs a step that computes it, or the spec
lets the driver change it on the way with `passes`.

**What an edge passes on: `passes`.** A driver may change the value
along an edge only as the spec says:

```clojure
;; reserve's hold is handed on with the booking fee added
(passes reserve {:held (fn [v] (assoc v :fee 5))})
```

Per outcome of the step, a fn of its value (or a one-line spec fn of
one argument). The edge then passes on `(f v)`: the next step's laws
range over it, walks and `writ.run` hand it on, and the data chain
reads its shape (`pay` may read `:fee`). A driver that routes the edge
must pass on exactly that, a law per path, `g:reserve:held#passes`,
that for every input taking the path what it passes is `(f v)`; it is
proved where writ's prover can, else tested (`ticket_fee.clj`: `sell`
proves it, `overcharge` and `plain` fail it). An edge with no `passes`
still passes its value on as it is. `ensures` and `changes` stay about
the step's own value; an `:out` law is about what the edge passes on.
`passes` names a fn step's outcome whose edge goes to a step, an `:out`
outcome or a join. On an edge into a join it says what that step hands
the join, so the join passes on `(f v)` for it, in the vector of its
steps' values or as the value of the step whose outcome it gives:

```clojure
(graph
  start                          {:ok (all fetch-user fetch-orders), :bad :failed}
  (join fetch-user fetch-orders) {:ok render, :error :failed}
  render                         {:ok :done})

;; the join is handed the count of the orders, not the orders
(passes fetch-orders {:ok (fn [os] (count os))})
```

The driver then hands the join's next step `[uv (count ov)]`, and
`g:fetch-orders:ok#passes` holds it to that on every path
(`order_count.clj`: `run` proves it, `run-raw` and `run-off` fail it).
A join with its combination passes on, for each step, what its edge for
the outcome it gave passes (`order_count_partial_spec.clj` gives
fetch-orders' `:ok` and `:error` each a fn). Where a step routes the
edge in its own code, calling the next step or ending the run, or
starts a join's steps and hands their values on itself, it passes on
what its code hands on, so a `passes` there is a static error. The plan
shows it on the edge, `:held -> pay, passing on (assoc v :fee 5), v its
value`.

**What a step reads.** Every key a step reads of its input, `(:k in)`,
`(get in :k)`, `(get-in in [:k ...])` or through destructuring, must be
brought by something that reaches it: `:in`, for the first step, or the
value an edge into it passes on, whose shape writ infers from the
upstream step's code, or takes from a nested spec's `:out`. So must
every key of a nested spec's `:in`. A key that nothing reaching the step
brings is a static error (`ticket_dropped.clj`'s `reserve` passes on the
seat alone):

```
step `pay` reads :paid of its input, but nothing that reaches it brings :paid: reserve's :held passes on {:seat Int}; it reads it in ...
```

A key only some paths bring is taken to be optional. A read with a
default, `(get in :k 0)`, needs nothing. A join passes on a shape too:
`(Tuple U O)` of its steps' `:ok` values (each column's, for a
combination), else the value of the step whose outcome it gives, so a
read of an item of a vector input, `(:k (nth in 0))` as `[[user os]]`
destructures it, is checked against it:

```
step `render` reads :email of item 0 of its input, but nothing that reaches it brings it: (join fetch-user fetch-orders)'s :ok passes on (Tuple {:name Any} Any); ...
```

A value writ cannot shape (an item it cannot tell, a call it does not
read) leaves the reads of it unchecked, and the plan says which.

**Frames.** A step's frame, per outcome, is what it changes of the map
it is given, read from each return path tagged with that outcome: the
keys it `assoc`s, `dissoc`s or `update`s, the paths it `assoc-in`s or
`update-in`s, the keys a `merge` of a literal map writes, and, for a new
map, the keys whose value is not the input's own and the keys of the
input's inferred shape it leaves out. The plan shows it:

```
    fetch-profile  fn `fetch-profile`
      ...
      reads :user-id, each brought by something that reaches it
      frame, what it changes of the map it is given, read from its code
        :found: :profile
        :not-found: :error, :token, :user-id
```

A `changes` cap is held to the frame: a step whose code changes a key
the cap does not let it is a static error, here for
`signup-slip-changes`:

```
`changes fetch-profile` lets it change only :profile when it gives :found, but its code changes :token: [:found (assoc (dissoc session :token) :profile p)], when ...
```

and its law, `g:step:o:changes`, still runs, composed from `:in`, so
writ may prove it and the kernel route can check it. It compares with
`same`, so a NaN the step passes on under a key `:in` does not name is
kept; the kernel route models `same` too, so it checks the frame of a
map the steps build, and of an open record assuming its other keys hold
no seq of unknown order and no infinite seq (the report says so). Where writ cannot
read the frame (a `merge` of a map a helper builds, a value from a
call), the frame is the whole value, the plan says why, and the law
alone checks the cap (`signup_blend_spec.clj`). Without `changes` the
frame is shown, not checked: cap it where it matters.

`calls` with chains (see [Data paths](#data-paths)) still checks the path
data takes inside one fn, a step's own code included.

### Properties over whole runs

A run of the graph goes from the first step to an outcome in `:out`,
step by step. A temporal pattern says what every run must do: the
Dwyer patterns, each read as English.

```clojure
(ns writ.spec-demo.signup-runs-spec
  (:require [writ.spec :refer [spec graph never always once before after leads-to]]))

;; the spec and graph of signup, as in the step laws above

;; every run to fetch-profile passes validate-session first
(before validate-session fetch-profile)
;; once a profile is found, the run does not err
(never :error (after :fetch-profile/found))
;; every run ends
(leads-to parse-request (or :done :error))
;; no negative user id reaches the lookup
(never (fetch-profile (fn [s] (neg? (:user-id s)))))
;; a run that looks up user 1 ends in :done
(after (fetch-profile (fn [s] (= 1 (:user-id s)))) :done)
```

- `(never p)`: no run meets `p`. `(never a b)` is `b` never after `a`.
- `(always p)`: every step a run enters meets `p`.
- `(once p)`: every run meets `p`.
- `(before a b)`: no run meets `b` without having met `a` first.
- `(after a b)`: every `a` is followed by a `b`, on every run that
  finishes.
- `(leads-to a b)`: as `after`, and the run must get there: where a loop
  may avoid `b` for ever, the graph can't keep it, and its law walks
  runs, where one that goes round until `:depth` is inconclusive.

An event names points of a run: a step, entering it (`fetch-profile`);
a step's outcome, `:fetch-profile/found` (for a nested spec,
`:app.payment/paid`); an outcome in `:out`, the run ending there
(`:done`); `(or e ...)`; `(e pred)`, where `pred` holds of the value
there (the step's input, the value an outcome passes on, or the value
the run ends with); and `(fn [v] ...)`, any point whose value meets it.
A predicate is a fn form or the name of a spec fn, as for `outcomes`.

A pattern takes a scope as its last argument: `(globally)`, the
default; `(before r)`, the part of a run before its first `r`, counted
only if `r` comes; `(after q)`, from the first `q` on; `(between q r)`,
each part from a `q` to the next `r`, counted when `r` comes; and
`(after q :until r)`, the same, counted also when no `r` comes.

**What the graph decides.** writ first runs each pattern over the graph
alone, a predicate taken to be either true or false wherever it is
asked. A pattern no path of the graph breaks holds, and the report
notes it; it is no law, but it is an obligation. One that every way to
an edge breaks, whatever the values, is a static error with the run,
since the edge's own law says some input takes it:

```
pattern `signup#never`, (never :error (after :validate-session/authorized)), is broken by the graph whatever the values: parse-request :ok -> validate-session :authorized -> fetch-profile :not-found -> :error
```

**What the values decide** is a law, `g#kind` (`g#kind.1`, `g#kind.2`,
... with more than one of a kind). Where the steps a run may break the
pattern at compose from `:in`, as the step laws do, the law runs each
path from `:in` with the pattern's monitor beside it, made when the law
is: a predicate becomes a test of the value, and the law asks that no
edge on the path breaks the pattern. It names the target's fns and the
spec's predicates only, so writ may prove it and the kernel can check
it. Where a loop that changes its value, or a nested spec, leads to such
a step, or `leads-to` may wait round a loop, the law walks runs from
`:in`, at most `:depth` steps, and is only tested; the report says
which. A law that fails shows the run its input takes:

```
law `signup#after` fails for
  in = {:request {:token "", :user-id 1}}
  every run must meet (after (validate-session (fn [s] (pos? (:user-id s)))) :done), and one does not
  the run: parse-request :ok -> validate-session :unauthorized -> :error
```

The verdict on a walked run has three values. A run that finishes
holds the pattern or breaks it. A run cut off at `:depth` is decided
only if every way it could go on agrees: one that has already met
`(never p)`'s `p` breaks it, one still waiting on `leads-to`'s second
event is `:inconclusive`, which fails, and is never a pass:

```
law `spiral#leads-to` is inconclusive: the run from {:n -1} took 50 steps without reaching an outcome in :out, at step `circle` (raise :depth or check for a loop)
```

Where the steps call each other, a run is not a walk of the graph:
what the graph decides still holds, and the rest are not checked, with
a note. The plan lists each pattern and how it is checked.

### The plan and the diagram

`(spec/plan 'my.spec)` prints a behaviour graph from what the check
reads, and runs nothing: the interface; each step, with the fn or spec
it binds to, where each outcome leads, how its outcomes are read (the
tags its code returns, `outcomes` predicates, types, or computed and so
left to the laws), the keys it reads and its frame per outcome (see [The
data chain](#the-data-chain-and-frames)), and the laws it gets, each with what it says and
whether it is composed from `:in` (so it may be proved) or walks runs
(so it is only tested), and why; the routing (a driver, the steps
calling each other, both, or nowhere) and the routes it leaves to laws;
the temporal patterns, and whether each holds over the graph, is a law
composed from `:in`, or walks runs; the loops in the graph and in the
routing code, and how each is shown to stop; and the static errors, if
any. With no code yet it shows the
graph alone. For the ticket graph routed by a loop over its state:

```
behaviour graph `ticket-state`
  in: {:seat Int, :paid Int}
  out
    :booked   Any
    :refused  Any
  steps
    reserve  fn `reserve`, the first step
      :held -> pay
      :taken -> :refused
      outcomes: the tags its code returns, :held and :taken
      laws over :in, composed, so they may be proved
        ticket-state:reserve        every result is in one of its outcomes, :held or :taken
        ticket-state:reserve:held   some input gives :held
        ticket-state:reserve:taken  some input gives :taken
    pay  fn `pay`
      ...
      laws over what reserve passes on, composed from :in (1 path), so they may be proved
      ...
  routing: the driver `run`, found by its name; every edge is a route it takes, and it takes no other
  loops
    `run` loops over its states, which bound it: no path through it comes back to a state, so it stops
```

`(spec/mermaid 'my.spec)` draws a behaviour graph as a mermaid
`stateDiagram-v2`: each step a state, each edge labelled with its
outcome, each `:out` outcome a final state, and a nested spec a
composite state holding its own graph.

### Steps that run at once

`(all a b ...)` as an edge's target starts its steps at once; `(join a b
...)` is the step that waits for them. `(any a b ...)` races them: the
run goes on from the first to finish, by that step's own edges.

```clojure
(graph
  start                          {:ok (all fetch-user fetch-orders), :bad :failed}
  (join fetch-user fetch-orders) {:ok render, :error :failed}
  render                         {:ok :done})
```

A step a join names has no edges of its own: each of its outcomes leads
to the join.

By default a join gives `:ok` when every step it joins gives `:ok`, and
passes on the vector of their values; else it gives the first other
outcome, in join order, and passes on that step's value. A combination
names each outcome by the outcomes of its steps, `_` for any:
`(join [a b] {:ok [:ok :ok], :partial [:ok :error], :error [:error _]})`,
and passes on the vector of values for every outcome.

The graph is checked when it loads: every branch an `all` starts must
reach its join (and only that join), each step it joins on its own
branch, no step reached from outside its branch, no branch leaving for
an `:out` outcome, and no join after an `any`. A branch of `all` runs
fns of the target, not nested specs.

Routing reads futures, `future-call`, `pmap`, `pcalls`/`pvalues`,
core.async `thread`/`go` with `<!!`/`<!`, and plain sequential calls the
same way: how the code schedules the steps is read away, and what it
does with their results is checked against the join. Code that passes on
both values where the join can give `:error` with one step's value, or
swaps them, is refused. `alts!!` over a vector of channels is read as a
race, the code going on from each step in turn, and so are futures that
deliver to one promise and a deref of it:

```clojure
(let [answer (promise)]
  (future (deliver answer (mirror-a v)))
  (future (deliver answer (mirror-b v)))
  (let [[o v] @answer] ...))
```

That is read as a race only when nothing else can happen: the promise
is a `let`'s, every delivery is the whole of a future (or core.async
`thread`/`go`) that is a binding or a statement of the `let`, and it is
derefed once, plainly, after every delivery. A promise delivered to
outside a future, derefed twice or with a timeout, or passed elsewhere
is effect code, and refused as before. A deref with a timeout is never
read as the value it waits for.

A join is read in a driver, or in the step whose edge starts its steps
where the steps call each other: that step calls each step it joins,
and then either calls the step after the join with what the join passes
on, or returns `[o value]` tagged with the join's outcome `o`, ending
the run where the graph sends it (`profile_page_steps.clj`). What it
passes on is held to the join as a driver's is, the join's edge laws
are read off its code paths, and the steps after the join compose
through its call of them. A step must start every step an `all` or
`any` on its edge names.

The laws of the steps after a join compose from `:in` through each
branch, run one after another, and their results combined, so the kernel
route can prove them; the order the branches run in does not change what
pure steps give. Walked runs fan out over `any`, one run per step that
may finish first. A temporal pattern in a graph with steps at once is
read on every order the branches may run in. Statically, over the
interleavings of the graph. As a law, composed from `:in` as in a graph
without them: each branch runs once on the fork's value, every way
through it, and the monitor is stepped over every merge of the
branches' positions that keeps each branch's order, then the join's
outcome; for `any`, each step as the first to finish, over every order
of the steps it may have started by then. The law names the steps and
the predicates only, so writ may prove it and the kernel can check it.
Past 512 merges, or for an `any` of more than 4 steps, the law does not
spell the orders out one by one: it names the monitor at each point the
branches may have got to and shares it between the orders that get
there, so it grows with the branches' positions, not their orders, and
may still be proved (`fan_out_spec.clj`, three branches of two steps,
34650 orders; `race5_spec.clj`, a race of five). Where a branch loops,
has more paths than the composer takes, or the shared points pass 4096,
the law walks runs instead (tested only). A walked or recorded run is
read on every order of its branches, explored by where each branch has
got to rather than listed, so no order is left unread. A failure shows
one breaking order.
`plan` and `mermaid` show forks, races and joins.

### State the steps share

Steps that keep state in atoms, refs or volatiles declare them with
`vars`, a map of each var of the target to the shape of its value. The
graph's state is then the step, the value it was given and the vars,
as a TLA+ spec's state is its variables:

```clojure
(ns shop.drawer-spec
  (:require [writ.spec :refer [spec graph vars ensures changes at]]))

(spec shop.drawer {:in {:kind Keyword, :amount Int} :out {:done Any, :rejected Any} :entry ring})

(graph
  classify  {:sale take-cash, :refund give-cash, :bad :rejected}
  take-cash {:paid :done}
  give-cash {:refunded :done, :short :rejected})

(vars {cash Nat, sales Nat})

;; of four arguments, an ensures relates the vars before (v) and after (v')
(ensures take-cash {:paid (fn [s s' v v'] (and (= (:cash v') (+ (:cash v) (:amount s)))
                                               (= (:sales v') (inc (:sales v)))))})

;; a frame names the vars the step may update as well as the keys
(changes take-cash {:paid [:drawer cash sales]})
(changes give-cash {:refunded [:drawer cash], :short []})

;; of two arguments, an at reads the vars as the step is entered
(at give-cash (fn [s v] (pos? (:amount s))))
```

- writ reads, through the call graph, what each step reads and updates
  of the vars (quint's effect modes: pure, view, action). A step that
  updates a var twice is read in order, as one step that composes the
  updates. Code it cannot read that way (a var passed as a value, a
  watch, a loop or a fn literal that touches a var, an agent) is named
  in the report; its laws are still tested, but the kernel route does
  not check them.
- Every law ranges over the vars too: they are drawn from their shapes,
  set for the law's run, and put back after, so a check leaves the
  program's state as it found it. Each step that may update a var gets
  `g:step:vars`, that it leaves each var of its shape.
- A frame that leaves out a var the step's code updates is a static
  error; one per outcome leaves the var to the law. A var the target
  holds and `vars` leaves out, a name that is no reference, or a value
  not of its shape is an error too.
- Each var must be a cell of its own, which only the ops on it change:
  a reference with a validator or a watch (one added as the namespace
  loads counts), two vars holding the same reference, or a reference
  inside a var's value is refused, by the static check, the kernel
  route and a recorded run's replay alike. A step that changes state
  the vars do not name (an atom elsewhere, even one a var aliases) is
  read as touching the vars in a way writ cannot say.
- With `{:kernel true}` a law over the vars is stated of the code
  rewritten to pass the vars as a map (`(f x st)` gives `[value st']`)
  and checked by writ's kernel like any other; what the rewrite cannot
  model is refused, so the law keeps writ's status.
- Steps at once: where two branches of an `all` share a var only to
  read it, laws over one interleaving of the branches hold of every
  interleaving. Where one updates a var another reads or updates, those
  laws are refused, and the model check, the ranks and action properties
  take every interleaving of the branches' steps instead. A step an
  `any` races may update no var, and a fork whose steps touch the vars in
  a way writ cannot read is refused.
- A loop whose steps pass their input on unchanged but update a var
  does not count as passing its state on: the steps on it range over
  every round.
- `writ.run` records the vars at each step (named in the trace's
  `:vars`, each a symbol key of a step's states), and `recorded` holds the vars' laws to those values and
  replays a step that only updates declared vars, with the vars set as
  they were when it was entered, rather than skipping it as effect
  code.

### Events from outside: on

A graph so far says what the code does. A system also waits on things
it does not choose: a courier collects a parcel, a customer cancels, a
process asks for a lock. `on` declares them, the way a TLA+ spec's Next
is a disjunction of actions, each a guard and an effect:

```clojure
(ns shop.courier-spec
  (:require [writ.spec :refer [spec graph on never before]]))

(spec shop.courier
  {:in  {:items Int}
   :out {:delivered {:items Int, :courier Keyword, :shipped Bool}
         :refused Any, :cancelled Any}})

(graph
  pack  {:packed await, :empty :refused}
  await {:collected ship, :lost :refused}   ; a wait step: no fn, only events
  ship  {:shipped :delivered})

(on await
  {:collected {:with {courier #{:post :van}}
               :by   (fn [v {:keys [courier]}] (assoc v :courier courier))}
   :lost      {:when (fn [v] (> (:items v) 10))}})

(on [pack await] {:cancel :cancelled})     ; from a set of steps; :any for all

(never (ship (fn [v] (nil? (:courier v)))))
```

`(on from {:with {p set}}? {event target-or-spec})`, `from` a step, a
vector of steps or `:any` (statecharts' root-level `:on`). An event is
`{:to :when :by :with}`: `:to` where it leads (an outcome of `:out` or a
step), `:when` its guard, a fn of the value (and of the parameters),
`:by` what it passes on, `:with` its parameters, each drawn from a set:
`#{...}`, `(interval a b)`, `(cross s t)`, `(powerset s)`, `(maps-of s
t)`, `Int`, `Nat`, or a `(fn [v] set)` of the state, quint's `nondet x
= S.oneOf()`. An `on`'s own `:with` is drawn once for all its events,
as quint's `nondet p = procs.oneOf(); any { a(p), b(p) }`.

A step whose every outcome is an event of an `on` naming it, with no
`:to`, is a wait step: it has no code, and the graph's row says where
each event leads. An event at a step with code is one more action
there: the run takes the step's code or the event. A header with `:out
{}` is a spec whose runs never end, as a TLA+ spec's do; its `:in` may
be a literal state (`{:at :idle :entries 0}`), quint's `init`.

The check adds:

- `g:step:event`, some input's run takes the event there (witnessed);
- `g#deadlock`, when the graph has wait steps: no run reaches one where
  no event is enabled (tested);
- the patterns over runs the environment moves: for each input every
  state a run reaches is searched, breadth first, when every parameter
  is drawn from a set of at most 100 values and there are at most 20000
  states, and a failure shows the shortest run; otherwise 16 runs per
  input are sampled, each event chosen as quint's simulator chooses
  (`any` shuffles the actions and takes the first enabled, `oneOf`
  retries other values when the body is false). Both are tested, not
  proved. The steps' own laws stay proved where they were; a step an
  event leads to has what reaches it sampled from runs, so its laws are
  walked.

`writ.run` takes `:env`, a fn of `{:step :value :events}` giving nil
(the step's code runs) or `[event params]`, checked against the `on`
(the event is there, its parameters are in their sets, its guard
holds), or `:simulate` with a `:seed`. The trace marks an event
`:env true` with its `:with`. `recorded` checks the same of each event
a run holds, and that what it passed on is what `:by` makes; it does
not replay an event. `plan` lists the events under `environment`;
`mermaid` labels an event's edge `(event)` and a wait step `(waits)`.

### Invariants by induction

`invariant` says what holds in every state a run reaches: the value a
step is entered on, the vars, and the value a run ends with in an
outcome of `:out`. It is proved by induction over the graph, so a loop
that runs a thousand times is covered by one law per transition:

```clojure
(ns writ.spec-demo.inv-tick-spec
  (:require [writ.spec :refer [spec graph vars invariant ann]]))

(spec writ.spec-demo.inv-tick {:in {:n Int} :out {:done Any, :refused Any} :entry count-down})

(graph
  start {:go tick, :bad :refused}
  tick  {:more tick, :stop :done})

(vars {total Nat})
(ann tick [{:n Int} -> Any])

;; of every step entered: of the value, (fn [s] ..), or of it and the vars, (fn [s v] ..)
(invariant even-total (fn [s v] (even? (:total v))))
;; per position: steps, and outcomes in :out
(invariant counting {tick (fn [s] (<= 0 (:n s)))})
;; not inductive alone: proved over its conjunction with even-total
(invariant never-three (fn [s v] (not= 3 (mod (:total v) 4))) :by [even-total])
```

- The obligations, one law each: `g#invariant:name:init`, that the first
  step's inputs, with the vars as the target's source gives them
  (`(def total (atom 0))`), meet it; and `g#invariant:name:step:outcome`
  for each transition into a position it claims, that from any value and
  vars meeting it (and its `:by`) at the step, the transition reaches a
  state meeting it. A fork has one per branch, a join one for the whole
  join from the fork's source, an `any` one per step it races, and a
  nested spec one over every value of the outcome's shape its interface
  gives. `:by` names other invariants of the spec, or predicates.
- `g#invariant:name` runs the graph from generated inputs, within
  `:depth` steps, and checks every state the run enters. It finds a real
  violation; the obligations prove the rest.
- A failing obligation is a counterexample to induction: a state that
  meets the invariant, from which the transition breaks it, which no run
  is shown to reach. The report shows it as a trace (`:meta {:source
  :induction :kind :cti :reachable :unknown}`) and says to strengthen it
  with `:by`. A failing runs law is a real violation, shown as the run
  (`:kind :violation :reachable true`). The report's `:invariants` gives
  each one's verdict: `:proved`, `:tested`, `:not-inductive`,
  `:violated` or `:unproved`.
- With `{:kernel true}`, writ's kernel checks that the obligations make
  it an invariant of every reachable state: Quint's `holds%`, over
  Veil's reachable states (`writ.lean.reachable`). It is kernel-checked
  only when each obligation is as well; otherwise the report names the
  ones that are not.
- The induction is over the graph's transitions, so it says something of
  the code only if the code takes those and no other. An invariant is
  `:proved` only when its obligations are and so are the routing laws it
  rests on (a step giving only its outcomes, `#route`, `#cases`,
  `#loop`, `#same`, `#passes`); the summary lists them. A tested one, or
  a spec with no `:entry`, makes it at most `:tested`; a failed or
  unreadable route, or a driver that updates a var outside the steps,
  leaves it `:unproved`.
- What it cannot state it leaves unproved, saying why: a step with no
  type to range over (give it an `ann`), a nested spec in a spec with
  vars, a fork whose branches update the vars.
- An event from outside (`on`) is a transition too,
  `g#invariant:name:step:event`: for every value of its parameters, each
  drawn from its set, where its guard holds, what its `:by` makes meets
  the invariant. A wait step has no fn, so `(ann wait [State -> Any])`
  gives the type its states range over. An event drawing from `Int` or
  `Nat`, or a spec with vars, leaves the invariant unproved. Veil's lock
  (`safe`), semaphore (`mutex` by `freeWhenEmpty`) and ballot are ported
  this way (`test/writ/spec_demo/*_inv_spec.clj`).

### Invariants by model checking

An invariant that is true of every run but not inductive, such as Quint's
`lockMutexOnly`, fails induction. `model-check` proves it another way: it
searches every state the runs reach, then checks that set as the
inductive invariant.

```clojure
(ns writ.spec-demo.two-phase-mc-spec
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.two-phase :as tp]))

;; spec, graph and `on` events as in two_phase_spec.clj, then:
(invariant consistent {system (fn [s] (not (and (some #{:committed} (vals (:rm s)))
                                                (some #{:aborted} (vals (:rm s))))))})

(model-check {})
```

- The search runs in Jolt and is untrusted, as proof search is. It is a
  breadth-first search over the graph's transitions. Each step runs its
  code, and each `on` event runs with every value its parameters draw.
  The vars are part of the state. It starts from the first step entered
  on each value of `:in` (or on `:inputs`), with the vars set to their
  initial values. Options:
  - `:constraint`: Quint's state constraint. It is `(fn [s] ..)`,
    `(fn [s v] ..)`, or a map of them by step.
  - `:max-steps`: Quint's `--max-steps`.
  - `:max-states`: a cap on the number of states.
  - `:chunk`: how many states each certificate law covers. The default
    is 64.
- Each invariant gets one of these verdicts:
  - `:violated`: a reachable state breaks it. The report gives the
    shortest run to that state as a writ trace. Before the run is
    reported, every move is replayed against the spec: an event by its
    `on`, a step by running its code again.
  - `:inconclusive`: the search was cut short, by a bound or by a
    constraint that left out a successor. The invariant holds of every
    state the search saw.
  - `:proved` or `:tested`: the search saw every state, and the laws of
    the certificate hold. The certificate laws are `g#model:inv:..`,
    which are #104's obligations with the invariant strengthened by
    membership in R. There is one law for the first step over its type,
    and one per transition and chunk of R, an `every?` over the chunk.
    With `{:kernel true}`, the kernel checks each law by evaluation
    (`rfl`) and checks that together they give `holds%` over the same
    transition system as the induction. The verdict rests on the routing
    laws exactly as the induction's does.
  - `:unproved`: a fork, a nested spec, a law that failed, or a search
    with nothing to start from. The report says which.
- A search started from `:inputs` says nothing of the first step's other
  inputs, so its verdict is at most `:tested`.
- The report's `:model-check` gives the state count, Veil's metrics
  (`:distinct-states`, `:states-found`, `:diameter` and per-action
  `:states-generated`), how the search ended, and deadlocks as traces.
- Each part is ported from Quint (Apache-2.0, Copyright 2022 Informal
  Systems): the state constraints, the bounds and the metrics from its
  Veil model checker, and the certificate from Veil's
  `invariant_of_inductive`. `test/writ/spec_demo/*_mc_spec.clj` holds the
  ports. two_phase_commit_ok gives Veil's 288 states and its per-action
  counts (writ also counts the state before `init`, so 289). The bug
  version gives Veil's violation, a commit and an abort.
### Fairness and liveness: temporal

`temporal` states what every behaviour eventually does, with TLA+'s
meaning as Quint gives it: a behaviour is an infinite sequence of
states (a step entered with a value, or an outcome in `:out` it ended
in), each the one before's successor by a step's code or an `on` event,
or the same state again. Any state may stutter forever unless fairness
forbids it, so a property that needs progress names the fairness it
assumes:

```clojure
(ns writ.spec-demo.quint-leads-rank-spec
  (:require [writ.spec :refer [spec graph ann fair temporal]]))

(spec writ.spec-demo.quint-leads-rank {:in {:n Int} :out {} :entry count-round})

(graph
  init {:ready tick}
  tick {:next tick})

(ann tick [{:n Int} -> Any])

;; every property assumes these: WF of the init step
(fair :weak init)

(temporal zero-leads-to-two
  (leads-to (fn [s] (= 0 (:n s))) (fn [s] (= 2 (:n s))))
  ;; this one's own fairness: WF of a step, an event, or an or of them
  :fair [[:weak (or init tick)]]
  ;; and its proof: a rank, a natural number, that no step raises, that a
  ;; step of :via lowers, within a region the behaviour stays in until q
  :via (or init tick)
  :within (fn [s] (contains? #{0 1} (:n s)))
  :rank {init (fn [s] 2) tick (fn [s] (- 1 (:n s)))})
```

- Formulas: `(eventually q)`, `(leads-to p q)`, `(infinitely-often q)`
  (or `(always (eventually q))`) and `(always p)`. A predicate is a step
  (the run is at it), an outcome in `:out`, `(fn [s] ..)`, `(step pred)`,
  `(or ..)`, `(and ..)`, `(not ..)` or `(enabled a)`.
- Fairness is `:weak` (WF: an action enabled from some point on is taken
  infinitely often) or `:strong` (SF: one enabled infinitely often is).
  An action is a step (its code), an event `:e` (from any wait step),
  `[step :e]`, or `(or a b ..)`. A step that leaves the state as it was
  is no step of the action, so a no-op's fairness forces nothing. `(fair
  :weak a)` holds for every property, and so does an event's own,
  `{:when .. :by .. :fair :weak}` in its `on` map.
- `g#temporal:name` searches every state the fair behaviours reach from
  each input (each event with every value of its parameters), as TLC and
  Veil's checker do. A fair lasso that breaks the property is a real
  failure: the law's run is the lasso (`:meta {:source :search :kind
  :lasso :reachable true}`, `:loop` the index of the state it returns
  to). None, within the 1000 states searched from an input, leaves it
  tested, never proved.
- With `:rank` it is proved by Quint's rules (`wf1_inv`,
  `leads_to_by_rank`, `eventually_of_leads_to_not`), one law per
  obligation: `g#temporal:name:rank:t` and `:fair:t` per transition,
  `:enabled:pos` per position, `:within:pos` when it gives a region. The
  kernel checks that they make the property hold of every fair behaviour
  (`writ.lean.temporal`), and it is `:proved` only when every obligation
  is, and the routing laws it rests on, as an invariant's induction. The
  report's `:temporals` gives each one's verdict: `:proved`, `:tested`,
  `:violated` or `:unproved`, with the reasons.
- What a rank cannot state leaves it unproved, saying why: a fork, join
  or nested spec, a spec with vars, `(enabled a)` in its predicates, a
  position with no type, no fairness, or several and no `:via`. The rank
  ranges over every value of a position's type, not only reachable ones.

An action property, TLA+'s `[][A]_v` (quint's `always(A.orKeep(v))`),
relates each step's state before to its state after:

```clojure
;; quint's ewd840 NeverChangeColor, [](color' = color)_vars
(temporal never-change-color
  (always-action (fn [s t] (= (:color t) (:color s))) :keep [:active :color :tpos :tcolor]))
```

- Every step meets A, or leaves the view as it was (a stutter). The view
  is the value's entries under `:keep`'s keys, or `(fn [s] ..)` of the
  value; without `:keep` it is the whole state, the position and the
  value. A is `(fn [s s'] ..)` or a fn's name; an outcome in `:out` is
  read by the value the run ended with. The view is compared with `same`,
  so a NaN left as it was is a stutter; where A compares a whole next
  state, compare with `same` too, `(fn [s t] (same t (next-state s)))`: a
  state may hold keys its type does not name, and `=` is false of a NaN
  under one.
- In a spec with `vars` the state carries them: A may read them,
  `(fn [s s' v v'] ..)` with the vars before and after the step (as an
  `ensures` of four), the view may, `(fn [s v] ..)`, and the whole state
  is the position, the value and the vars. Other temporal properties are
  not yet built for a spec with vars.
- `g#temporal:name` searches for a step that breaks it, fairness aside;
  the law's run ends with that step, its two states in `:meta :breaks`
  (and the vars in `:breaks :vars`). Where the spec asks for a
  `model-check` whose search saw every state, the search from an input is
  that search's graph, however many states it has; else a search of its
  own stops at 1000 states and leaves the law tested within that bound.
- It is proved by induction: `g#temporal:name:keep:t` (the step keeps
  the type) and `:act:t` (from the type, and the invariants `:invariant`
  names, the step meets `[A]_v`) per transition, and the kernel's check of
  the composition (`writ.lean.action`). A spec with `model-check` proves
  it by the reachable set instead, `g#model:temporal:name:t`.
- `(=> (eventually (always-action A ..)) (eventually p))`, or with
  `(infinitely-often p)`, is a liveness property with `◇□[A]_v` as its
  premise: a fair lasso whose loop takes only steps that meet `[A]_v`
  breaks it. With `:rank` it is proved as `(eventually p)` or
  `(infinitely-often p)` would be, but its `:rank:t` and `:fair:t`
  obligations range only over steps that meet `[A]_v`: from the point the
  premise holds on, every step does (`writ.lean.action-live`).

`(infinitely-often (must-change A v))`, also `(always (eventually ..))`,
is TLA+'s `[]<><<A>>_v` (quint's `always(eventually(A.mustChange(v)))`):
a step that meets A and changes the view happens infinitely often.

```clojure
;; quint's actionProperties.qnt notes, WF_vars(Machine) => []<><<Machine>>_x
(temporal machine-infinitely-often
  (infinitely-often (must-change (fn [s t] (machine? s t)) [:x]))
  :fair [[:weak :machine]])
```

- The view is as for `always-action`, without one the whole state.
- `g#temporal:name` searches for a fair lasso whose loop takes no
  `<<A>>_v` step. In a spec with `model-check` the same search also runs
  over the model check's graph, every state reachable from every input;
  finding no lasso there still leaves it tested.
- With `:rank` (and `:via` to pick the fair action H) it is proved:
  `:rank:t` (every step is an `<<A>>_v` step or raises no rank), `:fair:t`
  (an H step that changes the state is one, or lowers the rank),
  `:enabled:pos` (H is enabled at every position) and `:keep:t`. The
  kernel checks the composition, `Writ.Action.recurrent_by_rank`. H must
  be enabled at every position, the first step's included.

### Running the graph: writ.run

`writ.run` is an executor for code that would rather not write routing.
`(writ.run/run 'shop.tickets resources order)` loads the spec of
`shop.tickets` (as a nested step is found) and follows its graph from
the first step: it calls each step on what the edge before it passes
on, reads the outcome as the check does (a tagged result, `outcomes`
predicates, a state), takes that outcome's edge, and returns `[outcome
value]` when the run reaches an outcome in `:out`.

```clojure
(ns shop.tickets
  (:require [writ.run :as run]))

;; reserve, pay and issue as in the worked example

(defn sell [order]
  (run/run 'shop.tickets nil order))
```

- A nested spec is run as a step, by its own graph.
- `(all a b)` starts each branch in a future and the join combines
  their outcomes as the spec says; `(any a b)` races its steps and goes
  on from the first to finish.
- A loop goes round until it leaves; `:depth` caps the steps of a run
  (no cap by default), and a run past it stops with an error.
- A step whose result is tagged with an outcome that has no edge, or
  is in none of its outcomes, stops the run with an error naming the
  step and the result:
  `` step `pay` of shop.tickets returned [:lost {}]: outcome :lost has no edge in the graph, whose edges from it are [:paid :short] ``.
- Steps stay one-argument fns, so the check reads them as it reads any
  step. `resources` (a connection, a clock, a config) is bound to
  `writ.run/*resources*` while the run is, in its futures too.

A routing check finds the fn that calls `writ.run/run` with the target
and reports that the routing is the graph; nothing is read from it.
Nothing in writ requires `writ.run`, and a spec never asks for it.

**Traces.** Every run makes a trace. It rides on the result,
`(writ.run/trace-of r)`, and is given to the `:record` option, a fn,
else to `writ.run/*record*`. A trace is in writ's one trace format
(below), the same one a failing law's run and a recorded run are in.

`(writ.run/record-runs "test/runs/tickets.edn" #(run-the-app))`
appends every run the thunk makes to an EDN vector, for `recorded`
(see [Recorded calls](#recorded-calls)) to hold to the spec. A run
written by hand, or by code that routes its own graph, in the same
format is checked the same way.

### The trace format

Wherever writ shows or reads a run of a behaviour graph, it is one EDN
value, `writ.trace`: a run `writ.run` made, the run a failing law's
counterexample takes (a law result's `:run`), the path through the
graph that breaks a pattern whatever the values, the loop a `leads-to`
may wait round forever, and the runs a `recorded` file holds. Its shape
is that of the Informal Trace Format Apalache and Quint write, in EDN
rather than JSON, so values keep their own types and need no encoding:

```clojure
{:writ/trace 1
 :meta {:source :writ.run, :kind :run, :target shop.tickets,
        :in {:seat 5, :paid 60}, :end [:booked {:seat 5, :receipt 60}]}
 :vars []
 :states [{:kind :step, :step reserve, :value {:seat 5, :paid 60}}
          {:kind :outcome, :step reserve, :outcome :held, :value {:seat 5, :paid 60}}
          {:kind :step, :step pay, :value {:seat 5, :paid 60}}
          {:kind :outcome, :step pay, :outcome :paid, :value {:seat 5, :receipt 60}}
          {:kind :end, :out :booked, :value {:seat 5, :receipt 60}}]
 :loop nil}
```

A state is a step entered (`:kind :step`), the outcome it gave
(`:kind :outcome`), the outcome of the spec the run ended in
(`:kind :end`, `:out o`), or `{:kind :par :branches [[state ...] ...]}`,
the branches of an `all` or the steps an `any` raced. A join's outcome
follows its branches as `{:kind :outcome :step a&b :outcome o}`; a
nested spec's outcome carries its own run's trace as `:nested`, and
where `passes` makes what an edge hands on, `:own` is the step's own
value. `:value` is the value there, left out where the trace keeps none:
the `:digest` option of `writ.run/run` maps each value kept (to a hash
or an id, say) and the meta then says `:digested true`; `:digest :none`
keeps none. A step that throws, or a run past `:depth`, is recorded
with `:error` in its meta and no `:end`.

`:vars` names the state variables a trace's states carry, each a key
of the state (a symbol, so it never meets a field), as ITF keeps them:
`writ.run` names a spec's `vars` there and puts their values on each
step's states, `{:kind :step :step take-cash :value .. cash 100 sales 0}`.
`:loop i` makes the trace a lasso: the states from index `i` on repeat
forever. `:meta` says what the trace is of: `:source` (`:writ.run`,
`:walk`, `:graph`), `:kind` (`:run`, `:counterexample`, `:path`,
`:lasso`), `:target` or `:spec`, `:law`, `:pattern`, `:in`, `:end`,
`:error`, `:digested`, `:depth` and `:cut-off`.

`writ.trace/problems` says what is wrong with a value as a trace,
`writ.trace/read-traces` reads them from EDN text and refuses one that
is not, and `writ.trace/show` reads one as a report prints it:
`reserve :held -> pay :paid -> :booked`, steps at once as
`[a :ok | b :ok]`, a lasso's loop after `then forever:`. A recorded file
may still hold runs in the shape `writ.run` wrote before the format,
`{:run target :in x :trace [{:step s :v x} ...] :end [o v]}`; they are
read as they were.

### Which code does a step

A step is the target's fn of its name. Where the code calls it something
else, or does it in several fns, `step` says so:

```clojure
(step hold reserve)
(step charge [price settle])   ; charge is (settle (price s))
```

Each name is a fn of the target, or of another namespace through the
spec's aliases; each fn is given the one before's result. The step is
then read and checked as a fn step: its outcomes are read from the code
of `(settle (price s))`, a driver's call `(settle (price held))` is read
as a call of `charge`, and every law of the step runs that call, so it
is tested and proved over the real fns (`ticket-counter-spec`). The fns a
step maps to need no `ann`. A step the target defines a fn for cannot be
mapped.

Code with no fn per step, one fn that moves the program's state, names
that fn with the header's `:step`, and a step may then be a state, a
predicate of it:

```clojure
(spec app.gate
  {:in   {:phase Start, :coins Nat, :pushes Nat}
   :out  {:done Any}
   :step turn})

(graph
  locked   {:coin unlocked, :empty :done}
  unlocked {:push locked})

(step locked (fn [s] (= :locked (:phase s))))
(step unlocked (fn [s] (= :unlocked (:phase s))))
```

The step is `turn` on a value in its state, and its outcomes are the
states it lands in: an edge to a step that is a state is taken when the
result is in that state, and the one edge to `:out` when it is in none
of the graph's states (several edges to `:out` take `outcomes`). So the
step's laws are the design's refinement check: `gate:locked`, every move
of `turn` from a locked gate is an edge the graph has; `gate:locked:coin`,
each edge is one `turn` makes; `#cases`, no result is in two states; and
`gate:locked:at`, what reaches the step is in its state. A run round
the loop composes from the loop's root, as for any step (`gate-run-spec`).
`plan` shows each step as its state and the fn that steps it.

### Cutting a graph in two

`(spec/split 'my.spec)` proposes where a graph that has grown can be
cut: each part that one step dominates (every run into it passes that
step first) can be a nested spec, its outcomes the edges that leave the
part, and the outer graph names it as one step. Each proposal has the
nested spec's text, with the `:in` writ infers for what reaches the
entry, the outer graph's new rows, the step laws, outcomes and patterns
that name a moved step, and what is left to do: moving the steps' code
into the nested spec's namespace, and calling its entry where the code
called the step. `split` writes nothing. A part with a fork or a join in
it is not proposed.

### Still to come

What the design in
`docs/superpowers/specs/2026-12-10-behaviour-graph-dsl.md` leaves for
later: a measure for `leads-to` over a loop, and a `split` that moves
the code as well as the spec. A spec without `:in` or `:out` has a graph
whose states are types or values (see [The state graph](#the-state-graph)).

## An example

A fn whose meaning is a property of its result, a sort say, is
specified with an `ann` and laws. The implementation:

```clojure
(ns my.sort)

(defn insert [x xs]
  (if (seq xs)
    (if (<= x (first xs))
      (cons x xs)
      (cons (first xs) (insert x (rest xs))))
    (list x)))

(defn isort [xs]
  (if (seq xs)
    (insert (first xs) (isort (rest xs)))
    ()))
```

The spec:

```clojure
(ns my.sort-spec
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec my.sort {:require :proved})

(ann insert [Nat (List Nat) -> (List Nat)])
(ann isort  [Unsorted -> Sorted])

;; insert works on any list, and keeps a sorted one sorted: that is a step
(ann insert [Nat Sorted -> Sorted])

(defn ascending? [xs]
  (or (empty? xs) (apply <= xs)))

;; the problem's states: a list goes in, a sorted list comes out
(refine Unsorted (List Nat))
(refine Sorted [xs (List Nat)] (ascending? xs))

(graph {:name sorting})

(defn occurrences [x xs]
  (count (filter #(= x %) xs)))

;; the anns already say a sort puts its input in order; it also
;; keeps every element, duplicates included
(law permutation (forall [x Nat, xs (List Nat)]
                   (= (occurrences x (isort xs)) (occurrences x xs))))

;; and insert adds exactly one x
(law insert-adds (forall [x Nat, xs (List Nat)]
                   (= (occurrences x (insert x xs)) (inc (occurrences x xs)))))
```

The check runs with the rest of the tests. `(spec my.sort)` also defines
`writ-check`, a clojure.test test in the spec namespace that runs
`(spec/check 'my.sort-spec)` and fails with the report's message, so
`(clojure.test/run-tests 'my.sort-spec)`, or any runner that loads the
namespace, checks the spec. A runner that finds test namespaces by name
has to be told about the `-spec` ones: with Cognitect's test-runner that
is `-r ".*-(test|spec)$"`, with Kaocha `:ns-patterns ["-test$" "-spec$"]`.

`{:test {:seed 42 :trials 200}}` passes options to that check, and
`{:test false}` leaves the test out, for a spec that is meant to fail or
one a test checks by hand:

```clojure
(ns my.sort-test
  (:require [clojure.test :refer [deftest is]]
            [writ.spec :as spec]))

(deftest sort-meets-its-spec-as-tested
  (let [r (spec/check 'my.sort-spec {:require :tested})]
    (is (:ok r) (:message r))))
```

An ann from one declared type into another is a step of the spec's
state graph (the older form of a graph, see [The state
graph](#the-state-graph)), and each step is a law: `sorting:unsorted:isort` says every
list `isort` returns is `Sorted`, and `sorting:sorted:insert` that
`insert` keeps a sorted list sorted. Each step the graph names must also be taken,
by some input. If `insert` dropped a value equal to the head, the report
would read:

```
writ.spec: my.sort-spec against my.sort: FAILED

law `permutation` fails for
  x  = 9
  xs = [9 9]
  (occurrences x (isort xs)) => 1
  (occurrences x xs) => 2
  (shrunk from {x 9, xs [0 6 13 8 10 19 9 4 11 9 4 5 9 9 13 2 18]}, failing on test 20)
  (replay with {:seed 42})
```

A static failure stops the check before any law runs:

```
Writ: recursive call to `isort` does not descend: no argument is a
structurally smaller part of its own parameter (destructure it, or use
dec/rest/next of it under a test)
```

## Before the code

A spec is written first, so it is checked first. When its target has no
source yet, `check` checks the spec alone and says so: `no
implementation yet`, never `:ok`. Each type the spec names is drawn and
must conform (a refinement that starves, or a `{:build f}` that builds
values outside it, shows here); each example must fit its fn's signature
and `:requires`; each graph must be wired by the signatures; a behaviour
graph must pass the checks that need no code (its targets, every outcome
in `:out` reached, every step reached and able to finish, no spec
containing itself, its `outcomes`); each law must call the target. And each law that calls a fn on its own variables
is run at that fn's examples, the unwritten fns answering there and
nowhere else, so a law and an example that disagree are found before
anyone writes code to satisfy both:

```
writ.spec: shop.core-spec against shop.core: no implementation yet
  the spec alone: 2 types make values that fit them, 1 examples read, 1 laws run at the examples' arguments

law `the-price` contradicts the example (price 2) => 7
    (price q) => 7
    (* 3 q) => 6
    at {q 2}
```

## What a spec should say

Start from the problem, not the code. Ask what makes an answer right, and
write that down in the problem's own terms.

- **Characterise the result.** A sort's output is ordered and is a
  permutation of its input. Together those two laws are the whole meaning
  of sorting, and nothing else satisfies both.
- **Compare with a model.** When there is an obvious reference, say the
  code agrees with it: a search tree built from `xs` lists
  `(sort (distinct xs))`. The model can be slow or naive, because it only
  runs in the check.
- **Relate operations.** Say what the pieces do together: decoding an
  encoded value gives the value back, `insert` adds exactly one element,
  `pop` undoes `push`.
- **Keep invariants.** Say what every operation preserves: an ordered list
  stays ordered, a balanced tree stays balanced.
- **Use the spec's own vocabulary.** Measure results with helpers defined
  in the spec (`ascending?`, `occurrences`), never with the
  implementation's fns. A law that checks the code with the code is
  circular: if both are wrong in the same way, it still passes.

What a spec should not be:

- A list of examples. A law with no quantifier is fine as an anchor, but
  on its own it is only a test.
- A restatement of the types. `ann` already covers those.
- A restatement of the code, or a law that is true of anything. writ
  rejects these as vacuous.

writ enforces the last two points in the check:

- **Vacuous laws fail.** A law that calls no function of the target, or
  that `writ.norm` proves without looking at the implementation, holds for
  any code, so it says nothing about this code. Examples are
  `(= (isort xs) (isort xs))` and `(= (+ n 0) n)`.
- **Gaps fail.** Once every law holds, writ swaps each signed public
  function for well-typed stand-ins: a constant, an argument passed
  through, and the real result perturbed (reversed, missing its first
  element, one more, or another value of the return type). If some
  stand-in still satisfies every law, the spec does not pin that function
  down, and the report says which stand-in got through:

```
the spec does not pin down `isort`: every law still holds when it always returns ()
  or when it returns the real result without its first element
  State what `isort` must do, so that a law rejects this.
```

That report is what a spec with only the `sorted` law produces. Adding
`permutation` closes both gaps.

One more stand-in catches a spec made only of anchors. When every law
calls a function with the same argument fixed to literals, the laws say
what it does at those values and nothing else. The stand-in agrees with
the real function there and returns something different everywhere else.
For a classifier whose laws only mention the sentinels `-127`, `-2`, `-1`
and `0`, the report reads:

```
the spec does not pin down `classify-read`: every law still holds when it returns a different value whenever `n` is not one of -127, -2, -1, 0
  State what `classify-read` must do, so that a law rejects this.
```

The stand-ins are a fixed family, so a spec that rejects them all can still
be too weak. `{:adequacy :mutants}` adds mutants of each fn's own source:
the fn with one operator swapped (`<` for `<=`, `inc` for `dec`, ...), an
integer one off, or an if's branches swapped. A mutant must pass writ's
static check, so it is well-typed and terminates, and it counts only when
some input tells it apart from the real fn; one that no input tells apart
is the same fn, and never a gap. For `sign`, whose laws say what it does
at positive and negative `n` but not at 0:

```
the spec does not pin down `sign`: every law still holds when it has 1 for 0 in (cond (pos? n) 1 (neg? n) -1 :else 0), and it differs from the real fn on {n 0}
```

A mutant the samples do not tell apart is run again at the input that
shows it: each law that calls the fn on its own variables is run with
them set to that input. If one fails there, the mutant is rejected, and
the miss was the data's. A survivor is then a gap in the laws, and the
report says so: `and no law tells it apart, even run there`. writ seeds
the numbers in the code, the large ones too, so a threshold of 5000 is
tried at 4999, 5000 and 5001.

A spec may give examples beside its laws: `(example price [6000] 12000)`
says `(price 6000)` is 12000. It is checked as a law, `example:price:1`.
It also asks the other laws to pin `price` down there: a stand-in that
agrees with `price` everywhere but at 6000 must break one of them, or the
report says no law but the example says what `price` returns there. An
example is checked against the laws, not the laws against code written
by the same hand.

The stand-ins that change the real result change it the ways a mistake
keeps its type: a number one more or one less, a collection without its
first or last element or with one added, a record with one field changed.

Each law of the spec's own is also judged alone: one that tells none of
the stand-ins of the fns it calls from the real ones, such as a law that
says only `(every? nat-int? (isort xs))`, is named in the report. On its
own it holds of a constant answer too.

Passing this check is necessary for a good spec, not sufficient.

## Writing a spec

A spec namespace requires `writ.spec` and uses these forms.

- `(spec target.ns)` names the namespace it constrains. It comes first.
  In a namespace named for its target, `my.sort-spec`, `(spec)` or
  `(spec {:require :proved})` is enough: the target is `my.sort`.
- `(spec my.app "doc" {:in {...} :out {...}})` makes a behaviour spec,
  whose `(graph step {outcome next} ...)` maps each step's outcomes to
  the next step or to one of the spec's outcomes, and `(outcomes step
  {outcome pred})` says which outcome a plain result is. See
  [Behaviour specs](#behaviour-specs).
- `(ann f [A B -> R])` gives fn `f` its parameter and return types. Every
  public fn needs one: a public fn with no `ann` fails the check, since
  nothing would check it. Sign it if the plan has it, or make it private
  with `defn-` if it is a helper. A private helper that recurses over a
  collection needs an `ann` too, because writ has to know the collection
  is finite to accept the recursion.
- `(ann f [A -> R] {:requires (fn [a] ...) :ensures (fn [a r] ...)})`
  says more than the types: what the arguments must meet, and what the
  result meets given them. See [Signatures that say more](#signatures-that-say-more).
- `(refine Name [x Base] pred)` is a type: the values of `Base` where
  `pred` holds. See [Refinements](#refinements).
- An `ann` from one declared type into another, `(ann close [Open ->
  Closed])`, is a step of the spec's state graph, and a fn has an ann for
  each state it steps from; `(Or A B)` is a result in either.
  `(graph {...})` gives the graph's rules, its start and final states,
  `(never A B)` and `(before A B)` its paths, and `(at A pred)` what
  holds of a state. See [The state graph](#the-state-graph).
- `(data Name Ctor (Ctor2 FieldType ...) ...)` declares a datatype the
  target's values use. `(data Box [a] (Wrap a))` takes type parameters.
- `(law name proposition)` states a law.
- `(lawful f :order)`, `(inverse decode encode)` state the whole contract
  of a kind of operation in one form. See [Law families](#law-families).
- `(fails f :Tag (fn [a b] ...))` says exactly when `f` returns a failure.
  See [Declared failures](#declared-failures).
- `(rejects f (fn [...] ...))` names a wrong implementation the laws must
  tell apart. See [Rejected implementations](#rejected-implementations).
- `(brand Cents Nat)` is a type no other brand stands in for. See
  [Brands](#brands).
- `(calls f [g ...])` states exactly which fns `f` calls, and
  `(calls f {:through [g] :not [h]})` what it reaches. See
  [The call graph](#the-call-graph).
- `(calls f [param ...] [link link ...] ...)` states the path data takes
  through `f`. See [Data paths](#data-paths).
- `(graph {:step f} state {event state} ...)` states that a fn steps a
  state machine by a transition table. See [Graphs of values](#graphs-of-values).
- `(assume ns/f [A -> R])` and `(assume name proposition)` state what the
  spec takes as given about code writ does not check. See
  [Assumptions](#assumptions).

A spec may define its own helper fns, like `ascending?` above. They run
only when laws run. A helper may not share a name with a public fn of the
target: a law's free name is read as the target's fn first, so the helper
would silently be replaced by the code it is meant to judge. writ rejects
the spec instead, and says which name to rename.

### Types

Built in: `Nat Int Bool String Char Keyword Symbol Float Double Unit Any`,
`(List T)`, `(Vec T)`, `(Set T)`, `(Map K V)`, `(Tuple T ...)`, `(Opt T)`
(a `T` or nil), records (see [Records](#records)), `(Index :key Record)`
(see [Collections of records](#collections-of-records)), and function types
`(-> A B R)`, of up to eight arguments. Declared types come from `data`.

A keyword, string, integer or boolean is a type of that one value, and
`(Or A B ...)` is a value of any one of its types, so a choice of
keywords needs no predicate:

```clojure
(refine Status (Or :open :overdrawn))
(refine Open [a {:status :open, :fee Nat}] (zero? (:fee a)))
(ann status [Int -> Status])
```

A literal type generates its value and holds only it. The static check
gives each keyword in the code its own type, so a misspelled one fails
before any law runs: `status` returning `:opne` is rejected with
"`:opne` is not one of (Or :open :overdrawn)", and `(assoc a :status
:clsoed)` where the result's `:status` is `:closed` is rejected too. A
keyword the code computes is a `Keyword`, which may be any of them.

`Any` is any data value: nil, a boolean, a number, a character, a
string, a keyword, a symbol, or a vector, list, set, map or record of
them, at any depth. It holds no fn: a law over `Any` says nothing of
one, and the prover takes `fn?` to be false of a value of `Any`.
`Float`, `Double` and `Any` hold no NaN; `Float!`, `Double!` and `Any!`
are the same with NaN among their values, and their generators produce
it, alone and inside collections. Clojure's `=` says NaN is not NaN, so a law
that compares values of a `!` type with `=` is false at a NaN, and writ
says so when it finds one. `writ.spec/same` is `=` with NaN the same as
NaN, at any depth: compare with it where you mean the same value.

```clojure
(law a-binder-captures-any-value
  (forall [s Symbol, v Any!] (same (capture [:Bind s] v) {s v})))
```

`(List T)` means any seq: a list, a vector, a lazy seq or nil. Generated
inputs mix all four, so code that only works on one of them fails. `conj`,
for example, prepends to a list and appends to a vector.

A generated `String` is most often letters and digits, and now and then
any printable ASCII with tabs and newlines, so code that trims or splits
meets whitespace. A generated `Int` stays between `-max-size` and `max-size`, so -50 to 50
by default, and a `Nat` between 0 and `max-size`. A law quantified over
`Int` therefore never reaches a value like `-127`. When specific values
matter, such as a return code's sentinels, anchor each one with a law that
names it: `(law eof-sentinel (forall [e Bool] (= :eof (classify-read -127 e))))`.

A collection is at most `max-size` long, and one inside another collection
at most its square root, 7 by default, so a map of vectors stays near the
size rather than its square; the numbers inside it still range over the
whole size, and a collection of a type with few values, such as a queue of
one of four members, keeps the whole size. A map or index whose key can
take only a few values (a `Bool`, an integer refinement such as `(< t 3)`,
a data type of constants) draws its keys first and makes a value for each
distinct one, so it is as full as when every entry was drawn, without
making the values that would share a key.

### Data

A data value is a vector headed by its constructor keyword: `[:Leaf]`,
`[:Node l v r]`. The code builds one as a vector literal and takes it apart
with `case` on its tag:

```clojure
(defn size [t]
  (case (first t)
    :Leaf 0
    :Node (let [[_ l _ r] t] (+ 1 (size l) (size r)))))
```

writ checks this statically:

- The `case` names only constructors of the type, and covers every one
  unless it has a default. That holds for a value destructured from a
  typed `Tuple` too: with a game typed `(Tuple Phase Ball)`,
  `(let [[phase ball] game] (case (first phase) ...))` must cover every
  `Phase`.
- No arm is dead. A default beside an arm for every constructor is never
  taken, and fails. Where a fn's anns step from constructor states alone,
  as `(ann go [Red -> Green])`, an arm for a constructor no ann lets in is
  never taken either, and fails when a default would take its place.
- A clause destructures only the fields of its own constructor.
- A literal `[:Node ...]` has exactly the fields `Node` declares, and each
  field whose type is known fits. A type parameter takes its type from the
  first field that is exactly that parameter, and must agree after that.
- The value is read only through that `case`. `first`, `second` or `nth`
  anywhere else is rejected.

#### Multimethods

A multimethod whose methods are all in its namespace is read as one fn
that dispatches with `case`, each method a branch:

```clojure
(defmulti area first)
(defmethod area :square [[_ side]] (* side side))
(defmethod area :rect [[_ w h]] (* w h))
```

is checked as `(defn area [arg0] (case (first arg0) :square ... :rect ...))`,
and signed like any fn, `(ann area [Shape -> Nat])`. So the data rules
above hold for it: a method for each constructor, or a `:default` method.
A missing one is found before anything runs, where Clojure would throw on
the first call:

```
`area`: the `case` on `arg0` (Shape) does not handle :rect; add a `defmethod area :rect`, or a :default method
```

A method that calls the multimethod is a recursive call, checked for
descent, and the prover unfolds the multimethod as any fn, by induction
too. Dispatch values must be literals (keywords, strings, numbers,
booleans, nil, characters and vectors of them), for which dispatch is
`=`. A class as a dispatch value, a `:hierarchy`, methods of different
arities and variadic methods are refused. Methods added from another
namespace are not seen.

### Collections of records

A problem with many entities keeps them together, and its rules are about
all of them at once: no two members share an email. `(Index :id Member)`
is a map of `Member`s, each kept under its own `:id`, and `:unique
[:email]` says no two share an email (two with no email, nil, share
one):

```clojure
(refine Member [m {:id Nat, :email String}] true)
(refine Db [db (Index :id Member :unique [:email])] true)

(ann register [Db Member -> Db])

(graph {:name registry :start [Db {}] :final [Db]})
```

Generated values are built that way, keyed and with no field shared, not
filtered for it. A refinement of an Index is built the same way: a record
is kept only when the index with it still meets the refinement's
predicate, so a rule across the records, no two bookings of a room at
once, costs nothing to generate. The refinement checks the key and
unique fields in its predicate too, so the step law `registry:db:register` says a registration
lands in a `Db`: keyed by id, no email twice. A `register` that forgets
to look at the emails fails it:

```
law `registry:db:register` fails for
  db     = {1 {:email "", :id 1}}
  member = {:email "", :id 0}
  a register from db must land in db
```

A rule across the records that the type cannot say goes in an invariant
or the refinement's predicate; `writ.spec/unique-by?` says no two of a
collection share a value of a fn. Such a rule is usually kept by
induction, and each edge may assume the invariants of the state it
leaves; see the invariants under [The state graph](#the-state-graph).

### Records

Most Clojure code keeps its entities in maps. A map literal of keyword keys
is a record type, each key with the type of its value:

```clojure
(refine Member [m {:id Nat, :email String, :points Nat, :nick (Opt String)}] true)
(refine Fresh  [m Member] (zero? (:points m)))

(ann join  [Nat String -> Member])
(ann award [Member Nat -> Member])

(law award-touches-only-points
  (forall [m Member, n Nat] (same (dissoc (award m n) :points) (dissoc m :points))))
```

A value of the record is a map with every key whose type is not `(Opt T)`,
each holding a value of its type. An `(Opt T)` key may be absent or nil.
The map is open: keys the record does not name may be there too, in any
order, holding any value. Generated values carry the named keys, an `(Opt
T)` key now absent, now nil, now set, and a law's values, about one record
in five, a key or two more: most often `:writ.spec/other`, else another
keyword, a string or an integer, holding any value, a NaN often, nil, an
infinity, an empty or nested collection or a record, never a fn. So a
law that counts or compares a whole record meets one with a key it did
not expect. A law that searches the runs from its values (`no-deadlock?`,
`env-takes?`, `pattern-holds?`, `holds-from?`, `holds-on-runs?`) costs a
search per distinct start, so its records' other keys come from five
fixed by the law's seed: `:writ.spec/other` holding 0, holding a NaN,
and three drawn as above.
`(= (dissoc (award m n) :points) (dissoc m :points))` is false of a member
that holds a NaN under another key, since a NaN is not `=` to itself;
compare with `same` (see [Types](#types)), as the law above does. `refine` names a record, as `Member`
above, and carves states out of it, as `Fresh`.

A record whose values have no other keys, quint's and TLA+'s records, a map
over a fixed set of keys, is closed:

```clojure
(refine Stages (Closed {:a Stage, :b Stage, :c Stage}))
```

`Stages` is the record with the predicate `(writ.spec/closed? x #{:a :b
:c})`: writ's check of the type refuses a map with another key, and a law
over it may count its keys. The static check, the generator and the prover
read it as the record it closes. The kernel route reads every other record
open, its named entries and any others, so it does not check a law that
holds only of the closed ones (see docs/trusted-base.md).

The code builds records as map literals and reads them with `(:k m)`,
`get`, `assoc`, `dissoc` and `{:keys [...]}` destructuring. The static
check follows the keys:

- A literal map where a record is expected must carry every required key,
  each value fitting its type:

  ```
  `join` returns {:email String, :id Nat, :nick (Opt String), :points Nat} but its body has type {:email String, :id Nat}: the body leaves out :points
  ```
- Reading a key the record does not name fails. The map may hold it, but
  far more often the name is misspelt:

  ```
  `award`: `m` is a record with keys :email, :id, :nick, :points, and has no key :point. Read one of its keys, or add :point to its type, as (Opt T) if it may be absent
  ```
- An `(Opt T)` key read is `(Opt T)`, not `T`, so returning it where a
  `T` is due fails with "it may be nil". A default does not change that:
  `(:nick m "")` is nil when `:nick` is there and nil. Write
  `(or (:nick m) "")`.
- `assoc` and `dissoc` on literal keys give the record with that key set
  or gone, so dissoc'ing a required key and returning the map fails too.

The prover reads `get`, `assoc`, `dissoc` and `contains?` on literal keys,
knows a record's key holds its type (so `(:points m)` is a `Nat`), and
takes a map destructure of a record as the record itself. The member laws
above are proved by rewriting. Symbolic evaluation runs on records too,
so a step over a record state is proved never to throw, and the solver
finds a record no test generates, such as a member with more points than
any generated one. A record's value may hold keys the record does not
name, so a law that counts or lists all of its keys, or compares it with
a map built afresh, is never proved, only tested.

#### defrecord

A `defrecord` of fields is a record type too. `record-type` gives its fields
their types, in the defrecord's field order:

```clojure
;; the code
(defrecord Point [x y])
(defn shift [p dx] (assoc p :x (+ (:x p) dx)))

;; the spec
(record-type Point [x Int, y Int])
(ann shift [Point Int -> Point])
```

`Point` is then the record type `{:x Int, :y Int}` whose values are Point
records: they are built with the code's own `map->Point`, and a fn signed
to return a `Point` must return one. A map with the same keys is not a
Point; Clojure never finds the two equal, so a `shift` that builds
`{:x .. :y ..}` afresh fails its signature where it returns. `->Point` and
`map->Point` are signed from the fields, and no law is asked of them.

The static check reads the defrecord as those two fns. The prover reads a
`Point` as its fields but does not unfold the constructors: a law about
`(:x (shift p d))` is proved, one about what `->Point` builds is tested.
A defrecord with methods or protocols is refused, as is the record's
class used by name, `(Point. 1 2)`, and a field read through interop,
`(.x p)`.

### Laws

A proposition is built from:

- `(= a b)`
- `(and P ...)`
- `(=> P Q)`, where cases in which `P` does not hold are skipped; inside an
  expression, `(every? (fn [k] (=> P Q)) ks)`, it is a value, true where `P`
  does not hold
- `(forall [x T, y U] P)`
  A binder may go without its type when the law passes it straight to a
  signed fn: in `(forall [k xs] (= (* k (total xs)) (total (scale k xs))))`
  `k` and `xs` take the types `scale`'s `ann` gives those slots. A binder
  that fills slots of two types, or none, needs its type; the check says
  which. A type is a list, a map or a capitalised symbol, so a binder name
  is not capitalised.
- `(exists [x T] P)`
- `(throws? e)`, true when evaluating `e` throws (lazy seqs in what it
  returns are realised first). Refer it from `writ.spec` with the rest. An error writ raises, an argument or result that
  breaks a signature, is not counted: it is rethrown, and the law fails
  with it, since the law misuses the code rather than finding it throws.
- any other expression, which holds when it is truthy

A hypothesis no generated input meets, such as `(= a (* 3 (+ b 40)))` when
a generated `Int` stays within 50 of 0, tests nothing. writ then asks the
solver for inputs that meet it: where the law is false there, the report
gives the solver's counterexample, confirmed by running the code; where
the law is proved, the proof stands on up to three inputs the solver found
for the hypothesis, and the stand-ins are judged at them too. Only when
the solver finds none either does the law fail with "the hypothesis never
held".

A set of integers made by `range` is read as an interval: its members,
its count, whether it is empty, and its intersection with another range
come from its bounds, so a law like "two spans overlap when their unit
sets meet", `(seq (set/intersection (set (range s1 e1)) (set (range s2
e2))))`, is proved or refuted by the solver. A spec's alias of
`clojure.set` is read as `clojure.set`.

An `exists` over a `Nat` or `Int` whose body is bounds on it, with the
spec's own one-expression helpers read through, means the bounds meet:
`(exists [t Nat] (and (<= s1 t) (< t e1) (<= s2 t) (< t e2)))` holds
exactly when each lower bound is below each upper one: `(<= (+ s1 1) e1)`,
`(<= (+ s1 1) e2)`, `(<= (+ s2 1) e1)`, `(<= (+ s2 1) e2)`. writ reads it
that way, so a law of that shape is proved or refuted by the
solver, where a nested `exists` of any other shape is only sampled:

```clojure
(defn holds? [s t] (and (<= (:start s) t) (< t (:end s))))

(law overlap-means-a-shared-unit
  (forall [a Span, b Span]
    (=> (overlaps? a b) (exists [t Nat] (and (holds? a t) (holds? b t))))))
```

```clojure
(law reading-past-the-end-throws
  (forall [v (Vec Nat), i Nat] (= (throws? (at v i)) (>= i (count v)))))
```

A `forall` may range over fns: a variable of type `(-> Nat Bool)` is a
pure fn, each one answering the same arguments the same way, drawn at
random like any value. A law over them says what the code does with any
fn it is given:

```clojure
(law what-is-kept-passes
  (forall [p (-> Nat Bool), xs (List Nat)] (every? p (keep-where p xs))))
```

A generated fn in a counterexample prints as the calls it answered, `p =
(fn {0 true, 3 false})`.

Inside a law, a free name refers first to the target's public fns, then to
the spec's own helpers, then to the target's private fns and values, then
to `clojure.core`. A spec need not make anything public to say what it
does: `(law (forall [x Int] (<= (clamp x) limit)))` may call a `defn-` and
read a `def ^:private` of the target, and so may every law writ makes for
it (an ann's `:requires` and `:ensures`, the state graph's steps, a
behaviour graph's steps and routes, `fails`, `example`, termination). A
private name the spec's namespace already resolves, a helper of its own
or a `clojure.core` fn the target shadows, stays the spec's. The law is
reported as written; it runs through the var, `@#'target/clamp`.

### The call graph

Laws say what the code computes. They can't say how the code is put
together, and an implementation can compute the right thing through the
wrong structure: it inlines a helper instead of calling it, so the two
drift apart the next time the helper changes, or it skips a layer and
checks validity itself instead of going through the fn that owns the
rule. Every law still holds. `calls` states the structure:

```clojure
(ns my.pipeline-spec
  (:require [clojure.string :as str]
            [writ.spec :refer [spec ann law calls]]))

(spec my.pipeline)

(calls normalize [str/lower-case str/trim])
(calls respond   [valid?])
(calls handle    [normalize respond])   ; not valid?: respond owns that
```

`(calls f [g ...])` means `f`'s direct calls are exactly that set, no
more and no fewer. A plan often knows the layers but not every helper, so
the map form states reach instead:

```clojure
(calls handle {:through [normalize respond] :not [str/upper-case]})
```

`:through` names fns `handle` must reach, directly or through any chain
of the namespace's own fns; `:not` names fns it must never reach. A
reach that breaks the rule is reported with its path:

```
the call graph of `handle` is not the one the spec gives
  `handle` reaches `clojure.string/upper-case`, which the spec says it never does: handle -> normalize -> clojure.string/upper-case
```

The call graph is read from `f`'s source:

- A simple name is one of the target's own fns. A qualified name is a fn
  of another namespace, resolved through the spec's aliases, so
  `str/trim` is `clojure.string/trim`.
- A fn counts when it is called or referred to as a value, as in
  `(map normalize xs)`.
- `clojure.core`, host members and `f` calling itself are left out.
  Recursion is the termination rule's business.
- A local binding that shadows a fn is not a call to it. The body is
  lowered and its locals renamed apart before the graph is read.

A `calls` failure is reported beside the laws, and it fails the check:

```
the call graph of `handle` is not the one the spec gives
  `handle` does not call `respond`, which the spec says it calls
  `handle` calls `valid?`, which the spec does not list
  the spec says `handle` calls exactly normalize, respond. Call through the layers the spec names instead of around them.
```

A passing report lists each fn's call set.

`calls` also guards the line between pure code and effects. The static
check lets calls into other namespaces through unchecked, so a pure core
that writes to a storage namespace passes it, and passes every law that
doesn't look at the store. Its call set names the stray call:
`` `shorten` calls `shortener.store/remember!`, which the spec does not
list``. [examples/](examples/README.md#shortener) has this case, run
against a real server.

`f` may be a fn of another namespace, named through the spec's aliases.
That is how a spec reaches the effect shell, which writ doesn't check but
which is where the core gets called: `(calls server/app {:through
[core/handle]})` fails if the shell answers requests some other way. In
such a form, a simple name is a fn of that namespace.

`(spec/call-graph 'my.ns)` returns the graph of any namespace as
`{f #{g ...}}`. It reads the source without loading or checking it, so it
works on effect code too, and it's the quickest way to write a first
`calls` form. `(spec/mermaid 'my.ns)` renders the same graph as a mermaid
flowchart. Given a spec namespace, `(spec/mermaid 'my.spec)` draws the
target's graph with the spec laid over it. A call the spec doesn't list
is a dotted edge marked `not in spec`, and a listed call the code doesn't
make is an edge marked `missing`:

```
flowchart LR
  handle["handle"]
  normalize["normalize"]
  respond["respond"]
  valid_Q["valid?"]
  handle --> normalize
  handle -.->|not in spec| valid_Q
  respond --> valid_Q
  handle --x|missing| respond
```

writ also uses the call graph in its static rules, whether or not the
spec has `calls` forms:

- A definition refers only to definitions above it, or to a name a
  `(declare g)` above it introduces. So the graph's only cycles are
  self-recursion and fns that call each other through a `declare`. A
  declared name must be defined later in the namespace. A defn and the
  local fns it binds can't be mutually recursive.
- `scan` walks the graph: a fn that calls one writ can't check is reported
  with "it uses `f`, which writ cannot check", so one effect deep in a
  call chain shows up at every caller above it.

### Effect sets

writ checks pure code. An effect shell around it is read, not checked,
but a spec can still pin what each of its fns does beyond computing a
result:

```clojure
(effects shell/serve #{:io})
(effects shell/record! #{:io :state})
(effects handle #{})
```

The effects are `:io` (`println`, `slurp`, `spit`, `clojure.java.io`,
`System/getenv`), `:state` (`swap!`, `reset!`, `alter-var-root`), `:time`
(`System/currentTimeMillis`, `Instant/now`, `Thread/sleep`), `:random`
(`rand`, `shuffle`, `UUID/randomUUID`) and `:host`, interop writ cannot
place. writ reads them from the fn's code and from everything it calls
across the project's namespaces, and the check fails where they differ
from the set, either way, naming how the fn reaches an effect it is not
allowed:

```
`my.shell/serve-counted` does :state, which its effects do not allow: serve-counted -> swap!
```

`(spec/effects-of 'my.shell/serve)` shows the inferred set. A record
keeps each set, so `attest` counts a pin dropped, or one that allows more
than it did, as a weaker spec.

### Shells run against fakes

A spec can run its shell, with each effect fn replaced by a fake that
logs its calls, and state what the run returned and called:

```clojure
(fake shell/reserve! (fn [sku qty] :reserved))
(fake shell/charge! (fn [card amount] :charged))

(shell-law reserves-then-charges-once
  (forall [sku String qty Nat price Nat card String]
    (let [r (run (shell/checkout sku qty price card))]
      (and (= [:Paid (* qty price)] (:result r))
           (= [[card (* qty price)]] (called r shell/charge!))
           (before? r shell/reserve! shell/charge!)))))
```

`run` gives `{:result r}` or `{:error msg}`, with `:calls`, every call of
a faked fn in order. `called` reads the arguments of one fn's calls, and
`before?` their order. A failing law shows its arguments and the calls
the run made. A shell law that would reach an effect no fake replaces,
anything but `:state`, fails without running, naming the fn to fake.

`faults` makes each named fn fail in turn, the others faked, and holds
the shell to the answer that failure must give:

```clojure
(faults each-failure-has-its-answer
  (forall [sku String qty Nat price Nat card String]
    (shell/checkout sku qty price card))
  {shell/charge! :PaymentDown
   shell/reserve! :OutOfStock})
```

A run that throws, or returns anything but a vector of that tag, fails
it, and so does a named fn the shell never calls:

```
fault `each-failure-has-its-answer`: with `my.shell/charge!` failing, (shell/checkout "" 0 0 "") threw; answer [:PaymentDown ...] instead
```

A fake that saves somewhere keeps what it saves in a `store`, an atom of
the spec's. A shell law sets the store and the shell's own atoms with
`writ.spec.vars/with-vars`, as a behaviour spec's vars are set, and says
what the shell left in it:

```clojure
(store orders (Map Int {:sku String :qty Nat}))
(fake shell/save! (fn [id o] (swap! orders assoc id o)))

(shell-law saves-the-order-under-its-number
  (forall [sku String qty Nat n Int saved (Map Int {:sku String :qty Nat})]
    (with-vars [shell/next-id n orders saved]
      (let [[_ id] (shell/place! sku qty)]
        (and (= (inc n) id)
             (= {:sku sku :qty qty} (get (:orders (vars-now [orders])) id)))))))
```

It runs against the fakes like any shell law. With `:kernel`, a shell
law that held on every run is also taken to the kernel: the shell is
modelled from its source with each faked fn read as its fake, and the
store and atoms passed as state (writ.lean.clj-model.state), so the law
is checked for every input. The shell law's `:kernel` entry and a line
of the report say what came of it; a law that uses `run` is refused
there. A law that reads a store without setting it, or sets it to a
binder of another type than the store's shape, fails before it runs.

### Recorded calls

Real use reaches inputs no generator draws. `spec/record` runs code with
the target's signed fns logging their outermost calls to an EDN file:

```clojure
(spec/record 'my.wallet-spec "test/calls/withdraw.edn" #(run-the-app))
```

and a spec's `recorded` form holds it to every call in the file:

```clojure
(recorded "test/calls/withdraw.edn")
```

Each call must be of a signed fn, its arguments and result must fit the
ann and its contracts, its result must agree with the fn's `fails` forms,
and the code must still give the result it gave:

```
recorded (withdraw 100 30 false) returned [:Ok 80], but `withdraw` now returns [:Ok 70]
recorded (withdraw -5 1 false): Writ: `withdraw` argument 1 (bal) expects Nat, got -5
recorded (withdraw 5 1 true) returned [:Insufficient], but (fails withdraw :Frozen ...) holds of its arguments
```

A call the code now answers otherwise is either a regression or a change
to accept: take a new recording.

In a behaviour spec, the file may also hold whole runs of the graph, as
`writ.run` records them (see [Running the graph](#running-the-graph-writrun)).
Each run is held to the graph: it starts at the first step, every
outcome a step gives has an edge, every move is that edge (a join's
outcome its steps' combined, a nested spec's run its spec's), and it
ends where the graph sends it. Then to each temporal pattern of the
spec, on every order its branches may have run in. From
`test/writ/spec_demo/ticket_graph_drift_spec.clj`:

```
recorded run of writ.spec-demo.ticket-graph: the run goes to `issue`, but the graph sends reserve's :held to `pay`
recorded run of writ.spec-demo.ticket-graph from {:seat 5, :paid 10} breaks `ticket-graph#never`, (never (issue (fn [v] (< (:receipt v) 50)))): reserve :held -> pay :paid -> issue :issued -> :booked
recorded run of writ.spec-demo.ticket-graph from {:seat 5, :paid 60} is inconclusive for `ticket-graph#never`, (never (issue (fn [v] (< (:receipt v) 50)))): the run is cut short, and how it would go on decides it (cut short by "kaput"). A run that does not finish neither passes nor fails a pattern.
```

The verdict has three values. A run that finished holds a pattern or
breaks it. A run cut short (a step threw, or it was stopped) is decided
only where every way it could go on agrees, else it is inconclusive,
which fails the check and is never a pass. A position with no `:v`
takes the pattern's predicates both ways, so a run kept without values
decides only the patterns its values do not matter to.

The values a run kept are held to the step laws too (see [Step
laws](#step-laws-ensures-when-changes-at)). At each step the run gave
an outcome, the value that entered it and the value it passed on must
meet the step's `ensures`, `when` and `changes` for that outcome, and
the value entering it its `at`; a step read by `outcomes` must have
given the outcome its predicates read of its result. These are the
predicates the step's laws use, so a recorded value is checked against
the same definition. The steps of a nested spec's run are held to that
spec's laws, and the steps on each branch of an `all` or `any` to
theirs. What a step hands to an outcome of the spec, a join's included,
must have the shape `:out` gives that outcome (the `g:step:o:out`
laws, with the shapes writ infers where `:out` gives none). From
`test/writ/spec_demo/signup_recorded_spec.clj`:

```
recorded run of writ.spec-demo.signup from {:request {:user-id 1, :token "t"}} breaks `signup:fetch-profile:found:ensures` at position 6: fetch-profile, given {:user-id 1, :token "t"}, gave :found with {:user-id 1, :token "t", :profile {:id 2}}; every input that reaches fetch-profile and gives :found must meet its ensures, ...
```

A law whose values the run did not keep is not checked, and the
report says so rather than counting it as passed:

```
recorded run of writ.spec-demo.signup from 1: `signup:fetch-profile:found:ensures` is not checked at position 6: the run keeps its values digested (:digest)
```

A digested value is no value to a predicate, so a digested run decides
only the patterns its values do not matter to, as a run kept without
values does.

The run is replayed against the code. Each step it entered with a kept
value is called again on that value, and must give the outcome and
value the run recorded, so a recording taken before a change shows
where the code now goes otherwise:

```
recorded run of writ.spec-demo.ticket-graph from {:seat 5, :paid 60} `pay` replays otherwise at position 4: given {:seat 5, :paid 60} it gave :paid with {:seat 5, :receipt 99}, but the code now gives :paid with {:seat 5, :receipt 60}
```

A step is replayed as the check runs it: a step a `step` form maps to
other fns runs them in turn, and a step that is a state runs the
header's `:step` fn, its outcome the state the result is in.

Only a pure step is replayed. A step that does an effect (writ's
effect inference: `:io`, `:state`, `:time`, `:random`, `:host`), that
reads `writ.run/*resources*`, which a recording does not keep, or whose
source writ cannot read, is not (for a mapped step, any of its fns),
and the report says why (from
`test/writ/spec_demo/ticket_stall.clj`):

```
recorded run of writ.spec-demo.ticket-stall from {:seat 3}: the replay of `stamp` is not checked at position 4: `stamp` does :time (stamp -> currentTimeMillis)
```

Its calls can still be held to the code through call recording, above.
Where `passes` changes what an edge hands on, the step's laws other
than `:out` read its own value (`:own`), the replay must give it, and
what the edge passed on must be what `passes` makes of it; a run that
keeps only what the edge passed on leaves the step's own laws
unchecked, and is replayed through `passes`.
Nested spec runs are replayed step by step; a join has no code. Last,
the values must pass along the edges as they are: the first step is
given the run's input, each step what the one before it passed on
(each branch of an `all` or `any` what the step before the fork passed
on), and the run ends with what its last step passed on.

### Effects as values

A shell can hold almost no logic. The core asks for effects as data and
reads their replies: `start` gives a step, `[:Do request state]` or
`[:Done result]`, and `step` takes the state and the reply and gives the
next. Both are the target's own fns, signed and checked like any other:

```clojure
(defn start [sku qty card amount]
  [:Do [:Reserve sku qty] [:Reserving card amount]])

(defn step [st reply]
  (case (first st)
    :Reserving (if (= :ok reply)
                 [:Do [:Charge (second st) (nth st 2)] [:Charging (nth st 2)]]
                 [:Done [:OutOfStock]])
    :Charging (if (= :ok reply) [:Done [:Paid (second st)]] [:Done [:PaymentDown]])))
```

`drive` runs the core on replies a law supplies, and gives `{:result r
:requests [...]}`, so failure handling is stated as ordinary laws:

```clojure
(law a-failed-charge-answers-payment-down
  (forall [s String q Nat c String a Nat]
    (= [:PaymentDown]
       (:result (drive (start s q c a) step
                       (fn [req] (if (= :Charge (first req)) :down :ok)))))))
```

The shell is a loop that performs each request and feeds back the reply.
`runner` holds it to that: it must call start, step and its perform fn,
and do no effect but through perform:

```clojure
(runner shell/checkout! {:start start :step step :perform shell/perform!})
```

```
runner `my.shell/checkout!` does :io past `my.shell/perform!`: checkout! -> println; do it in the perform fn, as a request
```

### Signatures that say more

A type says what kind of value a fn returns, not how it relates to what
it was given. An `ann` can say that too:

```clojure
(ann take-upto [(List Nat) Nat -> (List Nat)]
  {:ensures (fn [xs n r] (<= (count r) n))})

(ann clamp [Int Int Int -> Int]
  {:requires (fn [lo hi x] (<= lo hi))
   :ensures  (fn [lo hi x r] (<= lo r hi))})
```

The fns take the signed fn's arguments, in its order, with the spec's
own names for them; `:ensures` takes the result last. Each `:ensures` is
the law `clamp:ensures`: on arguments of the parameter types that meet
`:requires`, the result meets it. It is tested, proved and cited like any
law, so it is a contract the prover can lean on in the laws after it.
While the laws run, a call whose arguments break `:requires` fails at the
call, whoever makes it, and a result that breaks `:ensures` fails where
it returns:

```
`clamp` requires (<= lo hi), but is called with [9 0 0]
```

### Law families

Some operations come with a contract that is always the same: a
comparator is reflexive, antisymmetric and transitive; a merge is
associative and has an identity; a decoder undoes its encoder. One form
states all of it, with the types taken from the fns' `ann`s:

```clojure
(lawful by-age :order)              ; a comparator
(lawful same-key? :equivalence)     ; reflexive, symmetric, transitive
(lawful merge-totals :semigroup)    ; associative
(lawful merge-totals :monoid)       ; and the empty value is its identity
(lawful plus :monoid {:identity 0 :commutative true})
(lawful normalize :idempotent)      ; (f (f x)) is (f x)
(lawful [get-name set-name] :lens)  ; get-put, put-get, put-put
(inverse decode encode)             ; (decode (encode x)) is x
(inverse decode encode {:both true}); and (encode (decode y)) is y
```

Each expands to ordinary laws, named `order:by-age:transitive`,
`inverse:decode:encode` and so on, that are tested, proved and reported
like any other. A monoid over a collection or a string takes the empty
one as its identity; over numbers, where it could be 0 or 1, it needs
`:identity`. The families are the ones Effect states for its
Equivalence, Order, Combiner and Optic modules and for a Schema's round
trip.

A family says what kind of operation a fn is, not which one: a comparator
that calls everything equal is still an order. So a family's laws are
not reported as weak on their own, but the fn still has to be pinned
down: say which order it is with a law of its own.

### Declared failures

A failure is a value the code returns: `[:Insufficient]`, `:not-found`,
`{:error :expired}`. `fails` says exactly when each comes back:

```clojure
(data Result (Ok Int) (Zero) (Insufficient))
(ann withdraw [Nat Nat -> Result])

(fails withdraw :Zero (fn [bal amt] (zero? amt)))
(fails withdraw :Insufficient (fn [bal amt] (< bal amt)))
```

Each is two laws. `withdraw:fails:Insufficient` is an iff: `withdraw`
returns `:Insufficient` when the condition holds and at no other input, so
a guard one off (`<=` for `<`) fails it either way round.
`withdraw:fails:Insufficient:reachable` asks for an input that gets it,
so a failure no input can produce is reported. When several conditions
hold, the failure declared first wins, and each later condition is read
with the earlier ones false: code that checks them in another order fails.

The tag is read from the return type: a constructor of a `data` type is
the head of the value, and must be one of the type's constructors; a
`Keyword` result is the tag itself; anything else is read as a keyword, a
vector's head or a map's `:error`.

Once a fn has a `fails`, its outcomes are its result type's constructors,
and the check runs it on drawn arguments to see which it returns. One
that no `fails`, no law calling the fn and no ann of it names fails the
check, with an input that returns it:

```
`withdraw` returns :Frozen for some inputs, (withdraw 1 0 true) among them,
and nothing in the spec says when.
```

### Rejected implementations

The stand-ins are generic. The person writing the spec often knows the
particular mistake an implementation is likely to make, and can name it:

```clojure
;; a sort that drops duplicates is not what was asked for
(rejects isort (fn [xs] (sort (distinct xs))))
```

The fn joins the stand-ins. When every law still holds with it in place
of `isort`, the check fails:

```
the spec does not pin down `isort`: every law still holds when it is the implementation the spec rejects, (fn [xs] (sort (distinct xs)))
```

It is evaluated in the spec namespace, so it may use the spec's helpers.
It is judged with the other stand-ins, and still judged when
`{:adequacy false}` turns those off. Before the code exists it stands in
for the unwritten fn, and each law that calls no other unwritten fn is
run with it: when all of them hold, the spec says so then.

### Brands

Two values of one base type can still mean different things: a price in
cents and a quantity are both naturals, and a fn that swaps them has
types that fit. A brand is a type no other brand stands in for:

```clojure
(brand Cents Nat)
(brand Qty Nat)
(brand Percent [p Nat] (<= p 100))   ; a brand with a predicate

(ann charge     [Cents Qty -> Cents])
(ann line-total [{:price Cents, :qty Qty} -> Cents])
```

To the laws and the generators a brand is a refinement. The static check
also follows each branded value -- a parameter, a `let` local, a signed
fn's result, a record field read with a keyword or `get` -- and fails
where it reaches a place that expects another brand: an argument, a
record field set with `assoc` or written in a map literal, or the fn's
result:

```
Writ: in `line-total`, `charge` argument 1 (price) must be a Cents, but is `(:qty line)`, a Qty: two brands are never the same, even of one base type
```

Brands go inside other types too: an element read from a `(Vec Cents)`
with `first`, `nth` or `get` is a Cents, a `(Vec Qty)` is not a
`(Vec Cents)`, and an element added with `conj` or `cons`, written in a
vector literal, or put in a `data` constructor's branded field, `[:Priced
c]`, is checked against its place.

Laws alone often miss this: `charge` multiplies, so the swap gives the
same number. A value with no brand -- a literal, a sum, a value read out
of a collection -- may go anywhere, since plain Clojure has no
constructor to put a brand on.

### Totality

A proof holds for every input on which the law's terms return, so a law
proved for every input says nothing about the inputs where the code
throws. writ closes that gap with a law per signed fn of the target,
`f:total`: on every input its ann admits, and its `:requires` holds of,
`f` returns without throwing. A fn no law mentions is still run, and a
fn whose laws are all proved can still fail here:

```
law `pair-at:total` fails for
  i = 64
  v = [0 0 0 ... 0]   (65 elements)
  `pair-at` must return, without throwing, on every input its ann admits
  (or (pair-at v i) true) => threw: java.lang.IndexOutOfBoundsException
  (found by the solver, when no test did, and confirmed by running the code)
```

No trial built a vector that long; the solver found it while trying to
prove the law, and running the code there confirmed it.

The law is proved by running the fn on symbolic values with every throw
noted: `nth` past the end, a field of nil, division by zero, a `:requires`
broken. A call of a fn already proved total is taken at its totality: its
arguments must be shown to fit its parameter types and meet its
`:requires`, and its result is some value of its return type. Inside a
recursive fn the recursive call is taken the same way, by induction on the
measure the static check proved it descends by. A recursive call whose
arguments may leave the fn's domain is not taken at its totality:

```clojure
(ann countdown [Nat Int -> Nat] {:requires (fn [n k] (<= n k))})

(defn countdown [n k]
  (if (pos? n) (countdown (dec n) (- k 2)) (nth [1 2 3] (min k 2))))
```

fails `countdown:total`. A fn that walks a collection of unknown length is
beyond symbolic evaluation, so its totality stays tested.

A fn a law says throws, with `(throws? (f ...))`, is partial by design, and
gets no totality law. Narrow a fn's domain with `:requires` or a
refinement instead of letting it throw where its ann says it returns.

Totality is an obligation, `total.f`. Under `{:require :proved}` it only
has to be tested, since collection walks would otherwise need proofs
writ cannot give; `{:require :total}` asks for every law to be proved,
each fn's totality included. A totality law writ only tested meets
`:require :total` when writ's kernel checks it (`{:kernel true}`, see
[Laws checked by writ's kernel](#laws-checked-by-writs-kernel)); the
report then counts that fn as proved total, by the kernel. `attest` counts
going from `:total` to `:proved` as lowering what each totality law
requires.

### Helper recommendations

A spec helper can return a value that is technically well typed but meaningless
at a particular input. Declare the inputs that make its result meaningful with
`recommends`:

```clojure
(defn drop-last* [xs]
  (if (seq xs) (vec (butlast xs)) nil))

(recommends drop-last* [xs]
  (seq xs))
```

When a law, example, or instrumented call reaches `drop-last*` with `[]`, the
check fails with a message like:

```text
recommends drop-last* (seq xs), but was called with [[]]
```

The report includes the law or example that reached the helper. A predicate
that throws is also a failure and includes the helper arguments. Recommendations
are checked only on calls reached by `check`, `check!`, `instrument`, or `vet`;
an unused helper has no obligation. `unstrument` and every check's cleanup path
restore the original helper, including nested checks and caller instrumentation.

This is deliberately not a proof precondition. Recommendations generate no
symbolic obligations, do not change target `:requires`, and do not treat the
predicate as a lemma. `plan` displays them, and `vet` uses them to catch spec
misuse before an implementation exists. Helpers must be defined in the spec
namespace with one fixed arity; referred/core vars, target functions,
multi-arity and variadic helpers, and automatic datatype accessors are outside
this increment.

### Termination measures

Recursive code normally needs no extra syntax. writ first tries structural
descent: parameters destructured, or shrunk by a guarded `dec`, `rest`, `next`
and their supported forms. When that fails and the parameters are integers
(`Nat` or `Int`), it reads candidate measures off the fn's own `if` tests:
`(< i n)` gives `(- n i)`. A candidate counts only when every self-call
provably decreases it, with a solver certificate that replays. So this needs no
annotation:

```clojure
(defn sum-evens-from [n i]
  (if (< i n)
    (+ i (sum-evens-from n (+ i 2)))
    0))
```

A measure from a guard needs an ordering test such as `(< i n)`. When
termination depends on a quantity no guard names, give `ann` a
Verus-style `:decreases` measure. Here the guard is `not=`, which says
nothing of which way `i` goes:

```clojure
(defn upto [n i]
  (if (not= i n)
    (inc (upto n (inc i)))
    0))

(ann upto [Nat Nat -> Nat]
  {:requires (fn [n i] (<= i n))
   :decreases [(- n i)]})
```

Don't write a measure writ finds: try without, and add one when the
check says a call `does not descend`.

Each self-call must make the measure smaller lexicographically. With
`:decreases [m n]`, either `m` decreases and `n` may do anything, or `m` stays
equal and `n` decreases. The decreasing value at the callee must also be
nonnegative, so no call may take the measure below zero. The proof may use the
call site's arithmetic guards and the caller's `:requires`. The recursive
arguments must also satisfy the callee's `:requires`: a false precondition at
the next entry cannot make termination vacuously true.

A measure is a nonempty vector of expressions over the fn's parameters and
their `let` aliases. In the linear integer fragment (integer literals, `+`,
unary and binary `-`, `inc`, `dec`, multiplication by an integer literal, and
`quot`, `rem` or `mod` by a nonzero integer literal), writ proves each
recursive call directly with its solver and accepts the result only when the
certificate replays. An invalid call reports the substituted measure and a
parameter counterexample when one is available. Any other measure, such as
`(count xs)` or `(* n n)`, becomes proof-required laws, as described below.

A measure may differ by the arguments. A conditional measure,
`(cond test [m ...] ... :else [m ...])`, is the vector of the first clause
whose test holds, its last clause `:else`. `bounce` walks `i` to `n` from
either side, and no one linear measure decreases at both of its calls;
the distance to `n` does:

```clojure
(defn bounce [n i]
  (cond
    (< i n) (bounce n (inc i))
    (> i n) (bounce n (dec i))
    :else i))

(ann bounce [Nat Int -> Int]
  {:decreases (cond (< i n) [(- n i)]
                    :else   [(- i n)])})
```

It is still one measure of the arguments, so it stays sound: at each call
the measure of the call's arguments, by whichever clause holds of them,
must be below the caller's, by the caller's clause. A call that passes
from one clause to another is held to both. Clauses of different lengths
are padded with 0, and each element reads as an `if` over the tests,
which the solver takes exactly. A counterexample names the clause that
holds at each end; with `[i]` in place of `[(- i n)]`, a climb from below
that reaches `n` is refused:

```
Writ: recursive call to `bounce` does not decrease (cond (< i n) [(- n i)] :else [i]); substituted measure [...]; counterexample {n 1, i 0}; there the caller's measure is the clause (< i n) [(- n i)] and the call's :else [i]
```

The tests are read in the same linear fragment; a clause outside it makes
the whole measure proof-required laws, as below (`measured_bounce_spec.clj`).
A `loop-spec`'s `:decreases` is a vector.

Like structural descent, a measure proves termination for arguments of the
declared types. writ's types are gradual, so a value whose type is unknown
statically, such as the ratio `(/ n 2)`, can reach an `Int` parameter.
Instrumentation catches it at runtime; the static check does not.

Explicit measures govern self-calls and a tail `recur` that rebinds the fn's own
parameters. A `loop`/`recur` uses the loop rules below, and a named local fn
always keeps the structural rule. Fns that call each other use the
structural rule only, as described under Mutual recursion. `plan` prints the measure with the signature. This
evidence concerns termination only; behavioral laws still need their own tests
or proofs.

### Termination laws

Structural descent covers `rest`, `next`, `drop` and `dec` under a test, so
a walk down a list needs no measure. One outside the linear fragment, such
as `(count xs)` for a descent writ cannot see in the code's shape, needs
no extra declaration beyond the measure. Each named
self-call or function-tail `recur` generates a law named `walk-list:decreases:1`,
`walk-list:decreases:2`, and so on in source walk order. The law contains the
call's exact path conditions, caller `:requires`, actual arguments, and
lexicographic measure obligation, and the ordinary prover proves it:

```clojure
(ann walk-list [(List Nat) -> Nat]
  {:decreases [(count xs)]})
```

Every generated law **requires proof**, even under `{:prove false}` or
`{:require :tested}`. An unproved one fails the report with the call, the
substituted measure and the goal the prover got stuck on. There is no fallback
to runtime sampling, structural descent, or the linear solver.

When the prover needs help, put a lemma in the proof namespace and cite it.
`decreases-via` gives a hint to every termination law of one fn, while an
ordinary `hint` on a generated name takes precedence for that call alone:

```clojure
(proof-of my.walk-list-spec)

(lemma count-rest
  (forall [xs (List Nat)]
    (=> (seq xs)
        (and (<= 0 (count (rest xs)))
             (< (count (rest xs)) (count xs))))))

(decreases-via walk-list {:use [count-rest]})       ; every call of walk-list
(hint walk-list:decreases:1 {:use [count-rest]})    ; or just this one
```

The hint map accepts the same `:use`, `:induct`, `:vary`, `:strategy`, and
`:fuel` options as `hint`. Next-entry `:requires` and `Nat` preservation remain
separate mandatory checks. If their linear translation is unsupported, they
become proof-required companion laws too. An unreachable recursive branch may
be proved without a runtime hypothesis witness, since it cannot affect
termination; a concrete runtime counterexample still fails. Termination laws do
not participate in impostor adequacy, but their ordinary runtime tests, proof
traces, caches, assumption closure, and bundle replay remain in force.

Some nonlinear facts exceed the ordinary prover. State those as an explicit
`(assume name proposition)` in the spec and name the assumption in `:use`. The
report and bundle then show that external trust in `assumptions-used` rather
than disguising it as a proof.

This covers self-calls, function-tail `recur`, and the measure of a
`loop-spec` (see [Loops](#loops)); measures on fns that call each other and on
named local fns remain unsupported. See
`test/writ/spec_demo/termination_count_spec.clj` and
`test/writ/spec_demo/termination_square_spec.clj` for complete examples.

### Loops

A `loop` terminates by structural descent, or, like a recursive fn, by a
measure read off its guard and certified. This loop needs nothing:

```clojure
(defn sum-evens [n]
  (loop [i 0 acc 0]
    (if (< i n)
      (recur (+ i 2) (+ acc i))
      acc)))
```

Use `loop-spec` when a loop needs an invariant to prove the fn's `:ensures`, or
a measure no guard names. The implementation remains plain Clojure; the
contract belongs beside the fn's `ann`:

```clojure
(ann count-to [Nat -> Nat]
  {:ensures (fn [n r] (= r n))})

(loop-spec count-to [i sum]
  {:invariant (fn [i sum] (and (<= i n) (= sum i)))})
```

The invariant says only what writ cannot find: `i` stops at `n`, and
`sum` follows it. That `i` never goes below zero writ knows already,
since it proves every `Nat` binding stays nonnegative, and the measure
`(- n i)` it reads off the guard.

The binding vector is positional. Here `i` and `sum` mean the loop's first and
second bindings even if the implementation calls them `x` and `acc`; the
invariant and measure may also use the fn's parameters. Both keys are optional.
Without `:invariant` it is `true`. Without `:decreases` writ reads a measure off
the guard, here `(- n i)`, and keeps it only if its certificate checks. Give
`:decreases [(- n i)]` explicitly when no guard yields one. Measures are
lexicographic and use the same linear integer fragment as `ann :decreases`.
Invariants support integer comparisons and arithmetic, booleans, `and`, `or`,
`not`, `if`, and `let` in that fragment.

The supported shape is one tail `loop` whose body branches, through `if`,
`cond`, `when`, `case`, `let` and `do`, to tail `recur`s and normal return
expressions. Each `recur` and each exit has its path: the tests on the way
to it, a `case` arm's as `(= scrutinee constant)` and its default's as the
negation of every arm's. A loop can branch to as many `recur`s as it needs:

```clojure
(defn pairs [n]
  (loop [i n k 0]
    (if (pos? i)
      (if (>= i 2)
        (recur (- i 2) (inc k))
        (recur (dec i) (inc k)))
      k)))

(loop-spec pairs [i k]
  {:invariant (fn [i k] (<= k (- n i)))
   :decreases [i]})
```

Every `recur` must be in tail position, at the end of its path, and there
must be at least one path that exits. This must hold after macroexpansion
too: a `doseq` in an exit, or a macro that writes a `recur` somewhere else,
takes the loop outside it. A `case` with no default throws when no arm
matches, so that path has no exit to prove. A loop binding gets an integer
measure only when its initial value is an integer literal, an integer
parameter, or core integer arithmetic on those, never `/`, `double` or a
user fn. Nested or multiple loops, local fns, early returns, and nonlinear
invariants are rejected explicitly rather than sampled or skipped. A path
test the solver cannot read, such as `(seq ys)` or `(= state :idle)` on a
keyword binding, is left out of what the certificates assume, which only
makes them harder to prove.

A `:decreases` outside the linear fragment, such as `(count ys)` or
`(* i i)`, or any measure of a fn named by `decreases-via`, is proved as the
laws `f:loop-decreases:N` instead of certificates, one per `recur` in the
order they appear, exactly like a recursive fn's `f:decreases:N`:
proof-required, hinted by `decreases-via f` or `hint f:loop-decreases:2`,
and never downgraded to tests. Each law quantifies over the fn's parameters
and the loop bindings the measure reads, under `:requires`, the invariant
and the tests on the way to its `recur`:

```clojure
(loop-spec steps [i k]
  {:decreases [(* i i)]})

(assume square-shrinks          ; nonlinear: beyond the prover
  (forall [i Nat]
    (=> (pos? i)
        (and (<= 0 (* (dec i) (dec i)))
             (< (* (dec i) (dec i)) (* i i))))))

;; proof namespace
(decreases-via steps {:use [square-shrinks]})
```

A binding the law reads must keep one type round the loop: a `Nat` or `Int`
binding rebound to integer arithmetic, a list rebound to its `rest` or
`next`, or any binding left as it is, at every `recur`; anything else is
refused. A path test on a binding the law cannot quantify is left out. If
a law fails on a value, the fn may not terminate, so writ does not run it
in the other laws' trials (they fail with "not run"). An event loop over a
list of keywords gets a law per arm, with no lemma:

```clojure
(defn tally [events]
  (loop [evs events n 0]
    (if (seq evs)
      (case (first evs)
        :inc (recur (rest evs) (inc n))
        :add2 (recur (rest evs) (+ n 2))
        :reset (recur (rest evs) 0)
        (recur (rest evs) n))
      n)))

(loop-spec tally [evs n]
  {:decreases [(count evs)]})
;; tally:loop-decreases:3 is
;; (forall [evs (List Keyword)]
;;   (=> (and (seq evs) (= (first evs) :reset))
;;       (and (<= 0 (count (rest evs))) (< (count (rest evs)) (count evs)))))
```

See `test/writ/spec_demo/loop_lemma_spec.clj`,
`test/writ/spec_demo/loop_lemma_count_spec.clj` and
`test/writ/spec_demo/loop_events_spec.clj`.

Writ proves four things with replaying solver certificates:

- **Entry:** the initial bindings and the fn's `:requires` establish the
  invariant.
- **Preservation:** at each `recur`, the current invariant and the tests on
  its path imply the invariant on the recurred values. Every inferred `Nat`
  binding is separately proved to stay nonnegative there, so later
  iterations may rely on that fact.
- **Termination:** at each `recur`, under the same hypotheses, the measure
  decreases lexicographically and its decreasing component stays
  nonnegative (or, as above, the law `f:loop-decreases:N` says so).
- **Exit:** at each exit, the invariant and the tests on its path imply the
  fn's `:ensures`, with that return expression substituted for its result.

A failure names its stage, and in a loop with several `recur`s or exits,
which one and its path:

```text
Writ: recur does not decrease the loop measure at recur 1 of 2, (recur i (inc k)) when (pos? i) and (>= i 2), is not satisfied; obligation ...
```

It shows the obligation and solver counterexample when
one exists, and says what to inspect. In particular, an exit counterexample
does not uniquely blame the guard, invariant, return expression, or
postcondition. Unsupported formulas and unknown solver results fail the static
check; they are not treated as success.

A valid exit certificate makes `f:ensures` **proved**, not merely tested, while
its generated runtime tests and impostor checks still run. Bundles carry the
loop source, the contract (with any inferred measure), and every stage's
certificate. Replay regenerates the obligations from the law proposition and
implementation, then checks the certificates without proof search. `plan`
prints the loop contract. A bundle whose loop measure is proved by laws
must hold every `f:loop-decreases:N` the loop's source gives, each stating
what writ regenerates from it.

### Refinements

A refinement is a type and a predicate. With no predicate it is a name
for a type, `(refine Ball (Tuple Column Row Pace Spin))`, which may still
take `{:build f}`:

```clojure
(refine Paddle [y Int] (<= 0 y (- H PH)))
(refine Ball   [b (Tuple Column Row Pace Spin)] true)
(refine Green  [l (Tuple Keyword Nat)] (and (= :Green (first l)) (<= (second l) GREEN)))
```

It goes wherever a type goes: in an `ann`, a `forall`, a graph's states,
another refinement. Its values are generated to satisfy it -- an integer
range is found once and sampled near its bounds and the spec's own
numbers, where code tends to break -- so a law never folds random inputs
into shape. The prover takes the predicate as a hypothesis, and the
static check sees the base type. `refine` also defines the predicate, as
`Paddle?`, for laws to use.

Other values are found by drawing from the base type and keeping those
that meet the predicate. A field the predicate pins is set before the
predicate judges the value: in `(refine Placed [o Order] (and (= :placed
(:status o)) (unpaid? o)))`, with `(defn unpaid? [o] (and (zero? (:paid
o)) (zero? (:refunded o))))`, the drawn order gets `:status :placed` and
zero amounts, read through the spec's one-line fns. `(= c (:k o))`,
`(zero? (:k o))`, `(nil? (:k o))` and `(= (:a o) (:b o))` pin a field, and
`(first t)`, `(second t)` and `(nth t i)` a tuple's position. A predicate
a random value rarely meets in any other way
starves: a receipt whose total is the sum of its items, a library whose
members' loan counts match the copies they hold. The check fails, naming
the refinement, when 5000 candidates in a row are refused, or when fewer
than one in 200 of the candidates of size 20 or more meet it: the values
it finds then are the few small ones a draw happens on, a receipt with no
items, and the laws would be tested on little else. Once a refinement
starves, the rest of the check's draws of it fail at once. `{:build f}` names a fn
of the spec that makes any value of the base type one of the refinement,
and its values are drawn through it:

```clojure
(defn settle [r] (assoc r :total (reduce + 0 (:items r))))

(refine Receipt [r {:items (Vec Nat), :total Nat}] (= (:total r) (reduce + 0 (:items r)))
  {:build settle})
```

The predicate still decides: a built value it rejects is a mistake in
the builder, and the check says so.

When a fn returns a value outside its refinement, the report says which
rule it breaks. writ follows the predicate through the spec's helpers of
one expression, through `and` to the clause that fails, and through
`every?` and `not-any?` to the element that breaks them:

```
`lend` returns Lib, but returned {...} for arguments [...]: it breaks
(= (:loans m) (lent-to l (:id m))), at (:members l) key 0, m = {:id 0, :loans 0},
(:loans m) => 0, (lent-to l (:id m)) => 1
```

Every law that runs into such a value fails because of it, so the report
names the fn first, once, with the laws it explains, and shows one of
them in full: `` `lend` returns values outside Lib: fix it first; laws
that fail because of it: desk:lib:lend, lending-marks-the-copy ``. The
other failures follow.

Whichever way a refinement's values are made, writ sets one of their
integers, now and then, to a number the code or the spec mentions, or
one either side of it, and keeps the change when the value is still one
of the refinement. Those are the inputs that tell `<` from `<=`: a
member owing exactly the 500 at which borrowing stops. A law that is only
tested is also run where a sum or other computed term it compares with a
number equals that number or one either side, at inputs the solver finds.

### The state graph

In a spec without `:in` or `:out`, the graph's states are types (this
section) or values (see [Graphs of values](#graphs-of-values)), and the
`graph` form opens with a map. A behaviour spec's graph is its steps
instead (see [Behaviour specs](#behaviour-specs)).

A spec's states are types, refinements most often, and its steps are the
`ann`s of the fns that move between them. An ann from a declared type --
a refinement, a brand or a `data` type -- into one is a step: from the
state its state parameter takes to the states its result may be in.

```clojure
(ann tick [Green -> (Or Green Yellow)])
(ann tick [Yellow -> (Or Yellow Red)])
(ann tick [Red -> (Or Red Green)])

(graph {:name signal :start [Green [:Green 0]]})
(before Yellow Red)
```

A fn that steps from several states has an ann for each, and its
signature is their join: `tick` takes `(Or Green Yellow Red)`. A call must
fit one of its anns, and its result must fit that ann's result. The
state parameter is the first of a declared type, else the first: `(ann
insert [Nat Sorted -> Sorted])` steps from `Sorted`. The `graph` form
holds only the rules, naming states by their types; a state goes by its
type's name in lower case, `InStock` as `:in-stock`, in law names. A spec
with no rules may leave the graph form out. `:name` names the graph in
its laws, `signal:yellow:tick`; without it the graph takes its target's
last part. A graph of types has no rows: its steps are the anns.

A `data` type's constructors are states too. With `(data Door (Opened
Nat) (Shut Nat))`, `Opened` is the doors built with `Opened`, so `(ann
close [Opened -> Shut])` is a step with no refinement written, and the
prover reads `Opened?` as `(= :Opened (first d))`. A refinement the spec
writes of the same name stands in its place.

Not every ann is a step. One whose result is plain -- a query, a count --
or that builds a value from plain types is a signature only, and so is
one over the type the states refine, `(ann pay [Parcel Nat -> Parcel])`
beside `(ann pay [Placed Nat -> Paid])`: it says what `pay` does with any
parcel, and the step says where a placed one goes. A result that is a
tuple of states leads back round: `(refine Added (Tuple Links String))`
gives `Added` the steps `first` to `Links`.

writ checks the graph three ways:

- **Each step is a law.** A step is an obligation named for the graph,
  the state and the fn, `signal:yellow:tick`, run and proved like any
  law: the fn takes every value of its state into one of the states it
  names, and it never throws. The law is the target's predicate applied
  to the call, `(Sorted? (isort xs))` read as `(ascending? (isort xs))`,
  so it is proved the way the spec's own laws are. A step that breaks it
  is reported with the state it breaks on:

  ```
  law `signal:yellow:tick` fails for
    l = [:Yellow 5]
    a tick from yellow must land in yellow or red
  ```
- **Each step is taken.** A step only bounds the code, and code that
  never leaves its state keeps every bound. So each target is also a
  law, `signal:green:tick->yellow`: some value of the state, and some
  arguments, land there. A signal stuck on green fails it:

  ```
  law `signal:green:tick->yellow` fails
    the graph says a tick can take green to yellow, but no generated green does
  ```
  Some steps no generated value takes, because their arguments must
  agree with each other: a reply answers a request only when it carries
  the alias the request made, and two values generated apart never share
  one. `:witnesses {[From To] [value arg ...]}` gives such a step an
  example, a value of `From` and the fn's other arguments, which the
  check tries before generating any:

  ```clojure
  (ann answer [Msg ReqId -> (Or Answered Unanswered)])

  (graph {:name response
          :witnesses {[Msg Answered] [[:a 1] [:Req :a :m :srv]]}})
  ```
- **The graph's own rules.** `:start` names a state, or `[State value]`
  with a value in it; every state must be reachable from it; `:final`
  states must be reachable from every state; `(never A B)` says no path
  leads from A to B, and `(before A B)` that every path from the start
  to B passes A. A rule may name a declared type no step reaches, a
  final state the code never gets to.

What that adds up to: with every step proved, `never` and `before`
hold for every run of the code, since a run only takes steps the graph
has. Reachability and `:final` are about the steps, each of which some
value of its state takes; they do not promise that a run from the start
gets there.

A state that is reached from the start and has no steps out must be
`:final`: absence of a way out is not the same as an end, so the graph
says which states a run may stop in. When a state reached from the start
can reach no final state, the report shows the loop that keeps it there:

```
graph `spin` breaks its own rules
  from :a no final state can be reached: it loops :a -> :b -> :a
```

**Invariants.** `(at State (fn [v] pred))` says what always holds of a
state's values, whichever step they came in by; the predicate may also
name a one-line spec fn of one argument. Every step that may land in the state
carries the predicate in its law, so a landing in `:hot` must be a `Hot`
and hold it too, and a `[State value]` start must satisfy it. Every step
out of the state may assume it: a step keeps an invariant when it holds
before the step, so one that holds only by induction, such as an even
count that climbs by two, is kept, and with the start holding it every
run does. A start named by its state alone, `:start Hot`, may be any
value of it, so steps out of the start state then assume nothing; give
the start a value to have them. An invariant the state's own refinement already implies is
vacuous and fails, as a vacuous law does: say what a landing must keep
that the type does not.

```clojure
(at Hot (fn [g] (even? (second g))))
```

**The step forms.** The anns are the graph's edges: `(ann withdraw [Open
Nat -> Open])` is the edge from `Open` to `Open` by `withdraw`, with a
`Nat` beside the state. Writing the graph as rows instead would say each
ann's types again, and a step of a graph of types is any fn on a state,
with any arguments, not one routed step of one input. So the edges stay
anns, and what a step does beyond its types is said by three forms, the
same ones a behaviour spec uses: `when` (a guard), `changes` (a frame)
and `by` (who may take it). Each names the step by its fn, every ann of
it that is a step, or by `[State fn]`, the ann that steps from `State`,
and takes one value for the step or a map of its targets to values.

**Guards.** A step can be taken only under a test. `when` gives it as a
`(fn [state arg ...] test)` taking the fn's own arguments in the fn's
order, and `:else` says what the step does when the test fails: `:keep`
(the default) leaves the state as it was, and a type lands there instead:

```clojure
(ann withdraw [Open Nat -> Open])
(when withdraw (fn [a amt] (<= amt (second a))))
(ann close [Open -> Closed])

(graph {:name account :start [Open [:Open 10]] :final [Closed]})
```

```clojure
(when [Green stop] (fn [l n] (pos? n)) :else Yellow)
```

The step law, `account:open:withdraw`, holds under the test, and so do
its steps. Three more laws come with the guard.
`account:open:withdraw:refused` says a refused withdrawal leaves the
account as it was: code that empties the account instead fails it.
`account:open:withdraw:when` says some value passes the test, since a
guard that never holds means the step can never be taken. And for a test
that is an `and`, `:when.1`, `:when.2`, ... say each clause fails while
the others hold. A clause that never fails on its own rules out nothing
the others do not: `(<= 0 amt)` on a `Nat` amount is such a clause.

`when` is still `clojure.core/when` inside a fn, and at the top level
wherever its first argument is not a step: an ann's fn, `[State fn]`, or
a name nothing resolves yet (an ann that comes later).

**Actors.** Who may take a step is a guard on who is taking it. A graph
names the argument that acts, by its type, and the key of it that holds
its role; `by` says which roles may take a step:

```clojure
(refine User [u {:id Nat, :role Role}] true)

(ann deposit [Open User Nat -> Open])
(by deposit #{:owner :clerk})
(ann close [Open User -> Closed])
(by close #{:owner})

(graph {:name vault
        :start  [Open [:Open 0]]
        :actors {:type User :role :role}
        :final  [Closed]})
```

`by` is a guard, joined with the step's own `when` if it has one (the
own guard's clauses come first, and the role test is the last clause), so
the laws of a guard come with it: a step by one of the roles lands where
the ann says, and one by anyone else is refused and leaves the state as
it was. A close a clerk can make fails `vault:open:close:refused`:

```
law `vault:open:close:refused` fails for
  user = {:id 0, :role :clerk}
  v    = [:Open 0]
  taken by anyone but :owner, a close from open must leave it as it was
  (close v user) => [:Closed 0]
```

`plan` prints, per role, the steps it may take. Without `:role` the
acting value is the role itself.

**Frames.** On a record state, `changes` says which keys a step may
change. Every other key must come through as it was, whether the record
names it or not:

```clojure
(ann award [Fresh Pos -> Active])
(ann award [Active Nat -> Active])
(changes award [:points])
```

`membership:fresh:award:frame` is the law `(same (dissoc (award m pos)
:points) (dissoc m :points))`, run and proved like the step's own, and an
award that also rewrites the email fails it. A frame compares with `same`,
`=` with a NaN the same as itself: a NaN the step passes on untouched, under
a key the record does not name, is as it was.

```
law `membership:fresh:award:frame` fails for
  m   = {:email "", :id 0, :nick "", :points 0}
  pos = 1
  a award from fresh may change only :points, and must keep every other key as it was
  (dissoc (award m pos) :points) => {:email "!", :id 0, :nick ""}
  (dissoc m :points) => {:email "", :id 0, :nick ""}
```

An entry of `changes` may also be a path into the state, whose parts
can be the step's own arguments, `(arg 1)` the first after the state:

```clojure
(ann lend [Lib Nat Nat -> Lib])
(changes lend [[:copies (arg 2)] [:members (arg 1)]])
```

says `lend` changes only the copy it lends and the member it lends to.
Everything else in the library, the other copies and members included,
stays as it was.

A guard may also name a fn of the spec, of one expression, that takes
the step's arguments in its order: `(when lend lendable?)`. The laws
then use the same `lendable?`, so the guard is said once, and each
clause of its `and` still gets its own law.

A step whose outcome depends on its inputs gives a guard per target, and
`changes` a frame per target (or one for all of them):

```clojure
(ann withdraw [Open Nat -> (Or Open Overdrawn)])
(when withdraw {Open covered?, Overdrawn short?})
(changes withdraw {Open [:balance], Overdrawn [:status :fee]})
```

Each case, in the order the map gives them, has its own laws,
`bank:open:withdraw#1` and `#2` with their frames. Where no case holds
the step is refused and keeps the state, `bank:open:withdraw:refused`.
No two cases may hold at once, `bank:open:withdraw:cases`, so a spec
that leaves a withdrawal of exactly the balance to both fails at that
input. A target takes one guard, so two cases into one state are one
case whose guard is the `or` of theirs.

`:tested {[State f] "why"}` in the graph lets a step off proof, with the
reason, as a law's `{:require :tested :because "why"}` does; `:tested
{State "why"}` does it for every step out of a state.

An ann's old options (`{:when .. :else .. :cases .. :changes .. :by ..
:tested ..}`) are refused, pointing at [the migration
doc](docs/migrating-to-behaviour-graphs.md); `jolt
bin/migrate_behaviour.clj` rewrites them as these forms.

A graph may also give a model of its states: `:model {:view items
:steps {enqueue put, dequeue take-one}}`, where `items` is a spec fn
from a state to a simpler value, and each step fn named has a spec fn
that does the same to that value. Each such step gets one law,
`queue:q:dequeue:model`: the step, then the view, equals the view, then
the model's step. A queue kept as two vectors is then said once, as one
vector, and a `dequeue` that takes from the wrong end fails it.

`changes` goes with `when` too, and then the frame holds under the
guard. It needs a record state and names only the record's keys.

**Runs.** `:runs N` walks N runs through the real fns from a `[state
value]` start, up to `:depth` steps each (default 20). At each step it
takes a step chosen by the seed, with generated arguments. On every
other guarded step it looks for arguments the guard takes, drawing the
state's own integers and their neighbours too, since a guard like
`(= amt (:total o))` compares an argument with the state; the other steps
take their first draw, so refusals are walked as well. Each landing
must be in a state the step allows (for a refused step, the state it
stays in or its `:else`) and hold that state's invariants, and every
final state reached by the graph must be reached by some run. When the
seeded runs miss a final state, runs are walked toward it, each step
taking a step that brings it closer. A final state still not reached is
reported with the guard that refused every step, when one did. A run finds
what sampling each state apart can miss, a value only a long climb from
the start produces:

```
graph `counter` breaks on its runs
  a step takes [:High 95] to [:High 96], which is in none of :high
    walked :low -> :low -> ... -> :high
    (replay with {:seed 42})
```

States must say what sets them apart. Two states that are aliases of
one type, `(refine Unsorted (List Nat))` and `(refine Sorted (List
Nat))`, fail the check: a value of one is a value of the other, so a step
between them checks the type and nothing else. Make the state that means
something a refinement with a predicate, `(refine Sorted [xs (List Nat)]
(ascending? xs))`, and the step into it is the law. For the same reason a
step may not land in an alias beside refined states: every result is in
the alias. Define a refinement with the same helpers the laws use, so the
prover sees one vocabulary.

pong's graph has four states, one per phase of a game, each a refinement
of the game's tuple; its four steps are proved from the code, so no
sequence of key presses ever takes a game out of them.

A spec written with an older form, `(graph g {rules})` or `(graph g
{:states ... :edges ...})`, is refused with a message pointing at [the
migration doc](docs/migrating-to-behaviour-graphs.md); `jolt
bin/migrate_behaviour.clj path/to/x_spec.clj` rewrites it.

`(spec/mermaid 'my.spec {:graph 'signal})` draws a graph as a mermaid
`stateDiagram-v2`, and `(spec/plan 'my.spec)` prints it with the rest of
the plan; see [Other entry points](#other-entry-points).

### Graphs of values

Some code is a state machine: a screen flow, a protocol, an order's
lifecycle. Its meaning is a transition table, and a table can be checked
exhaustively instead of sampled. A graph whose states are values and
whose single step is one fn says so: `:step` names the fn, and each row is
a state and the state each event takes it to. The first row's state is
the start.

```clojure
(data Screen Logo Title Options Gameplay Paused Ending)
(data Event Timeout Confirm Configure Back Pause Finish Quit)

(ann next-screen [Screen Event -> Screen])

(graph {:name screens :step next-screen :final [[:Title]]}
  [:Logo]     {[:Timeout] [:Title]}
  [:Title]    {[:Confirm] [:Gameplay], [:Configure] [:Options]}
  [:Options]  {[:Back] [:Title]}
  [:Gameplay] {[:Pause] [:Paused], [:Finish] [:Ending]}
  [:Paused]   {[:Pause] [:Gameplay], [:Back] [:Gameplay], [:Quit] [:Title]}
  [:Ending]   {[:Confirm] [:Title]})

(never [:Title] [:Logo])
(before [:Gameplay] [:Ending])
(before [:Title] [:Gameplay])
```

writ checks two things. First, the code against the table: the step fn
is run on every state and every event, and each answer must be the
row's, or the same state where the row lists nothing. The states and
events come from the step fn's `ann` when their types are data whose
constructors have no fields; otherwise `:states` and `:events` list
them. Here that is 42 pairs, all of them:

```
graph `screens`: `next-screen` does not follow its table
  (next-screen [:Title] [:Pause]) is [:Paused], but the table says [:Title] (no transition listed: the state stays)
```

Second, the table against its own rules:

- every state is reachable from the start
- `:final`: from every reachable state, some final state can be reached,
  so nothing is a trap
- `(never a b)`: no path leads from `a` to `b`
- `(before a b)`: every path from the start to `b` passes through `a`

A broken rule is reported with the path that breaks it:

```
graph `screens`: the table breaks its own constraints
  from [:Options] no final state can be reached
  [:Title] must never lead to [:Logo], but it does: [:Title] -[:Confirm]-> [:Gameplay] -[:Pause]-> [:Paused] -[:Quit]-> [:Logo]
```

A start with no transitions has an empty row, `[:Idle] {}`. `:name`
names the graph in the report; it is the step fn otherwise. A spec may
have graphs of values beside its graph of types; a `never` or `before` of
two values goes to each graph of values that has both states, and one
that names a state none has fails the check.

The table also takes part in the adequacy check as a law would, so a
graph of values alone pins its step fn down. `(spec/mermaid 'my.spec
{:graph 'screens})` draws the table as a mermaid `stateDiagram-v2`.

A graph of values and a graph of types differ where it matters. A graph
of values' states and events are values, its start is a value, and its
table is exact: every pair is run, and a pair the table doesn't list must
keep the state. A graph of types' states are types, `:start` is a
state's name (or `[state value]`), and an edge says where a step may go
and that it can: pairs the graph doesn't list are unconstrained. Use
values when the meaning is a finite table, and types when the states are
sets of values.

### Data paths

`calls` says which fns are called. It doesn't say what they are given: a
fn can call every layer the spec names and still hand the second one the
raw input, throwing the first one's work away. `calls` with the fn's
parameters and chains after them states the path the data takes:

```clojure
(calls handle [req]
  [req normalize respond :result]
  [normalize :result])
```

The vector after the fn names its parameters, by position, so the spec
never depends on what the code calls them. Each chain after it is a path,
and every link must reach the next:

- `a` reaches fn `b` when some call the fn makes to `b` is passed a value
  that comes from `a`: from the parameter `a`, or from what a call to fn
  `a` returned, directly or through other calls.
- `a` reaches `:result` when what the fn returns comes from `a`. A
  branch's test counts, so a check that decides the answer reaches it.
- A lambda passed to a fn, as in `(map (fn [x] (step x)) xs)`, is given
  that call's other arguments, and so is a fn passed by name. A loop's
  bindings carry what each `recur` passes.

The check reads the fn's source. A chain that the code breaks names the
link:

```
the flow of `handle` is not the one the spec gives
  `respond` is never given anything that comes from `normalize`
  what `handle` returns does not come from `normalize`
```

A chain names only parameters and fns; a name that is neither, or a
parameter count that doesn't match, fails the check. Like `calls`, a
chain may be about a fn of another namespace, such as an effect shell. A
fn a chain names is a step of the plan, like a graph's step fns. Between
the steps of a behaviour graph the data chain checks what each step is
handed (see [The data chain and frames](#the-data-chain-and-frames)); a
chain says how data moves inside one fn, a step included. It was the
`flow` form.

## Running the check

`(writ.spec/check 'my.sort-spec)` returns a report map:

```clojure
{:ok          true
 :spec        my.sort-spec
 :target      my.sort
 :static      {:ok true}
 :laws        [{:law sorted :status :proved :evidence #{:test :writ-proof} :assumptions-used [...] ...}
               {:law smallest-first :status :tested :evidence #{:test} :trials 100 ...} ...]
 :proof       {:require :tested :proved 6 :tested 1 :laws 7}
 :gaps        []                ; fns the laws don't pin down
 :rejected    [{:fn isort ...}] ; per fn: its laws and the stand-ins they rejected
 :calls       [{:fn handle :calls [normalize respond] :status :ok} ...]
 :flows       [{:fn handle :chains ["req -> normalize -> respond -> result"] :status :ok} ...]
 :graphs      [{:graph sorting :status :ok :states 2 :edges 2} ...]
 :machines    [{:machine screens :status :ok :states 6 :events 7} ...]
 :unspecified []                ; public fns with no ann: each fails the check
 :off-graph   []                ; signed public fns no graph or chain names
 :open-outcomes []              ; behaviour steps whose outcomes the code doesn't show
 :behaviour-notes []            ; behaviour steps whose laws walk the graph, routes left unchecked
 :message     "writ.spec: my.sort-spec against my.sort: ok\n  `insert`: ..."}
```

It works in three stages, and each runs only if the one before passed.

1. **Static.** writ reads the target's source from the classpath, puts the
   `ann` types on its `defn`s and checks it (see below), and checks a
   behaviour spec's graph, its steps' outcomes and its routing (see
   [Behaviour specs](#behaviour-specs)). If this fails,
   `:static` carries the error and no law runs. Nor does one run when a
   helper of the spec shares a name with a public fn of the target;
   `:ambiguous` names it.
2. **Laws.** Each law gets a `:status`:
   - `:vacuous`: it holds whatever the code does, so it fails; see
     [What a spec should say](#what-a-spec-should-say).
   - `:evaluated`: a law with no quantifiers, decided by running it once.
   - `:tested`: a `forall`, run by test.check on generated inputs. A
     failure is shrunk to a small counterexample.
   - `:witnessed`: an `exists`, found by test.check and shrunk to the
     simplest witness.
   - `:inconclusive`: a law over walked runs of a behaviour graph, one of
     which reached `:depth` before it ended; it fails, at any `:require`.
   - `:proved`: a law that passed its tests and that the prover also
     derived from the code's source for every input; see
     [Proofs](#proofs). `:proof` says how, for example "by induction on
     xs, splitting on (<= x xs-h)".

   A tested law has been tested, not proved; the status keeps the two
   apart. A tested law the prover could not prove carries `:unproved`
   with the reason, and `:stuck`: the goals the search could not close,
   deepest in the attempt that got furthest first, each with the
   induction case it was in and the facts it had. The report shows them
   under a law that needs proof; a lemma that proves such a goal from
   those facts closes it. With `{:explain true}`, each law the prover
   tried also carries `:attempts`, one entry a strategy in the order they
   ran, `{:name [:induct xs] :outcome :failed :fuel 3951 :ms 591}`, the
   outcome `:proved`, `:failed`, `:fuel` (it ran out) or `:rejected` (the
   checker refused its proof), and the report shows the stuck goals of
   laws that are only tested too. Each law's `:evidence` is a set of
   `:writ-proof` (proved, evaluated or witnessed), `:test` and `:kernel`
   (writ's kernel checked the law as written), and `:proof` in the report
   counts them. When the spec requires proof, a law that is only tested gets
   `:status :unproved` and fails; see [Requiring proof](#requiring-proof). While laws run, the target's signed fns are instrumented, so a
   value of the wrong type fails at the fn that produced it.
3. **Adequacy.** When every law holds, each signed public fn is swapped for
   stand-ins, and any stand-in that satisfies every law is reported in
   `:gaps`. See [What a spec should say](#what-a-spec-should-say). A
   passing report lists, per fn, how many laws call it and how many
   stand-ins of each kind they rejected, so a fn that only a couple of
   constants were tried against stands out:

   ```
   writ.spec: my.sort-spec against my.sort: ok
     `insert`: 2 laws, 5 impostors rejected (2 constant, 1 pass-through, 2 perturbed)
     `isort`: 2 laws, 5 impostors rejected (2 constant, 1 pass-through, 2 perturbed)
   ```

The `calls` forms are checked once the static stage passes, beside the
laws, and each gets an entry in `:calls` with `:status` `:ok` or
`:failed`, plus `:missing` and `:extra` when it failed (`:unreached` and
`:reached` for the map form). Each `calls` with chains gets an entry in
`:flows`, with `:errors` when it failed. A passing report lists the
signed public fns that no graph or chain names, as `not a step of any
graph`: a public helper is fine, but a reader should see it. Each graph
of values gets an entry in `:machines`; a failed one carries `:mismatches`, one
`{:state :event :expected :actual}` per pair the code gets wrong, and
`:errors` for the table's own rules.

Options: `:target` checks a different implementation against the same spec,
`:trials` is the number of test.check runs per law (default 100), `:seed`
replays a run (default random, reported per law), and `:max-size` is the
largest generated size (default 50). A law the prover does not prove gets
up to 900 more trials after its first 100, a hundred at a time with the
seeds after its own; `:more-trials {:trials n}`
changes that and `:more-trials false` turns it off. `:adequacy false` skips the third
stage, for example while a spec is still being written, and
`:prove false` skips the prover. `:require` sets the evidence every law
needs, in place of the spec's own. `:proof` names the proof namespace
(`false` for none), and `:fuel` gives the prover more rewrites per
attempt. The laws are tested, given more trials and proved over one thread
a processor, and the stand-ins of the adequacy stage are judged the same
way; `:parallel false` runs them one at a time. `:depth` caps the steps a
walked run of a behaviour graph takes, over the spec's own, and `:kernel`
takes the laws on to writ's kernel (see [Laws checked by writ's
kernel](#laws-checked-by-writs-kernel)).

`{:profile true}` adds each symbolic law's quantified-instantiation profile and
a bounded text summary: per-test counts, generation, a few keys, and whether
work remained at the cap. Successive integer keys produce a matching-loop
warning, not a verdict. Profiles are in-memory diagnostics only: they do not
change formulas, proof outcomes, cache keys or bundles, and default reports
leave them out.

Proofs are cached in `.writ-cache/`, one file per spec. Each law's result
is kept under a key of everything its proof can rest on: the law, its
hint, the lemmas it may cite, the definitions it reaches (the fns it calls
and the fns they call, not the rest of the code), the plain data it names,
the signatures and data types, and writ itself. So a check that changes
nothing proves nothing again, and editing one fn keeps the results of the
laws that never reach it. The proof of each law is kept too: on every
check, a cached success is replayed through the checker against the code
as it is now, whether the law's key hit or changed, and only if the checker
rejects it does the search run. A replayed proof is marked `:replayed`;
`:cached` says a semantic cache entry existed, not that replay was skipped.
Since the checker is what a proof rests on, a stale, forged or wrong success
in the cache can't make a law proved. The contracts proved for the code are cached
apart, in one file per implementation, keyed on the code, its signatures
and data and writ, so editing a law or the proof namespace keeps them.
Their traces are kept with them and replayed on every check too: cached
contract rules are never accepted without a fresh check, and an old cache
without traces simply proves the contracts again.
`:cache false` turns it off; `:cache-dir` puts it
elsewhere. Add `.writ-cache/` to `.gitignore`.

A check can also write a standalone proof bundle:

```clojure
(spec/check 'my.sort-spec {:bundle "sort-proof.edn"})

(require '[writ.bundle :as bundle])
(bundle/verify "sort-proof.edn")
;; => {:ok true, :laws [...], :contracts 2, :assumptions {...}, :trusted [...], :nested [...]}
```

The bundle holds the translated prover inputs and proof traces, shared once,
plus the contracts, the evidence of specs this one uses (`:dependencies`)
and of the nested specs its laws rely on (`:nested`), what the check said
of each law it ran (`:statuses`), how each assumption law that held was
tried (`:assumption-trials`) and the sha256 of every source the check
loads (`:sources`). Verification has two halves:

1. It loads the spec. First each source the bundle names is held to the one
   on the classpath (`:source-changed`, `:source-missing`), so nothing is
   loaded that is not the code the bundle was made from. Then it requires the
   spec namespace, its target and proof namespace, and makes every law a check
   of the spec runs, through the check's own code
   (`writ.spec.check/law-statements`): the written laws, lemmas, examples and
   law families; the generated termination, `f:ensures`, `f:total` and
   `f:keeps-requires` laws; graph obligations; and a behaviour spec's step,
   outcome, route, loop, pattern, nested-interface, join and data-chain laws.
   The bundle must match: its `:sources` are every namespace the check loads,
   no more, no fewer (`:sources-mismatch`); its `:statuses` name exactly the
   laws the check runs; each law it proves is one of them, said to be proved
   and stating what the spec gives; each law said to be proved has a proof;
   its assumptions are ones the spec makes, and its dependencies specs the
   spec uses. Each proof must also replay with the arguments a check gives the
   prover for that law, made again from the loaded code: the definitions,
   signatures, types and flags, so a proof of other code, or of the law with
   its totality dropped, is not passed off as this one. Any mismatch is
   refused by name (`:law-mismatch`, `:assumption-mismatch`,
   `:dependency-mismatch`). Each assumption the bundle says held is checked
   again as the check checks it: an assumed signature resolves outside the
   target; an assumption law does not reach the target and passes its trials
   again, with the seed, trial count and size the check used
   (`:assumption-failed` otherwise). The bundle of each nested spec whose
   interface a law relies on must be there, no other, and verify with it;
   neither it nor a used spec's bundle may say its check failed a law
   (`:nested-mismatch`, `:nested-rejected`, `:nested-failed`,
   `:dependency-failed`).
2. It replays every contract and law through the checker, as before, without
   running a test or searching for a proof or counterexample, and rejects a
   cited lemma that was not verified earlier or named as an assumption.

Loading the spec runs its code and its target's, the way a check does:
verify a bundle only where you would run its check. What it buys is that the
bundle's claims are about the spec and code on the classpath, checked against
them, not taken from the bundle. A law the check only tested is in
`:statuses` with its status and carries no proof; verify reports it, and a
bundle that says such a law is proved is refused. A step law the prover could
prove only with its no-throw part dropped (the report says "it threw on no
test (that it never throws is not proved)") replays so and is marked
`:total-unproved` in the result. The content id detects edits, but is not
itself evidence: a changed bundle with a recomputed id still has to match the
spec and replay.

#### Laws checked by writ's kernel

`:kernel true` takes each law writ proved or tested further, to writ's own
port of Lean 4's kernel (`writ.kernel`):

```clojure
(spec/check 'my.sort-spec {:kernel true :bundle "sort-proof.edn"})
;; each law's :kernel is {:status :kernel-checked ...}
;;                    or {:status :not-checked :reason :script-failed ...}
;; the report's :kernel is {:checked 5 :tested-checked 2 :laws 6 :not-checked {:script-failed 1}
;;                          :total {:checked 5 :tested-checked 2 :fns 6 :not-checked {...}}}
```

The law `(forall [x T ...] body)` becomes a Clojure function of its bound
variables that returns true when the body holds and throws when it does not.
writ translates it, with the target's fns and the spec's helpers it calls,
into its Lean model of Clojure, and proves that the model answers `some true`
on every input of the law's types, in each representation writ's generator
draws (a `(List T)` as a vector, a list, a lazy seq and nil). The model's
script proves it and the kernel checks the proof. A law is `:kernel-checked`
only when its theorems rest on no axiom beyond `propext`, `Quot.sound` and
`Classical.choice`.

That goal is stronger than what a writ proof says. A writ proof holds on the
inputs where the law's terms return (writ's trials catch the inputs where they
throw); the kernel's goal also says the body never throws, since the model's
`none` is either a throw or no claim and can't be told apart. A proved law
whose terms throw on some input is not kernel-checked.

A law writ only tested is attempted too, and when the kernel checks it the
report says so: `proved by the kernel, though writ only tested them (2; their
status is still writ's): ...`. Its `:status` stays `:tested` and `:require
:proved` is not met by it; the kernel's verdict is only its `:kernel` entry.
The signed fns' totality laws are counted apart, under `:total`, as writ's
proof count has them. One exception to the rule above: a fn's totality law
the kernel checks meets `{:require :total}`, so the fn counts as proved total
(`6 of 6 signed fns proved total (2 by the kernel, though writ only tested
them: ...)`). Its bundle names those laws in its kernel reference
(`:required`), and `bundle/verify` fails them (`:kernel-required-unverified`)
unless the kernel evidence file is there and checks again.
`{:kernel {:attempt :proved}}` takes only the proved laws (the tested ones are
then `:not-proved`).

`throws?` in a law means what writ means by it: true when evaluating the
expression (realising every lazy seq in its value) throws anything but a writ
error, false when it returns. A law that uses it is first tried with `(throws?
e)` as `(let [_ e] false)`: where the model answers for `e`, Jolt returns and
`throws?` is false. That checks a law that says nothing throws, `(forall [x
Nat] (not (throws? (f x))))`. When that fails the law is tried again in throw
mode, where the model's result tells a throw from no claim (`ret v`, `thr` or
`nc`): `throw` (of a value, or of an `ex-info` whose data cannot carry
`:writ/error`), a fn called with an arity it lacks, `case` with no matching
clause, and the ops that throw on bad arguments (`+ - * < <= > >= inc dec
zero? pos? neg?` on a non-number, `count`, `seq`, `first`, `rest` and the
other seq readers of a boolean, number, char, keyword or symbol, `nth`
outside the collection, past int range or at an index that is no number,
calling nil, a number, a string or a seq, a vector outside its indexes, or any
value with 0 or 3+ arguments) are a throw, each checked against Jolt. So
`(forall [x Int] (= (throws? (non-neg x)) (< x 0)))` is kernel-checked. A throw
inside a fn passed to `mapv`, `filterv`, `reduce`, `some`, `every?` or
`group-by` is a throw where Jolt reaches it: in order over an ordered
collection, stopping where `some` and `every?` stop. `map`, `filter`, `remove`
and `keep` are lazy, and Jolt realises a vector's elements in chunks of 32, so
their callbacks' throws are a throw only where the whole seq is realised (the
argument of `throws?`, through `let`, `if` and macros) and no claim elsewhere,
as is any throw over a hash-ordered collection. Recursion (a loop, a letfn, a
recursive fn) runs on fuel in throw mode too: a throw in it is a throw, and
running out of fuel is no claim. So `(forall [xs (List Int)] (= (throws? (mapv
non-neg xs)) (boolean (some neg? xs))))` is checked, by induction on the list;
a law that needs an argument about a recursion's whole run (a recursive fn's
throw for every list) is not yet, and a law the model cannot show is
`:not-checked` with reason `:throws`. So is a law that is false in the
model: `(= (throws? (at v i)) (>= i (count v)))`, with `at` reading `(nth v
i)`, is, since past int range `nth` throws on Jolt whatever the count (a vector
longer than 2^31 throws at an index inside it); with `(< i 1000)` as a
hypothesis it is checked. The kernel's `throws?` is about plain Clojure: an
argument that breaks a signature is a writ error to writ but a throw to the
model, and only laws writ itself proved or tested are attempted.

A variable of fn type, `(forall [p (-> Nat Bool) xs (List Nat)] ...)`, is
every Lean function `Nat → Bool`, handed to the code as a fn that decodes its
argument and encodes its answer: writ draws pure fns that never throw, so
every fn it draws is covered. Its arguments and result are Nat, Int, Bool,
String, Keyword or Symbol (a result with several representations, such as a
list, is `:unsupported-type`). A call passing the fn to the target's own fn
inlines that fn's source; a recursive one is refused. So ref's
`(every? p (keep-where p xs))` is checked, by induction on the list. A
component's `f:keeps-requires` is checked with each of the component's fns
modelled as writ wraps it, throwing where its `:requires` fails, so the
theorem that `f` returns says every call meets it.

The target's code is modelled from its source: the fns a law calls, and
the fns they call in the target and in the project namespaces it
requires. A fn with no source is refused, never assumed. What it reads:

- private fns and defs, by the names laws give them;
- a multi-arity fn, each arity its own callee, so a short arity that
  fills in defaults for a long one is an ordinary call (arities that
  call each other both ways are a recursion); a law about `f%n` calls
  `f` with n arguments;
- a closed multimethod, as the one fn [Multimethods](#multimethods)
  reads it as, while the methods it has at run time are exactly the ones
  its source defines;
- a fields-only defrecord: `->R` and `map->R` build a record of R's
  class, which `=` tells from any map, as Jolt does, so a law over a
  `record-type` can be checked;
- a def of constant data, `(def rates {:a 1})`, as that literal, when the
  value it loaded is the data its source gives;
- reads of a tagged vector, `(nth r 1)`, `(first r)` and `[o v]`, which
  a behaviour spec's step laws are made of;
- a recursive fn called with a literal argument, `(= (tot nil acc) acc)`,
  a literal string included.

A behaviour spec's composed step laws and its route laws are ordinary
laws and are taken like any other (see [Reading the
report](#reading-the-report)).

A graph's obligations (an edge lands in its targets, keeps its frame, does
what the model's step does, is refused where its guard fails, two cases never
hold at once) and a recursive call's termination obligations are ordinary laws
over the state's and the arguments' types, `(forall [s Open amt Nat] ...)`,
and are taken like any other, a refinement's predicate a hypothesis. A law
whose hypothesis writ found a witness for is checked for its proposition; the
witness stays writ's.

The other laws say why they are not: `:unsupported-type` (a type the model has
no codec for: map keys or set elements other than Nat, Int, Bool, String,
Keyword, Symbol or tuples of them, a data type recursive through another
type, a refinement built by a spec fn other than a record type's `map->R`,
a fn type over more than scalars, or more than 32 representations to
cover; `Any`, maps, sets, doubles and recursive data have codecs), `:unsupported-form` (a form the translator refuses, or a fn whose
source it cannot read: it never assumes one), `:script-failed`, `:budget` (the law's
heartbeats ran out: a count of the kernel's and the meta layer's steps, a step over a
large term costing in proportion to its size, as Lean's `maxHeartbeats`, so the same law stops at the same point on any machine;
10 million a law by default, `{:kernel {:max-heartbeats 20000000}}`), `:timeout` (the
wall-clock safety stop, 10 minutes by default, `{:kernel {:timeout-ms 60000}}`: it
stops work the heartbeats do not count, and unlike `:budget` it depends on the
machine), `:throws`, `:out-of-scope`
(a nested `forall`, and an `exists` such as a step that is taken or a guard
some value passes),
`:not-proved` (only tested, under `:attempt :proved`), `:not-attempted`
(failed, vacuous, closed or witnessed), `:axioms` (a theorem resting on an
axiom beyond Lean's standard three) and `:error` (the route failed, or a
source file did not read: its detail names the file and line). It changes no law's `:status` and
nothing `:require` asks. The first law of a process waits about a minute while
the kernel admits Lean's Init.

What a kernel-checked law rests on is in [the trusted-base
inventory](docs/trusted-base.md#kernel-checked-laws): the kernel is checked
code; that writ's model of Clojure and its translator are faithful to Jolt is
tested against Jolt by kernel evaluation, not proved.

A bundle written with `:kernel` keeps the kernel evidence in a file of its own
beside it, `<bundle>.kernel.edn` (`sort-proof.edn.kernel.edn` above): the
theorems of every law the kernel checked, proved or tested, every declaration
beyond Init they use as a lean4export export, and per law its theorems' names,
models and codecs. It is about a megabyte, so the
bundle carries only `:kernel {:file "sort-proof.edn.kernel.edn" :sha256 "..."
:laws [...]}`, which its id covers. `bundle/verify` reads the file from beside
the bundle, refuses it when its sha256 is not the one named (an edited file,
or another bundle's), and has the kernel admit it again (`:kernel-checked` in
its result; `:kernel-tested` lists those writ only tested, which the bundle
carries no replayable proof of). When the file is missing the bundle's laws still replay, but no
law is reported kernel-checked: `:kernel-checked []` and `:kernel-unverified
{:reason :evidence-missing :laws [...]}`. A bundle value given to `verify` has
no place beside it, so `(bundle/verify b {:kernel-file f})` names the file.

`jolt -M:bench --kernel DIR` tables, per spec, the proved and the tested laws
the kernel checked and why the others were not (`--kernel-proved` for the
proved ones only).

A positional shared-EDN encoding was measured on five real exports in
`bench/bundle-baseline.edn`. It replayed correctly with comparable
verification time, but grew the corpus from 59,487 to 137,991 bytes instead of
meeting the 50% reduction gate, so the bundle format stayed plain EDN. Schema 3
dropped schema 2's `:static` (the target's source text and part of the spec,
carried so verify could rebuild the generated laws without loading anything)
for `:sources` of every loaded namespace, `:statuses`, `:proof` and `:depth`.
Schema 4 adds `:nested` and `:assumption-trials`; verify refuses an earlier
schema.

Assumed signatures and laws are listed as assumptions, not upgraded to proofs.
Checked again or not, a test is not a proof: the result lists each one under
`:trusted`, as `{:fn q :evidence :resolved :laws [...]}` or `{:assumption a
:evidence :tested :seed s :laws [...]}`, with the laws whose proofs rest on
it. The result's `:nested` names each nested spec verified with the bundle
and the laws resting on its interface.

A proof's search guidance, its `:hint`, `:fuel` and the lemmas it cites, is
not compared with what a fresh check would pick. Replay runs no search, so a
hint changes nothing and fuel can only make a replay fail; a proof that
replays holds whatever guided it. Each cited lemma must itself be verified,
earlier in the bundle, in a dependency or as an assumption, stating what it
states there.
Closed or witnessed runtime evidence is listed separately as
`:runtime-evidence`, not as a replayed proof. The result lists the
`:sources` it checked and the bundle's `:statuses`.

A law writ generates says what it says by its name: `f:decreases:1` that f's
self-call decreases its measure, `f:total` that f returns. Since verify makes
every law again from the loaded spec, no law may take a generated name the
spec does not give, and each loop's evidence must be the loop the target's
source has. A law that takes a fn at its totality stands on that fn's
termination laws, so each of them must be proved in the bundle.

A report's `:timings` says where the check's time went, in milliseconds:
`{:static :tests :prover :more-trials :adequacy :graphs :total}`. Each
tested law carries `:test-ms`, the time its first trials took, and a bench
row carries it too.

A spec can build on another's proved laws:

```clojure
(spec my.app {:uses [my.sort-spec]})
```

checks `my.sort-spec` first (from its cache, when that holds), and each of
its laws that is proved is a lemma here, which a proof may cite by its
full name, `my.sort-spec/sorted`. Like a proof namespace's lemmas, they
are not laws of this spec, count toward nothing and judge no stand-in, so
a strong dependency can't make a weak spec look strong. A law of the used
spec that is only tested is not imported, and the report says so. Specs
may not use each other in a cycle.

The used spec's target is a component the code here builds on, and it is
taken at its spec. If the used spec fails its own check, this one fails
too, with that report. The component's signed fns are typed by their
signatures where this target calls them, checked against their
`:requires` while the laws here run, and left folded in the proofs here:
a workflow's proofs rest on the component's laws, so they hold for any
implementation of it that meets its spec. A component's protocol goes in
its `:requires`, and a caller that breaks it fails:

```
law `a-wrong-password-pays-nothing` fails for
  ...
  (checkout accounts user password total) => threw: Writ: `my.auth/charge` requires (authed? s), but is called with [{:user "", :authed false} 0]
```

`test/writ/spec_demo/shop_spec.clj` builds a checkout on
`auth_spec.clj` this way.

### Requiring proof

A tested law has passed some trials; a proved one holds for every input.
By default a spec accepts either, and the report says which each law got:

```
writ.spec: my.sort-spec against my.sort: ok
  6 of 7 laws proved; tested, not proved: smallest-first (each on at least 1000 inputs that met its hypothesis)
```

A law that is only tested runs its first 100 trials and then up to 900
more, since tests are all it rests on. A failure among the extra ones is
reported with the seed that replays it in the first hundred.

Each trial also notes how the law's clauses came out: every comparison
in it, and every part of its hypotheses. A clause the first hundred saw
only one way is turned the other by the solver, under the law's
hypotheses, and the law run there. The extra trials stop once every
clause has gone both ways a few times, and a clause that never turned,
by the trials or the solver, is named:

```
law `spending-stays-within-the-limit`: (<= 0 (count (frequencies (:flags a)))) was never false in 1000 trials, nor at an input the solver found. ...
```

A spec can require proof. Then a law that is only tested fails:

```clojure
(spec my.sort {:require :proved})
```

```
law `smallest-first` is tested, not proved, and the spec requires proof
  the prover: no proof found
  ...
```

`{:require :total}` asks for that and more: every fn's totality must be
proved too (see [Totality](#totality)), where `:proved` leaves it tested.

A single law can ask for more or less than the spec. Letting a law off
proof takes a reason, and every report shows it, so an unproved law can't
go unnoticed:

```clojure
(law sorted {:require :proved} ...)                      ; in a spec that allows tests
(law smallest-first
  {:require :tested :because "the prover has no model of min over a list yet"}
  (forall [xs (List Nat)] ...))
```

`{:require :kernel}`, for a spec or a law, asks that writ's kernel check the law
(see [Laws checked by writ's kernel](#laws-checked-by-writs-kernel)), and the check runs the kernel
for it without `{:kernel true}`. A law the kernel does not take or does not check
fails, and so does one it checked only under an assumption of its own; with
`{:kernel false}` every such law fails. An `exists` law, a graph step's among
them, is not one the kernel takes: give it `{:require :proved}`.

A closed law that evaluates to true, and an `exists` law with a witness,
count as proved: running pure, terminating code on fixed inputs decides
them.

### The proof namespace

When a law holds but the prover can't find its proof, it needs a lemma or
a hint, and those don't belong in the spec: the spec is the contract, and
lemmas are how it is proved. They go in the proof namespace, found by
name (`my.sort-proof` for `my.sort-spec`) or given as check's `:proof`:

```clojure
(ns my.sort-proof
  (:require [writ.spec :refer [proof-of lemma hint]]))

(proof-of my.sort-spec)

(lemma insert-keeps-sorted
  (forall [x Nat, xs (List Nat)]
    (=> (my.sort-spec/ascending? xs) (my.sort-spec/ascending? (insert x xs)))))

(hint sorted {:induct xs :use [insert-keeps-sorted]})
```

A lemma is a law about the code: it is tested, and it must be proved, or
the check fails. Once proved, the spec's laws may cite it. It is reported
apart, it counts toward no law of the spec, and the adequacy check never
judges a stand-in by it, so a lemma can't make a weak spec look strong.
A lemma may be about clojure.core alone, such as what a bound on a list
says about a `filter` of it.

A proof namespace may define helpers for its lemmas with `defn`, such as
an invariant the code keeps. The prover reads them as it reads the
target's, and a helper that refers to the target's fns reads those of
the target under check.

A lemma's hypothesis may name a variable its conclusion doesn't. The
prover finds that variable's value in the facts of the goal at hand, the
way ACL2 does:

```clojure
(lemma none-below
  (forall [x Nat, v Nat, xs (List Nat)]
    (=> (and (every? #(> % v) xs) (<= x v)) (= (filter #(< % x) xs) ()))))
```

rewrites `(filter #(< % x) r)` to `()` wherever the facts say every
element of `r` is above some `v` with `x <= v`.

A hint steers the search and nothing more: `:induct` the variable to try
induction on first, `:vary` the other variables the induction hypothesis
holds at every value of (an accumulator a fold passes on), `:use` the
only lemmas and laws a proof may cite, `:strategy` one of `:symbolic`,
`:induction` or `:rewriting`, and `:fuel` the rewrites one attempt may
make. A proof a hint leads to is checked like any other.

For this search, the available proved lemmas are indexed by proposition
shape normalized through the prover itself. `writ.reuse` returns exact
matches first, then related shapes, and an entry is eligible only when its
`:assumptions-used` is allowed by the caller. Retrieval is untrusted: a
candidate becomes evidence only through the ordinary proof and replay
checker. Suggestions try a ranked pool before the full lemma set and put
only the lemmas the successful proof actually cited in the hint's `:use`.
A lemma whose proposition cannot be normalized is left out and recorded as
`:normalization-failed`, never treated as evidence. With suggestions enabled,
the report's `:reuse` gives the indexed, lookup and candidate counts and these
`:quarantined` records; the text report names them too. Each suggestion also
carries its `:reuse-candidates` count. `{:suggest {:reuse false}}` skips only
the ranked pool, leaving the other suggestion strategies in place.

`{:suggest true}` (or `{:suggest {:budget 40}}`, the attempts it may
spend on a law) asks the check to find what would prove each law that
stays tested, and print it as a form for the proof namespace; nothing is
added for you:

- first a hint: induction on each variable, with the others free in the
  hypothesis, each strategy alone, and more fuel, cheapest first;
- then a lemma, made from the goals the search got stuck on: the goal,
  under the facts that share its variables, with a call the goal and a
  fact both make (the one the induction hypothesis is about) taken as a
  variable. A candidate is offered only once it has passed its tests,
  been proved, and proved the law. Without `insert-keeps-sorted`, the sort
  spec's `sorted` gets that lemma back.

`writ.spec-demo.tree-proof` in the tests proves the tree's
`holds-a-sorted-set` this way: a `bst?` invariant, lemmas that `insert`
keeps it and that listing the tree after an insert is inserting into the
list, and a fold lemma with the tree varying.

### Proofs

After a `forall` law passes its tests, writ tries to prove it from the
code. It translates the law and the target's `defn`s into terms and
rewrites them to normal form. When that isn't enough, it tries structural
induction on each quantified variable, with the law at every smaller value
as a hypothesis:

- a list is nil, empty, or a head and a tail
- a `Nat` is 0 or p + 1
- a datatype has one case per constructor
- an integer `i` that a loop counts up to a bound `e`, such as
  `(count xs)`, is at or past `e`, or below it with the law at `i + 1`.
  That is induction on what is left, `e - i`, and it is tried first when
  a recursion of the code climbs on a law's integer. A scan that resumes
  from `start` is proved this way.

An integer is inducted on only where the code recurses on it: where it
reaches an argument of a fn that calls itself (a loop is one), or of a
core fn that counts, such as `range`. Elsewhere the step case is the law
again, so a day or an id passed to code that never recurses on it is
not tried; a hint's `:induct` still is.

Within a case, the prover:

- splits an open integer comparison into its two outcomes, and
  substitutes an equality that holds, or that two facts pin down
- splits the test an induction hypothesis still needs, so the hypothesis
  can be used, and takes a boolean hypothesis that applies as facts
- closes a branch whose terms throw, since a law is about the inputs on
  which its terms return (not for a law that says nothing throws)
- splits an unknown tail into empty, and a head and a tail. That is how
  `insert-keeps-sorted` sees the second element.
- decides integer conditions from all the facts at once (Fourier-Motzkin
  elimination, tightened for integers), so `a <= b`, `b <= c` and
  `c < a` are seen to contradict each other

When a case still isn't closed, the prover tries two things:

- **Generalising.** It uses an equality hypothesis the other way round,
  replaces the recursive call that brings in with a fresh variable, and
  proves that more general goal by an induction of its own.
  `permutation` is proved this way, with `(isort xs-t)` generalised.
- **Sorting.** On a list of integers, `(sort xs)` and
  `(sort (distinct xs))` are a fold that inserts each element into the
  sorted list so far: the elements below it, it, the elements above it
  (at or above, when duplicates stay). `writ.prove.rewrite/model-check`
  runs the model against `sort` itself.
- **An accumulator.** A fold that grows an accumulator by addition from
  0, as a `loop` or a `reduce`, is first proved to give acc plus the fold
  from 0, from any integer acc, by induction with acc left free in the
  hypothesis. The law is then proved citing that.

A law proved earlier is a lemma for the laws after it: an equality
rewrites its left side to its right, anything else rewrites to true, when
its hypotheses hold.

A lemma holds only at its own types, and the prover's logic is untyped,
as ACL2's is, so a type is a hypothesis like any other. Each term a
lemma's variable takes must be shown to be of the variable's type: a
variable of that type is; an integer term is an Int, and a Nat when it
can't be negative; anything else must satisfy the type's recognizer,
which the prover builds from the spec's `data` and takes values apart
with the way the type's cases do. A signature is only a claim, so before
the laws, the prover proves each signed fn's contract from its code, as
ACL2s's `defunc` does: given arguments of its parameter types, it returns
a value of its return type. Then `(insert x t)` is known to be a `Tree`.
A set, a map or a fn has no recognizer, and takes only a variable of its
own type. An `Int` return is proved an integer, and a `Nat` return is then
proved not negative, so `(size t)` is an integer term the arithmetic
works with, known to be at least 0. The laws are proved in passes, the
laws of a pass at once, each citing the laws proved in the passes before
it. The passes repeat until nothing new is proved, so a law may cite one
that comes later in the spec. A law that is only tested
is never cited. The report names what each proof used:

```
writ.spec: my.sort-spec against my.sort: ok
  law `sorted` proved by induction on xs, citing insert-keeps-sorted
  law `permutation` proved by induction on xs, generalising (isort xs-t)
  law `insert-keeps-sorted` proved by induction on xs, splitting on (<= x xs-h), with cases on xs-t
  law `insert-adds` proved by induction on xs
```

The model follows Typed Clojure's, so the prover keeps the distinctions
Clojure makes:

- `nil` and `()` are different values, and `seq` is the bridge between
  them. `rest` is never nil, and `next` can be.
- Lists, vectors, cons cells and lazy seqs are one kind of value. The ops
  that tell them apart (`peek`, `vector?`, ...) are outside the model, so
  a law that needs them stays tested. `conj` and `into` onto a value the
  code makes a vector (`vec`, `mapv`, `subvec`, a vector literal, and
  `conj` or `into` onto one) add at its end; onto anything else, `conj`
  is outside the model.
- `take`, `drop`, `keep`, `mapcat`, `reverse`, `remove`, `not-any?` and
  `sequential?` are modelled on a list of any length, `subvec` on integer
  indexes, `nth` at an integer index, and `(range a b)` an element at a
  time once the facts decide `a < b`. A `for` with `:when` and `:let` is
  the `map`, `filter` and `mapcat` it means.
- A lazy seq is truthy before it is realised, so deciding one never runs
  its elements.
- `=` is Clojure's: sequentials compare element by element, and `1`
  never equals `1.0`. `Any` and `Double` range over values without NaN,
  as their generators do, so a law over them says nothing about `##NaN`,
  which is not `=` to itself; `Any!` and `Double!` take NaN in. A term
  equals itself when it only picks and arranges parts of NaN-free values;
  one that computes a float may be a NaN of none, and one of a `!` type
  may be one. `same` is reflexive whatever the value, and is `=` on
  values without NaN. The rewrite rules are checked against the runtime
  on values that include NaN.
- Integers are exact (jolt promotes on overflow). `+` is associative and
  commutative only on integers. Floats get no algebra. A term counts as
  an integer only when its form or a proved fact says so, never because a
  signature says so.

A proof holds for every input on which the law's terms return a value.
That is Typed Clojure's notion of soundness, well-typed code returns or
throws. Since writ also runs every law, an input where a term throws still
fails the check. One step takes a signature at its word: a generalised
call ranges over its fn's signed return type. The laws' runs check every
signature on every trial.

Several things guard the prover itself:

- **The checker.** Every proof is replayed before it is reported, by a
  checker that searches for nothing. It rebuilds each step and confirms
  it: an induction's cases are exactly its type's cases, each split
  proves both sides, a generalisation uses a hypothesis the case really
  has, and a lemma is cited only if it was proved. A proof it rejects is
  not reported. What must be trusted is the rewrite rules, the induction
  schemes and the checker, not the search.
- Each rewrite rule is checked against the runtime by test.check.
- Random closed terms are normalised and run, to check that the
  normaliser agrees with jolt.
- A proof must unfold one of the target's own definitions. One that never
  looks at the code would say nothing about it.
- A law that is proved and then refuted by a test value is reported as a
  writ bug.
- What the spec assumes about code writ does not check is tested on every
  check and named in every report; see [Assumptions](#assumptions).

[The trusted-base inventory](docs/trusted-base.md) names the semantic and
replay code below these guarantees and the runtime trust outside writ. Its
`docs/trusted-base.edn` manifest pins the source hashes; changing a listed
file requires reviewing the semantic effect and updating its hash in the
same change. The hash makes the change visible; it is not a soundness proof.

The prover covers:

- `seq`, `first`, `rest`, `next`, `second`, `empty?`, `count`, `cons`,
  `list`, `vector`, `concat`, `filter`, `map`, `reduce` and `nth`
- `get`, `assoc`, `dissoc` and `contains?` on literal keys, and records
- `=`, integer arithmetic and comparisons, `integer?`, `if`, `case`, `let`
  and destructuring
- core fns passed as values, with `apply` of `<=`, `<`, `>=`, `>` and `+`,
  so a predicate like `(apply <= xs)` translates
- fn literals, `loop`/`recur`, and the target's and the spec's own
  `defn`s

A law quantified over fns is proved with the fn left unknown: the
prover never needs to know what it answers.

Anything else leaves the law tested, with `:unproved` saying why, for
example "outside the prover: `frequencies`". What the spec needs of such
a fn can be assumed, and the prover cites it; see
[Assumptions](#assumptions). A clojure.core fn it does not model is
assumed by its full name and read wherever the code calls it by its
plain name, unless the namespace excludes it from `clojure.core` or
refers another fn by that name. Its signature types every such call:

```clojure
(assume clojure.core/frequencies [(List Nat) -> (Map Nat Nat)])
(assume the-counts-add-up
  (forall [xs (List Nat)] (= (apply + (vals (frequencies xs))) (count xs))))
```

An assumption about a fn the prover does model is tested like any other,
but the model is what the prover reads.

### Symbolic evaluation and the solver

Rewriting splits a goal at every `if`, and a step fn with a dozen
conditions makes thousands of cases. So writ also runs the code once, on
symbolic values, the way [Rosette](https://emina.github.io/rosette/)
does: both branches of an `if` run, and their values merge under its
test. Integers merge into one value defined once, vectors of one length
merge element by element, and a data value whose constructor depends on
the branch is kept as a union of guarded values. Data values are split
into their constructors first, so each case is a small formula. What
comes out is one formula: the law holds, and, for a graph's edges, the
code never throws.

That formula goes to `writ.solve`, a solver written for writ in plain
Clojure: linear integer arithmetic (with `mod` and `quot` by a constant),
uninterpreted functions, and sets of unknown size as predicates. Two sets
are equal when an element the solver may choose is in both or neither, so
a law about every world of the Game of Life is one query:
`the-plane-has-no-favoured-place` is proved for every world, however
large, not sampled. The search is DPLL(T) with conflict-driven clause
learning, as SMT solvers do it: two watched literals, first-UIP learning
with non-chronological backjumps, VSIDS decisions with phase saving, Luby
restarts, and the simplex of Dutertre and de Moura as the theory, with
branch-and-bound and Gomory cuts for integrality. Clauses that share no
variable are solved apart first, as KLEE does. The search is not trusted.
An unsatisfiable formula comes with a certificate -- the learned clauses
in order, each justified by reverse unit propagation, a Farkas
combination or a cut, ending with the empty clause, as a DRUP or LRAT
checker reads a SAT solver's proof -- and `writ.solve.cert` verifies it,
as the proof checker does for every step. (`{:engine :dpll}` selects the
older tree search, whose certificates are case splits down to Farkas
combinations; both are checked.)

When the solver finds the formula invalid, its model is a counterexample.
writ turns it back into Clojure values and runs the law on them; if the
law fails there, that is the report, even when no test found it:

```
law `the-left-paddle-stops-the-ball` fails for
  b  = [3 3 -2 0]
  ly = 0
  ry = 4
  (held-by-left? ly (advance b ly ry)) => false
  (advance b ly ry) => [1 3 -2 0]
  (found by the solver, when no test did, and confirmed by running the code)
```

Symbolic evaluation covers the non-recursive code: arithmetic, `if`,
`case`, `let`, destructuring, vectors of known length, data values,
records, sets
built from literals and sets of unknown size filtered, mapped by a
translation, or tested for membership, and calls of pure core fns on
literal data. A recursive fn is unrolled while a literal drives it; past
that bound, or where it would walk a value of unknown shape, the call is
left uninterpreted, as Suter, Koksal and Kuncak do: some value of its
signature's return type, made of fns of its arguments the solver knows
nothing about, so equal arguments give equal results. That proves what
follows from the type alone, such as a `Nat` result being at least 0;
the rest is left to rewriting and induction. A fn with no signature, or
a law that must show nothing throws, still gives up there.

A map of unknown size, a variable of type `(Map K V)` or `(Index :k R)`,
is read as the theory of arrays is reduced in an SMT solver: a predicate
of the key says whether the map holds it, and each scalar part of the
value it holds there is a fn of the key the solver knows nothing about.
What the code does to it -- `assoc`, `dissoc`, `assoc-in`, `update`,
`update-in` -- is a chain of stores on top; `get`, `get-in`, `contains?`
and calling the map read the newest store at an equal key, else the map
underneath. Two maps changed from one are equal when they agree at every
key either changed, since everywhere else both are the map they came
from. An index's record is known to hold its own key. So laws such as
"a refused checkout changes nothing" or "paying touches only that
member's fines" are proved for libraries of any size, and a
counterexample decodes the map the model chose into a Clojure map.

A vector of unknown length, a `(Vec T)`, is an array the same way: a
length, and an element at each index made of fns of the index the solver
knows nothing about. A value is a slice of it and the elements the code
conj'd after: `first`, `rest`, `next` and `nth` move along the slice,
`conj` adds after it, `count` is the slice's length and the added ones'.
So a hold queue's "the first in line is served" and "a hold joins the end"
are proved for queues of any length.

`every?`, `some`, `not-any?`, `filter`, `remove`, `map`, `seq` and
`empty?` over a map's entries, keys or vals, or over a vector of unknown
length, are quantified tests, read as an SMT solver reads a quantifier
(the array property fragment of Bradley, Manna and Sipma). The test is a
boolean: when it is false, it fails at a fresh key or index, its witness;
when it is true, it holds at each key or index the formula reads, the
instances added once the goal is read, until no key is new or a bound is
reached (instances of instances go one level deep, as an SMT solver
bounds matching). So a refinement's rule over every member, assumed as
a hypothesis, is used at the members a step touches, and a step is proved
to keep it: "a withdrawal leaves every balance whole" holds of ledgers of
any size. Two filters of one vector are equal when the filters agree at a
fresh index, which is what "cancelling leaves the others in order" needs.
A hypothesis evaluation cannot read at all is left out of the proof,
which only makes the proof hold under less.

`count` of a map of unknown size, or of a filter of its entries, keys or
vals, is the count over the map it was changed from -- a fn of that map
and of what the filter closes over, so the same filter of the same
member counts the same -- plus one at each key the code put in it that
was not there before, less one at each it took out. A count is never
negative, and at least 1 where the formula reads a key the filter keeps.
So "opening an account adds one" and "a loan counts against its member"
are read as arithmetic. A sum, `(reduce + 0 xs)` or `(apply + xs)` of
such a map's (mapped) vals, is read the same way. Over a vector of unknown
length, a count of a filter or a sum is a prefix aggregate of the array:
0 at the start, and at each index the formula reads, what that element
adds to the one before; a slice is the difference at its ends. Two
aggregates over one map or vector, of different fns, are equal when what
they add agrees at a fresh key or index, so "a cancel leaves the count of
the others" holds however the filters are written. A set, a keyword,
`complement`, `comp` and `remove`'s negation are fns of known identity
for this; a fn literal is known by its code, its parameters' names aside.

A law is tried first without the refinements of its variables -- the
rule a whole library keeps, say -- since most laws need none of it and
reading it costs; when that fails, with them. The certificate names what
it was made without. The solver adds congruence on demand, within one
decision budget for all its rounds (5000 for a goal evaluated whole), and
a law a test already refuted is tried only briefly, to catch a prover
that would prove it.

### Which fns qualify

Before writing a spec, `(spec/scan 'my.ns)` says which of a namespace's
top-level forms writ could check. It reads the source without loading it,
checks each form in order against the ones above it that passed, and gives
writ's own reason for each one that fails. A fn that fails only because it
recurses over a collection with no type is listed apart, since an `ann`
fixes that. A fn that calls a rejected one says which. For a namespace
that mixes pure code with IO:

```
writ.spec/scan writ.spec-demo.scan-mixed: 1 of 6 forms can be checked, 1 more once signed

can be checked:
  classify

can be checked once an `ann` types its collection:
  total: recursive call to `total` does not descend: argument 1 shrinks `xs` without a guard; ...

cannot be checked:
  shout (private): `.toUpperCase` is host interop or effect code; writ checks pure data-and-functions code only
  log!: `println` in `log!` is effect code (...); writ checks pure data-and-functions code only
  loud-classify: it uses `shout`, which writ cannot check
  Conn (defrecord): `defrecord Conn` has methods or protocols; writ reads a defrecord of fields only
```

The report map has the same in `:forms`, one entry per form with
`:status` `:ok`, `:needs-ann` or `:no` and a `:why`.

### Other entry points

`check!` does the same as `check` but throws with the message when anything fails.
`(spec/instrument 'my.sort-spec)` wraps the target's signed fns with runtime
argument and return checks for use at the REPL, and `unstrument` removes
them. `(spec/sample '(List Nat) {} 5)` shows what a type generates.
`(spec/call-graph 'my.ns)` and `(spec/mermaid 'my.ns)` read a namespace's
call graph; see [The call graph](#the-call-graph). `(spec/flow-facts 'my.ns
'f)` shows what a chain of `calls` reads: each call `f` makes, with where each
argument's value comes from, and where its result comes from.

`(spec/plan 'my.spec)` prints the spec as a plan for a person to read and
confirm, from the spec alone, so it works before the code exists: each
graph's states, with a refinement's predicate spelled out, and its steps
and rules; each signed fn with its signature, the laws that name it, its
flows and its call set; and the wiring the spec gives fns outside the
target, such as a shell's.

```
plan: my.pipeline-spec for my.pipeline

graph `request`
  states
    :raw       String
    :clean     Clean, a String where (= s (cleaned s))
    :response  (Tuple Keyword String)
  steps
    :raw -[normalize]-> :clean
    :clean -[respond]-> :response

fns
  handle  [String -> (Tuple Keyword String)]
    laws: handle-answers-with-the-cleaned-input, ok-exactly-when-short
    flow: s -> normalize -> respond -> result
    calls exactly: normalize, respond
```

`(spec/mermaid 'my.spec {:graph 'g})` draws graph `g` as a mermaid
`stateDiagram-v2`. A behaviour spec's plan and diagram are described
under [The plan and the diagram](#the-plan-and-the-diagram).

### Assumptions

The code a spec covers calls code writ does not check: `clojure.string`,
a library, another team's namespace. Calls into them pass the static
check, but the prover cannot read them, so a law that depends on what
they do stays tested. `assume` says what the spec takes as given:

```clojure
(ns my.slug-spec
  (:require [clojure.string :as str]
            [writ.spec :refer [spec ann law assume]]))

(assume trim-is-idempotent
  (forall [s String] (= (str/trim (str/trim s)) (str/trim s))))
(assume trim-and-lower-case-commute
  (forall [s String] (= (str/trim (str/lower-case s)) (str/lower-case (str/trim s)))))
```

writ already knows the signatures of the pure `clojure.string` fns that
take and return strings (`trim`, `lower-case`, `upper-case`,
`capitalize`, `blank?`, `starts-with?`, `includes?`, ...) and of the
one-type `Math` members (`sqrt`, `cbrt`, `exp`, `log`, `pow`, `floor`,
`hypot`, the trig fns, ...). A call to one of them from the code or the
spec is typed and checked as if the spec assumed it, and the report names
it among the assumptions. Write `assume` for the rest, for a law about
such fns, or to give one of them another signature, which then stands
over writ's. A fn with overloads of different types, such as `Math/abs`,
or with regex arguments, such as `str/split`, has no one signature and is
not among them.

An assumed signature types every call to the fn in the static check, so
code that hands `str/trim` a number fails there. While the laws run, the
fn is wrapped like a signed one, so a signature it does not keep fails
where it returns. Only the code's calls and the laws' are checked: writ's
own calls to the fn, and the dependency's calls to itself, are not the
spec's to type. The prover takes its result to be of its return type.

A pure static member of a host class is assumed the same way, and the
code may then call it, which the static check otherwise rejects as
interop:

```clojure
(assume Math/abs [Double -> Double])
```

`Math/sqrt` needs no `assume`: it is among the signatures writ knows.
`Math/abs` and `java.lang.Math/abs` name the same member. The signature
types the calls, and the laws run against the real member, but a member
has no var to wrap, so what it returns is not checked against the
signature. Assume only members that are pure. `assume` rejects the
members that are plainly effects, those of `System`, `Runtime` and
`Thread` and the random number sources, since they would make the laws'
results depend on the machine and the clock.

An assumed law is about such fns and never the target's: one that calls
a fn of the target fails, directly or through a spec helper or project
fn, since the target is what the spec checks. It
is tested against the real fns on every check, and a counterexample fails
the check:

```
assumption `trim-empties` does not hold of the code it is about for
  s = "0"
  (str/trim s) => "0"
```

The prover cites one that holds as it cites a lemma, but it is not proved,
so every report names what the spec assumes, and a proof names the
assumptions it cites:

```
writ.spec: my.slug-spec against my.slug: ok
  7 of 7 laws proved (5 for every input, 2 on particular values) (the spec requires proof)
  assumes, tested but not proved: clojure.string/lower-case [String -> String], clojure.string/trim [String -> String], trim-is-idempotent, trim-and-lower-case-commute
  law `cleaning-twice-is-cleaning-once` proved by rewriting, citing trim-and-lower-case-commute, trim-is-idempotent, ...
```

An assumption counts toward no law and judges no stand-in, like a lemma.
Each is an obligation, `assume.clojure.string/trim` and
`assume.trim-is-idempotent`, and `plan` lists them. Every proved law also
carries `:assumptions-used`: the assumptions its proof actually cites,
transitively through earlier laws and used specs, not every assumption the
spec declares. Assumed-law ids are namespace-qualified, for example
`assume.my.slug-spec/trim-is-idempotent`; a signature's id is
`assume.clojure.string/trim`. `attest` counts an assumption a law newly
uses, or uses differently, as weaker evidence. Adding or changing an
assumption no law uses does not weaken the spec. Assume what the dependency
documents, not what the proof happens to need.

### What to ask

A spec is only as good as the decisions it records, and the code decides
every case whether anyone chose it or not. `(spec/elicit 'my.spec)` lists
the decisions the spec's types raise, for the person confirming the plan
to answer, and `plan` ends with them:

```
ask the spec's owner, before the code decides
  What should each give for an empty collection or string: nothing, a default, or a refusal?
    take-upto
  What should each do at zero, and with a negative number where one can arrive?
    clamp, clamp-digit, take-upto
```

Collections raise the empty case, integers zero and negatives, optional
values what absent means, floats precision and rounding, wherever they
sit in a type, so `(List Int)` asks about negative elements too, and each graph
what a run's whole life may hold: undoing, cancelling, repeating,
expiring. They are prompts, not failures, since a law over every input
may already answer one. Each answer is a law, a state or a step, or a
`question` until someone knows; `skills/writ/SKILL.md` has the full list
to go through.

### Open questions

`(question id "text")` records a question the spec does not answer yet.
Every report lists the open questions, and `plan` shows them, since a
spec with one is not finished. `(question id "text" {:blocking true})` is
one the next piece of work depends on: the check fails until the answer
is written into the spec and the question removed.

### Obligations and records

`(spec/obligations 'my.spec)` lists everything the spec obliges, from the
spec alone, as data an agent can keep track of: each law, signature,
`:ensures`, edge, step, guard and refusal, frame, invariant, graph rule,
run, chain, call set, graph of values, assumption and question, with an id (`law.permutation`,
`edge.account.open.withdraw`, `guard.account.open.withdraw.2`,
`frame.membership.fresh.award`, `ensures.clamp`,
`invariant.gauge.hot`, `final.account`, `total.clamp`), its kind and the signed fns it
names. A check's report has `:obligations`, each id with its status:
`:met`, `:failed`, `:unproved`, or `:open`/`:blocking` for a question.

`(spec/check 'my.spec {:record "path"})` writes a record of the check:
the spec, target and proof sources by SHA-256, each law as written with
the evidence it needs and got, its `:assumptions-used`, the questions and
each obligation's status. Checks with the same seed write the same record.
`(spec/attest old new)` compares two records. Each side is a record, a path
to one, or a spec namespace, which is checked afresh rather than trusted.
It reports each way the later spec is weaker: a law removed or restated,
its requirement lowered (`:proved` to `:tested`), its evidence dropped
(proved, now only tested), another obligation gone, a blocking question no
longer blocking, a law's assumption closure added to or changed, or a check
that passed and now fails. Records from before per-law profiles use the
older global comparison: any new or changed assumption is weaker there.

```clojure
(spec/attest "spec-record.edn" 'my.spec)
;; => {:ok false :weakened [{:law sorted :what :require-lowered}]}
```

A record also holds each `ann` and each refinement as written, so a
signature loosened or a refinement rewritten shows as `:changed`.

Changing the code never weakens the spec; a restated law its owner agreed
to is accepted by writing a new record.

A spec can hold itself to a record: `(spec my.sort {:baseline
"spec-record.edn"})`. Its check, and the test it defines, then fails
whenever the spec is weaker than the record, naming each way: `law
`permutation` is removed`, `the ann of `insert` is changed: was ...,
now ...`. An agent that edits the contract to get the code through is
stopped by its own test run. The owner writes the record, and writes a
new one to accept a change: `(spec/check 'my.sort-spec {:record
"spec-record.edn"})`.

### Laws that contradict

When a law fails, writ looks for another law about the same fn that no
code could satisfy along with it. At generated inputs it replaces the
fn's call by an unknown result, evaluates the rest of both laws, and asks
the solver whether any result meets both. It reports a pair only with the
solver's certificate that none does, checked, so the report is never a
guess from samples:

```
laws `rises` and `falls` cannot both hold: at x = 0, no value of (flip x) meets both, ...
  Fixing the code cannot help; the spec's owner must say which law is meant.
```

## What the static check enforces

These rules apply to the plain implementation.

- **Pure code.** No host interop (`throw`, `new`, `.foo`, `reify`, static
  members such as `System/getenv` or `Math/abs`), no effects (I/O, atoms
  and refs, futures, `eval`, var mutation, randomness), no reflection.
  Calls into other namespaces pass through unchecked. writ reads source
  without loading it, so a qualified name whose qualifier ends in a
  capitalised segment is taken to be a class. A static member writ knows
  the signature of, such as `Math/sqrt`, or one the spec assumes a
  signature for, `(assume Math/abs [Double -> Double])`, may be called;
  see [Assumptions](#assumptions).
- **Top-level forms.** Only `ns`, `comment`, `def`, `defn`, a
  fields-only `defrecord` (see [defrecord](#defrecord)) and a closed
  `defmulti` with its `defmethod`s (see [Multimethods](#multimethods)). A
  `defprotocol`, `deftype`, `defmacro` or bare expression is rejected
  rather than skipped.
- **Arities.** A fn of several fixed arities is read as a defn per arity,
  `f%n`, and each call as a call of the arity its argument count names:
  `(clamp x)` is `(clamp%1 x)`. Each arity is checked, typed and proved on
  its own, and terminates on its own. Sign each with an `ann` of its own,
  `(ann clamp [Int -> Int])` and `(ann clamp [Int Int Int -> Int])`; a
  report writes `clamp%1` as `` `clamp` (arity 1) ``. Arities may call each
  other one way, a short one filling in defaults for a long one; both ways
  is mutual recursion. A multi-arity fn is read only where it is called:
  passed as a value it is refused, and so is a variadic arity.
- **Order.** A definition refers only to definitions above it, or to a
  name a `(declare g)` above it introduces, which must be defined later in
  the namespace. So fns may call each other only through a `declare`.
- **Mutual recursion.** Fns that call each other terminate when one
  parameter of each, the same in every call, never grows on a call within
  the group and shrinks somewhere on every cycle, by the termination
  rules below:

  ```clojure
  (declare odd-n?)
  (defn even-n? [n] (if (pos? n) (odd-n? (dec n)) true))
  (defn odd-n? [n] (if (pos? n) (even-n? (dec n)) false))
  ```

  A call that passes the parameter on unchanged, `(f x)` calling `(g x)`,
  may not form a cycle with other such calls. A member of the group passed as a value is refused, as is an
  explicit measure. The prover unfolds the group as it does a recursive
  fn; see `test/writ/spec_demo/ping_spec.clj`.
- **Termination.** Every recursive call, `recur` included, must pass a
  structurally smaller part of one parameter, under a test that proves the
  shrink:
  - `rest` and `next` need `seq` or `empty?`
  - `dec` needs `pos?`, or `zero?` on a `Nat`. A chain of them needs a
    guard at each depth: `(dec (dec n))` under `(zero? n)` and
    `(zero? (dec n))` both false
  - `(- n k)` for a literal `k` is `k` decs, so it needs `n` to be at
    least `k`; `(< n k)` false or `(>= n k)` true proves it, and so does
    any comparison of `n` with a literal that implies it
  - element reads such as `first`, `nth` and destructured fields need the
    value to be non-nil. A truthiness test works, and so does a `case` on
    `(first t)`

  A test may sit inside `and`: `(if (and (pos? fuel) (pos? n)) ...)`
  proves both in its then branch. An `or` proves each of its tests false
  in its else branch. A recursion with no structural measure, such as one
  on `(quot n 62)`, takes a fuel parameter that counts down, as
  `encode-id` in [examples/shortener](examples/src/shortener/core.clj)
  does.

  Parameters before the shrinking one pass through unchanged, so an
  accumulator goes after the collection it walks, in the parameters or
  the `loop` bindings. `rest` only shrinks a collection writ knows is
  finite, which is one reason to sign the fn. `doseq` is checked as a
  `first`/`next` walk of its collection and `dotimes` as a count up to a
  Nat bound, and the error names the collection they walk. Other macros'
  loops are checked as they expand.

  A `loop` that neither descends nor has a measure (see [Termination
  measures](#termination-measures)) still terminates when its states
  bound it: read round with its bindings' values, no path through it
  comes back to a state it was in within 32 rounds, and every `recur` in
  it is on such a path. A driver that loops over a behaviour graph's
  steps terminates this way (see [Routing](#routing)).
- **Arity and calls.** Every call matches its fn's arity, including
  `clojure.core` fns, and nothing that is not a fn is called.
- **Types.** Arguments fit the signed parameter types, and the body fits
  the signed return type. Unsigned code is inferred where writ can
  (literals, arithmetic, typed calls); an unknown type never fails on its
  own. A `Nat` widens to `Int`.
- **Data** is taken apart with `case` on its tag and built with the right
  fields, as described under [Data](#data).

## The annotated surface

writ can also check code that carries its annotations inline, through the
macros in `writ.defn`. This surface enforces Bend's full discipline,
including quantities, and states laws and proofs in the code.

```clojure
(require '[writ.defn :as w])

(w/data MaybeInt Nothing (Just Int))

(w/defn ^{:writ/descend true} add [^:many a :- Nat, b :- Nat] :- Nat
  (if (zero? a) b (add (dec a) b)))

(w/defn from-maybe [m :- MaybeInt]
  (w/match m :- MaybeInt
    (Nothing 0)
    ((Just x) x)))
```

On top of the rules above, this surface adds:

- **Quantities.** A binder with no mark is affine and used at most once.
  `^:many` makes it reusable, which requires a Data type (a function never
  is). `^:zero` makes it erased, so it must not be used.
- **Descent marker.** Recursion needs `^{:writ/descend true}`.
- **Type variables.** They are declared in the attr-map:
  `{:writ/forall [a, b :- Data]}`.
- **Data.** `w/data` values are `:Nothing` or `[:Just x]` and are taken
  apart only with `w/match`, which checks exhaustiveness. It also matches
  `Nat`, `Bool` and `(List T)`.
- **Laws and proofs.** `(w/law name prop)` must be discharged by a
  `(w/proof name law term)`. The terms are `refl`, `pair`, `(fn [x] ..)`
  and `(witness t pf)`, checked by `writ.norm`. It has no induction and
  does not unfold your own fns, so it can only prove identities; it cannot
  check behaviour. That is the gap `writ.spec` fills.

Every `w/` macro expands to the plain form it annotates, so annotated code
runs as if writ were absent. `writ.core/check-book` checks a quoted vector
of forms, and `writ.book/check-files` checks source files as one book.
`skills/writ/SKILL.md` lists every rule and error message.

## Modules

- `writ.spec`: spec namespaces, law checking, the call graph, instrument;
  `writ.spec.behaviour` behaviour specs, with `writ.spec.returns`, which
  reads a step's return paths, `writ.spec.routing`, which reads the
  routing between steps, `writ.spec.behaviour-plan`, which prints
  and draws a behaviour graph, and `writ.spec.behaviour-split`, which
  proposes where one can be cut
- `writ.prove`: the proof search; `writ.prove.term`, `writ.prove.rewrite`
  and `writ.prove.translate` hold the terms, the rewrite rules and the
  translation from Clojure; `writ.prove.scheme` the steps a proof is made
  of, `writ.prove.returns` which hypotheses hold where a law may throw,
  and `writ.prove.check` the checker that replays every proof;
  `writ.prove.symbolic` runs code on symbolic values, and
  `writ.prove.smt` hands open goals to the solver
- `writ.solve`: the certifying solver for linear integer arithmetic and
  uninterpreted functions; `writ.solve.pre` turns formulas into clauses,
  `writ.solve.cdcl` (clause learning, the default) or `writ.solve.search`
  (the tree search) and `writ.solve.simplex` search, and
  `writ.solve.cert` checks certificates without searching
- `writ.book`: runs every rule over a namespace's forms
- `writ.check`: quantities, termination, ordering, effects, arity
- `writ.loop`: certified loop invariants, measures, exit proofs and replay
- `writ.types`: type checking and tagged data
- `writ.kind`: type well-formedness and the Data/Type lattice
- `writ.lower`: macroexpanded forms to a small core AST
- `writ.uses`: path-sensitive occurrence analysis
- `writ.match`: `w/match` discipline
- `writ.norm`: normalisation and convertibility
- `writ.law`: propositions and the proof gate
- `writ.data`: data declarations
- `writ.quant`, `writ.ann`: the quantity lattice and its metadata
- `writ.defn`: the annotated surface macros
- `writ.core`: entry points for the annotated surface

writ.spec depends on `org.clojure/test.check`; the rewrite rules are
matched by writ's own `writ.pattern`. The rest of writ has no
dependencies.

## Tests

```
jolt -M:test                   # or ./bin/test
jolt -M:test --serial          # every namespace in one process
jolt -M:test --run writ.spec-test writ.starved-test:0/4   # some, or a shard
cd examples && jolt -M:test    # the example programs and their specs
```

`jolt -M:test` runs each test namespace in a jolt process of its own, four
at a time (`WRIT_TEST_JOBS` sets how many), the slow ones split into
shards that each take every nth test, and prints a failing one's output
whole. The quick namespaces that admit Lean's Init share four processes.
`WRIT_TEST_PART=i/n` runs part i of n of those tasks, balanced by each
task's expected time (`seconds` in test/writ/test_runner.clj, which every
task that runs on its own needs); CI runs the suite as seven parts, `0/7`
to `6/7`, in jobs side by side. A spread run ends by printing measured
against expected time and naming any task far off its estimate.

`jolt -M:bench DIR-or-spec-ns ...` (`./bin/bench` for the demo specs,
`examples/bin/bench` for the examples) benchmarks the prover:
`writ.bench/run` checks each spec with the proof cache off and makes a row
per law the prover tried, with the strategy that proved it, the rewrites
and the time; the table ends with how many laws were proved and which
strategies won. `--save FILE` keeps the rows, and `--baseline FILE` lists
the laws a change gained, lost, sped up or slowed down against them. It
never writes the proof cache. `./bin/bench-trials` runs it over `bench/trials`, the
four small projects (a room calendar, an order lifecycle, a token bucket,
a library's lending rules) used to try writ out, against
`bench/trials-baseline.edn`.

`jolt -M:bench --reuse DIR --held-out DIR2` compares suggestion search
without and with ranked lemma reuse on both corpora. Each arm uses the same
seed, suggestion budget, prover configuration and workload; only retrieval
changes. The report includes gained and lost proofs, retrieval candidates,
lemmas actually cited by checked suggestions, and quarantined lemmas. Keep
DIR2 out of ranking and configuration tuning so it remains held out.

The prover's knobs are one map, `writ.prove/default-config` (the fuel, how
deep case splits go, the strategy order, ...), which check's `:prover`
option overrides. `--tune '[{:depth 6} {:fuel 10000}]' DIR --held-out
DIR2` runs each config on a tuning corpus and a held-out one and reports,
against the default, the laws it gained and lost and its rewrites and
time; a config is a candidate for the default only when it loses no law
on either and costs no more. `cd examples && jolt -M:bench --tune ...
../test/writ/spec_demo --held-out test/fetch ...` tunes on the demo specs
and checks on the examples.

`test/writ/spec_demo/` holds the worked example: an insertion sort and a
binary search tree, each with a spec, one correct implementation and
several broken ones. Every broken one is rejected with a report that points
at the fix. The behaviour specs there are `onboarding`, `enrol`, `signin`,
`invoice`, `relay`, `orbit`, `spiral` and the `ticket-*` sales, each
routed a different way, with broken ones beside them.
