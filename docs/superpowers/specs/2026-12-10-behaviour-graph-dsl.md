# A behaviour-graph DSL for writ

Status: design agreed 2026-12-10 (see "Decided"). Parts 1 to 10 of
"What has to be built" are built (#68, #69, #71, #72, #73, #74, the
temporal patterns, nesting, the data chain, `writ.run` with recorded
runs, concurrency, #89, and the migration); see "As built" for what they
do and where they differ from this design.

## The idea

A writ spec is the behaviour of a program written as a state machine. It is
the graph of steps the program can take, which outcome of a step leads where,
what each step guarantees, and what holds over whole runs. A person or an LLM
reads the spec and knows what the program does without reading its code. writ
checks that the code does exactly that, by test and by proof.

Type systems check that the parts fit. The graph says what the parts do, and
in what order. The spec is the place where the program's intent is written,
so it carries only intent. Anything the code already says, writ infers.

## A blueprint, not a framework

Mycelium is an inversion-of-control framework: the code must be cells and a
workflow, and the framework does the routing. writ is a specification. The
spec is the blueprint the implementation is built from and verified against,
and it asks as little as possible of how the code is written.

- **The spec is an abstract machine, and the code is a concrete one.** writ
  analyzes the code, works out its transitions, and proves that each one is
  a transition the graph allows. This is refinement in the Event-B and TLA+
  sense: every concrete step maps to an edge of the graph, or to no move
  at all (a stutter).
- **The Lean engine does the analysis.** The translator already turns
  Clojure fns into Lean terms over the model of Clojure. A step's
  obligations become theorems of the form "for every input that can reach
  this step, the code's result is in an outcome the graph allows, and the
  edge it takes is that outcome's edge". The kernel checks them. writ's own
  prover and tests cover what the kernel can't yet prove.
- **Conventions make inference easier, but nothing requires them.** A tagged
  return, a step per fn and the `writ.run` executor are the easiest code for
  writ to analyze. Code that routes with `cond`, `case`, a loop over
  events, multimethods or one large fn is still checked. When writ can't
  infer how the code relates to the graph, the spec says it with a small
  mapping (see "Relating the code to the graph"). writ never asks the code
  to change shape.

## Design rules

1. **The graph is in one place, and it is read first.** A spec opens with its
   graph: one line per step, mapping each outcome to the next step. Today the
   steps are spread over `ann` options, and a reader has to assemble the
   graph in their head.
2. **Declare intent, infer mechanism.** The minimum spec is the edge map.
   writ infers the rest: shapes, outcomes, effects, frames, totality,
   reachability. Contracts are added only where they say something the
   graph doesn't.
3. **Specs nest.** A spec is a node. Its interface is its inputs and its
   outcomes, so a large spec breaks into smaller specs naturally, and each
   one is checked on its own.
4. **Every form is an obligation.** Nothing in a spec is documentation only.
   Each form becomes laws, rules or static checks, proved, tested, or both.
5. **One model.** `graph`, `machine` and `flow` are views of the same
   thing. They become one form, with tables and data flow as special cases.

## A spec, smallest first

The onboarding flow from the Mycelium post:

```clojure
(spec app.onboarding
  "Sign a user up from an HTTP request."
  {:in  {:request Request}
   :out {:done  {:profile Profile}
         :error {:error Keyword}}})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})
```

That is a complete spec. Each line names a step and maps its outcomes to the
next step or to one of the spec's own outcomes (`:done`, `:error`). From it
writ checks:

| Check | What it means |
|---|---|
| binding | each step is found in the code: the fn of that name, unless the spec maps it elsewhere |
| outcomes, both ways | every outcome a step's code can return has an edge, and every edge's outcome is one the code returns for some input |
| routing | every transition the code makes is an edge, and every edge is one the code makes (see "Relating the code to the graph") |
| every edge is taken | some input reaches each edge (today's `g:s:f->t` law) |
| data chain | what a step is given is what it needs on every path into it: for a map, the keys it reads were written upstream or come from `:in`; for any other value, its inferred type |
| the interface | each of the spec's outcomes is produced with the shape `:out` gives it |
| soundness | from every step some outcome of the spec is reachable, and no step is dead (workflow-net soundness) |
| totality | each step returns on every input that can reach it |
| effects | each step's effects are inferred and reported, and so are its read and write keys |

All of that comes from eight lines. The spec doesn't yet say what a step
must compute. The adequacy check says so, as it does today ("the spec does
not pin down `fetch-profile`"), and asks for a guarantee only where one is
missing.

## Saying more where it matters

Every addition below is optional, and each one is a law.

```clojure
;; what a step guarantees, per outcome: s is the state in, s' the state out
(ensures fetch-profile
  :found     (= (-> s' :profile :email) (:email s))
  :not-found (= (:error s') :not-found))

;; when an outcome happens (an iff, as `fails` does today)
(when validate-session :unauthorized (not (valid-token? (:token s))))

;; what a step may change (otherwise it is inferred and shown in the plan)
(changes fetch-profile [:profile :error])

;; what always holds of the state entering a step
(at fetch-profile (some? (:user-id s)))

;; properties over whole runs: named patterns, not raw LTL
(before validate-session fetch-profile)  ; every run to fetch-profile passes validate-session
(never  :error :done)                    ; a run that errs never completes
(leads-to parse-request (or :done :error))  ; every run ends
```

The temporal forms are the Dwyer/Declare patterns: `never`, `before`,
`after`, `leads-to`, `always`, `once`. Each takes an optional scope
(`(between a b ...)`, `(after a ...)`). They cover nearly every property in
practice and read as English. A pattern is proved over the graph when every
step is proved. `leads-to` needs a measure, as termination does. Otherwise
the pattern is tested over runs and reported in three ways: holds, broken
(with the run that breaks it), or inconclusive (no run got far enough). It
is never silently "passed".

## Specs as nodes

A step can be another spec. It is named by its namespace, and its outcomes
are its `:out` keys:

```clojure
(spec app.shop
  "Sell what is in a cart."
  {:in  {:cart Cart}
   :out {:placed {:order Order} :rejected {:reason Keyword}}})

(graph
  app.onboarding  {:done checkout, :error :rejected}
  checkout        {:priced app.payment, :empty :rejected}
  app.payment     {:paid :placed, :declined :rejected})
```

- **The outer spec sees only the interface.** `app.payment`'s own graph,
  laws and properties are checked in `app.payment`. `app.shop` relies on its
  `:in` and `:out` alone, so checking the outer spec never re-checks the
  inner one, and a change inside `app.payment` that keeps its interface
  doesn't touch `app.shop`.
- **The interface is derived, then checked.** `:out` may be left out, in
  which case writ derives it from the inner graph's outcomes and the shapes
  that reach them. When `:out` is written, writ checks that it holds.
- **Properties compose.** A property of the outer spec may name a nested
  spec's outcomes (`(before :app.onboarding/done checkout)`), but not its
  internal steps. That is encapsulation, and it keeps every check local.
- **Splitting is mechanical.** Any connected part of a graph with one entry
  can be moved into its own spec, and the outer graph stays as it was
  except for one line. `writ split` can propose such cuts when a graph
  grows past a size an LLM or a reviewer can hold.
- **Recursion terminates.** A spec may not contain itself, directly or
  through others. That is a static check over the spec graph. A step that
  loops is fine; it is a cycle in one graph, with a measure if `leads-to`
  must hold over it.

This is also the agent hand-off the Mycelium post describes. A nested spec,
or a single step with its contract, is a complete, bounded task: its
interface is everything an agent needs to implement it.

## What is inferred, and from what

| Thing | Inferred from | Declared only when |
|---|---|---|
| step input shape | the keys the step's code reads | the shape must be narrower than what flows in |
| step outcomes | the tags its code returns (see "Outcomes" below) | the code returns plain maps, and a predicate picks the outcome |
| step output shape per outcome | the keys written on each return path | a guarantee about values (`ensures`) |
| frame | keys and paths the step writes | it must be capped (`changes`) |
| effects | writ's effect analysis (today's `effects-of`) | they must be pinned |
| totality | writ's prover or tests | never: it is always checked |
| reachability, soundness | the graph | never |
| `:out` of a spec | the outcomes and shapes of its graph | it is the contract other specs rely on |
| the spec's states | edges: a state is "entering step X" or "outcome Y of step X" | a state needs a name or a meaning (`at`, refinements) |

What can't be inferred is intent: which outcomes are acceptable, what a step
must compute, and what must hold over runs. That is exactly what the spec
is for.

## Relating the code to the graph

To check the code against the graph, writ needs two things: where each step
is in the code, and how to tell which outcome a result is. Both are
inferred first. The spec gives a mapping only for what inference can't
settle.

**Where a step is.** By default a step is the fn of the target ns with the
step's name. A step may name another fn, or several fns that together do
it, `(step charge [billing/authorize billing/capture])`. When the code has no
fn per step (one large fn, or a loop over events), a step names a state
instead: a predicate on the program's state, as today's graphs do with
refinements. Then any transition of the code's step fn from a value in one
state to a value in another is an edge, and writ proves that the code takes
only the edges the graph has.

**Which outcome a result is.** writ reads it from the code, most easily from
a tag:

1. **A tagged return**, the recommended convention: the step returns
   `[:found state]` or a `data` constructor. writ reads the tags from the
   code's return paths, as it reads `fails` outcomes today, and needs
   nothing more.
2. **Any other return.** The spec gives each outcome a predicate on the
   result, `(outcomes validate-session {:authorized :session-valid})`, and
   writ proves the predicates exhaustive and exclusive over what the code
   returns (as `:cases` does today).
3. **States as types.** An outcome may be a refinement or a `data`
   constructor: `{Paid next}` means the result is in `Paid`.

**Which edge the code takes.** The code's routing may live anywhere: a
driver fn with `case`/`cond` on the tag, threading, a loop, a multimethod,
callbacks. writ translates the routing code into the Lean model and
extracts its transition relation over the steps: from each step's outcome,
the next step the code calls with that result. It then proves the relation
is the graph's:

- every transition the code can make is an edge of the graph (no extra
  routes);
- every edge of the graph is a transition the code makes for some input
  (no missing routes);
- the value passed along an edge is the step's result, transformed only as
  the spec allows (the data chain).

A transition writ can't prove is reported with the code path that takes it,
or tested over runs when the prover can't decide it.

What is built of this is in "As built", below.

## Who routes

The code routes, in whatever way it likes, and writ checks it as above.

For code that would rather not write routing at all, `writ.run` is a small
executor: `(writ.run/run 'app.shop resources input)` follows the graph,
calling each step and taking the edge its tagged outcome names. A program
that uses it has nothing to check about routing, since the routing is the
graph. It records a trace of every run, and `recorded` checks real traces
against the graph and its properties. It is a convenience, not a
requirement.

## The one model

| Today | Becomes |
|---|---|
| `graph` with `ann` steps, `:when`, `:cases`, `:changes`, `invariant`, `:never`, `:before` | `graph` with edges, plus `when`, `ensures`, `changes`, `at` and the temporal patterns |
| `machine` (exact finite table) | a `graph` whose states are values and whose single step is one fn: `(graph {:step next-screen} [:Logo] {[:Timeout] [:Title]} ...)`. It is still checked exhaustively. |
| `flow` (data provenance in one fn) | the data chain check between steps, and still available inside a step |
| `calls`, `effects`, `fails`, families, brands, totality, laws | unchanged; they attach to steps |

Existing specs keep working through a migration script, as
`bin/migrate_graph.clj` did for the last change.

## How it is checked

Nothing new is trusted. Each form compiles to things writ already checks:

- edges, outcomes, `ensures`, `when`, `changes` and `at` become ordinary
  laws, named `spec:step:outcome...`;
- writ's prover proves them, the kernel checks them, and tests sample them;
- the data chain, soundness, binding and nesting are static checks over the
  graph and the code;
- the temporal patterns are graph searches when every step is proved, and
  runs (today's `:runs`) when not.

The kernel route sees only laws, so it needs no change.

## Concurrency (designed now, built as a fast follow)

Some programs do several steps at once and wait for them: fetch a user and
their orders in parallel, then render both. The API is part of the graph
from the start, so specs written before it is built don't change:

```clojure
(graph
  start        {:ok (all fetch-user fetch-orders)}
  (join fetch-user fetch-orders)
               {:ok render, :error :failed}
  render       {:ok :done})
```

- `(all a b ...)` as an edge's target starts each step on the same value.
  `(any a b ...)` starts them and continues with the first to finish.
- `(join a b ...)` is a step whose input is the results of the steps it
  names, and whose outcomes are combined: `:ok` when every step's outcome is
  `:ok`, and otherwise the first other outcome (`:error`), unless the spec
  gives the combination: `(join [a b] {:ok [:ok :ok], :partial [:ok :error]})`.
- Every branch started by `all` must reach the `join`, a soundness check
  (proper completion).
- Properties range over every interleaving: `(before a b)` holds on each
  order the branches may run in.
- In the code, the parallelism may be futures, core.async, `pmap` or
  sequential calls. writ checks that the code does what the join says with
  the results, not how it schedules them.

## Decided

1. **Routing lives in the code, in any form.** writ checks it against the
   graph. `writ.run` is an optional executor for code that wants the graph
   to route.
2. **Tagged returns are the recommended outcome convention.** Predicates in
   the spec cover any other return.
3. **The implementation is not constrained.** No state map, no step-per-fn
   rule, no framework. writ analyzes the code with the Lean engine and
   proves its transitions refine the graph. Mappings in the spec cover only
   what inference can't settle.
4. **Concurrency's API is designed now** (above) **and built as a fast
   follow.**
5. **Replace.** `graph`, `machine` and `flow` are replaced by the new form,
   with a migration doc and a script that rewrites existing specs.

## What has to be built

In order, each a PR, with tests first:

1. The spec and graph forms, edges, outcomes and interface, with the
   static checks: binding, soundness, and nesting with no cycles.
2. Outcome inference from tagged returns, and the predicate form for other
   returns.
3. Routing extraction: translate the code's routing into the Lean model,
   derive its transition relation over the steps, and prove it equal to the
   graph. This is the core of the design and the biggest piece of work.
4. `ensures`, `when`, `changes` and `at` as laws on steps, reusing today's
   step-law machinery.
5. The temporal patterns, with three-valued run verdicts.
6. Nested specs: derived interfaces and the interface-only check.
7. The data chain and inferred frames.
8. `writ.run` and whole-run trace conformance for `recorded`.
9. Migration: the doc, a script for existing specs, and the removal of
   `graph`/`machine`/`flow`.
10. Concurrency (fast follow).

## As built

Parts 1 to 3 of "What has to be built", with these merges: #68 (the
header, the graph, the static checks, nesting), #69 (outcomes read from
the code, `outcomes`, states as outcomes, `:depth`), #71 (routing and
composed step laws), #72 (step laws through tagged vectors in the kernel
route), #73 (laws over a target's private vars), #74 (routing shared by a
driver and the steps, loops bounded by their states). Part 4, the step
laws, is the README's "Step laws: ensures, when, changes, at"; part 5,
the temporal patterns, is below and in its "Properties over whole
runs". The README's "Behaviour specs" section is the user's account.

**The form.** `(spec target "doc" {:in .. :out .. :entry f :depth n})`;
`:in` or `:out` makes a behaviour spec. `(graph step {outcome target}
...)`: the first step is the entry, a step is a fn of the target (a
multi-arity fn by its one-argument arity; private is fine) or a
behaviour spec named by its target, a target is a step or a key of
`:out`. Static checks: binding, targets, every `:out` key reached, every
step reached and able to finish, no spec containing itself, a nested
step mapping exactly its spec's `:out`. Those that need no code also run
when the target has no source yet. `all`, `any` and `join` parse and are
refused.

**Outcomes** (writ.spec.returns, writ.spec.behaviour). A step's return
paths are read from its lowered source, through `if`, `cond`, `case`,
`let`, `do`, `loop`, `try`, the target's own fns it calls, and locals. A
tag with no edge, or an edge no path gives, is a static error naming the
path. A computed tag, or a value from a call that is not read, leaves
the step to its laws, with a note. `(outcomes step {o pred})` gives
predicates for plain returns; an outcome may also be a refinement or a
`data` constructor.

**Routing** (writ.spec.routing). The routing is a driver fn, the one the
spec names with `:entry`, else one named `run`, `handle` or for the
graph that calls a step; or the steps' own calls of each other; or both,
read into one relation, each transition attributed to the fn that makes
it (what a driver gets back from a step is whatever that step hands on
to); or nowhere, when the code doesn't route (a caller does), and then
there is nothing to check. The routing code is read by the same path
walk as the outcomes, which narrows each step call's outcomes by the
tests of its tag or predicates. An extra or a missing route, two fns
sending one outcome to different places, or a driver whose first call is
not the first step, is a static error. A test that doesn't decide the
outcome makes a law, `g:step#route`, over the driver's input. A path
whose tests read more than the step's result is reported, not checked.

A loop is read round with its bindings' values, and a collection whose
shape the code shows is taken apart whatever its items are, so a loop
over a list of steps, a state keyword with `case`, a state map with
`cond`, or a queue of events is read state by state. Termination is not
taken on trust: a loop must descend, or have a measure, or its states
must bound it (read round, no path through it comes back to a state it
was in within 32 rounds, and every `recur` in it is on a path), which
holds for any loop of a spec's target, not only a driver's. A loop that
can come back to a state is a static error.

**Laws.** Per step `g:step` and per edge `g:step:o`; with `outcomes`,
`g:step#cases`; `g:step#route` as above. A step's laws range over what
reaches it: the first step over `:in`, a step with an `ann` of one
parameter over its type, any other over the paths from the first step
to it (at most 16), hop by hop (the upstream step, the test of the
edge's outcome, its value; or, where the steps call each other, the
caller's code path and the argument it passes). These are ordinary laws:
writ's prover proves them, tests sample them, and the kernel route can
check them. A graph loop whose every edge passes on the step's input
unchanged brings nothing new: the steps on it range over the paths that
don't go round it, with a law, `g:step:o#same`, that the input is passed
on. A loop that changes its value has a root where a step on it has a
type to range over: the first step's `:in`, an `ann` of one parameter,
or the shape writ infers for what reaches it when the loop keeps it.
Paths stop at the root, which stands for any value of its type that
meets its `at`, the loop invariant; `g:root#loop` shows what comes round
from such a value is of the type again, and the root's `at` law ranges
over the root's arrivals, `:in` and the paths round the loop from the
root, so the two are the base and step of an induction. A nested spec is
a root too: paths start at its interface, any value of the `:out` shape
of the outcome leading on, with the nested step's `ensures` as a
hypothesis over a binder of its `:in`; the nested code is never inlined.
Laws over such paths carry `:relies`, the nested specs, and the check
runs each nested spec's check (as for `:uses`), reports it with the laws
resting on it, and fails the outer check when it fails. A step that a
loop with no root leads to, or more than 16 paths, or no path, walks
runs from `:in` through the real fns instead,
at most `:depth` steps (10000); those laws are only tested, the report
says which, and a run cut off at `:depth` makes its law `:inconclusive`,
which fails. Where the steps call each other no walk can stand in, and
such a step has no laws over what reaches it unless an `ann` gives its
input. Laws, and the laws writ makes, may name the target's private fns
and defs.

**Interfaces.** Each edge to an outcome of the spec gets
`g:step:o:out`: what it carries has the outcome's `:out` shape, a test
built from the type (`integer?` for `Int`, which the kernel model reads
for any integer, so these laws kernel-check). Shapes are carried from
`:in` forward round the graph, through each step's return paths
(writ.spec.interface/type-of), to a fixed point (16 rounds, then `Any`).
`:out` may be a vector of outcomes, a map with `nil` shapes, or left out;
then the outcomes are the keywords the edges reach and each missing
shape is the join of what the edges to it carry, `Any` where writ cannot
tell, which the plan says.

**Chains.** A driver may test what a chain's call gives back by the
predicates of a step the chain ends in (routing's `:exit-preds`); the
call's value is then the result itself, and a chained step's law accepts
those results by their predicates. Where the called step and a step it
calls share an outcome tag, a route law is of the step whose own code
gives it: the called step's own return paths tagged so, or their
negation. Three steps sharing a tag still count the driver's test as a
transition from each.

**Temporal patterns** (writ.spec.temporal, writ.spec.behaviour). `(never
p)`, `(never a b)` (b never after a), `(always p)`, `(once p)`, `(before
a b)`, `(after a b)` and `(leads-to a b)`, each with an optional scope
as its last argument: `(globally)`, `(before r)`, `(after q)`, `(between
q r)`, `(after q :until r)`. An event is a step (entering it),
`:step/outcome` (a nested spec's `:ns/outcome`), an outcome in `:out`
(the run ending there), `(or e ...)`, `(e pred)` or `(fn [v] ...)`, a
predicate of the value at that point. `always` ranges over the steps a
run enters; `after` is response on runs that finish, and `leads-to` the
same, except that a loop that may avoid its second event leaves it to
a walked law. A window of `between` and `after .. :until` opens at a `q`
and closes at the next `r`; a second `q` inside it opens nothing. Each
pattern is a finite monitor. It is first run over the product of the
graph and the monitor, any predicate taken both ways: no path breaks it,
and it holds (a note and an obligation, no law); every way to some edge
of a fn step breaks it, and it is a static error naming the run (the
edge law says some input takes that edge); else it is a law,
`g#kind` (`g#kind.k` with several of a kind). The law is composed from
`:in` where every step a run may break it at composes, as the step laws
do: one tree of the paths that come to no step twice, each step called
once, the monitor stepped as the law is made and each predicate a test
of a value, so writ may prove it and the kernel checks it (all six
kinds on the demos). A loop that changes its value, a nested spec, or
`leads-to` waiting round a loop makes it walk runs from `:in` instead
(tested only); a walked run cut off at `:depth` is decided only when
every continuation agrees (LTL3), else the law is `:inconclusive`.
Where the steps call each other, only what the graph decides is
checked. A failure shows the run its input takes, as steps and
outcomes. `plan` lists each pattern and how it is checked.

**Differences from the design, so far.** Step mappings, steps named by
a state and `split` are built (see "Graphs of types, step mappings,
states and split, as built"); `split` proposes cuts and writes nothing.
`plan` and `mermaid` show a behaviour graph. The patterns have no
measure for `leads-to` over a loop: such a law is walked, not proved,
and a pattern law that a nested spec or a loop root leads to walks too.
Migration is built; see "Migration, as built".

**The data chain and frames** (writ.spec.behaviour-chain,
writ.spec.behaviour, writ.spec.routing). Static checks, run after the
routing, before any law. A step's frame, per outcome, is read off the
value each return path tagged with it passes on (the argument of the
call, where the step calls the next), against the shape edge-shapes
infers for its input: the keys `assoc`ed, `dissoc`ed and `update`d,
the paths `assoc-in`ed and `update-in`ed, the keys of a literal map
`merge`d, and, for a new map, its keys whose value is not the input's
own plus the keys of the input's shape it leaves out (an optional key
not counted). Anything else, or a new map over an input of unknown
shape, makes the frame the whole value, with why. `describe` carries it
per step (`:frame`) and the plan shows it. A `changes` cap the frame
breaks is a static error naming the path; the `changes` law still runs
(composed, so proved and kernel-checked where the step laws are), and
is the only check where the frame is whole. No law is made of an
inferred frame. The data chain: the keys a step reads of its input
(`(:k in)`, `(get in :k)`, `(get-in in [:k ..])`, destructuring; not a
read with a default), and the keys of a nested step's `:in`, are held
against what arrives: `:in` for the first step, and per edge into it
the value the upstream step hands on, its shape inferred with maps
joined by the keys either may have (`iface/*may*`), or a nested spec's
`:out` shape. A key no arrival brings, when every arrival's shape is
known, is a static error naming the read; a key some arrivals bring is
taken to be optional. An arrival of unknown shape (after a join, an
unread path) leaves the reads unchecked, which the plan says (`:reads`
`:unshaped`). For a driver, routing's reading already holds each value
passed to be a step's outcome value, the join's value, or, for the
first step, the driver's input as it was; it now says how one fails
(alters, drops part of, invents), and a tampered return names its
path. The routing reads a call of a nested spec's entry fn (its
driver, or its first step where its steps call each other) as a call
of the nested step, so a driver can route a graph with a nested spec
(before, any such driver failed). The data chain uses the routing's
closed forms, which track per path where a value came from; `flow`'s
coarser provenance (calls/flow-facts) is left as it was, and still
checks a fn's own data path, a step's included. A join's shape and a
transformation the spec allows between steps were built since (below:
behaviour/join-shape, and `passes`). Not built: a law for a read whose
arrivals are unshaped (a read after a join whose steps' values writ
cannot shape is still unchecked, `:unshaped`).

**Concurrency, as built.** `all`, `any` and `join` parse into the graph:
a join is a synthetic step named by its members joined with `&`
(`fetch-user&fetch-orders`), registered with `:behaviour-joins` (its
members and combination). Proper completion is checked at load: every
branch of an `all` reaches the join and only it, one member per branch,
no step entered from outside its branch, no escape to `:out`, no join
after `any`, and no nested spec on a branch. Scheduling is erased before
reading (`future`, `future-call`, `deref`, `pmap`, `pcalls`, `pvalues`,
core.async `thread`/`go`/`<!!`/`<!`); `alts!!` reads as a race, one path
per channel. Routing checks a join only in a driver: the outcomes of the
member calls on a path give the join's outcome, and what the path passes
on must be what the join passes on for it. Laws after a join compose
through each branch run in turn (kernel route: profile-page's `render`
and `fetch-user&fetch-orders:error:out` kernel-check). Join exists laws
are witnessed. Temporal patterns explore every interleaving of the
branches statically.

A pattern's law over steps at once composes from `:in`
(writ.spec.temporal/law-form, behaviour's pattern-forks): each branch
of an `all` runs once on the fork's value, every path through it, and
the monitor is stepped over every merge of the branches' positions
(each branch's order kept), then the join's outcome, combined as the
spec says; for an `any`, each step as winner, over every order of each
set of the steps it may have started by then. The steps are pure, so
running a branch once and reordering its positions is what any
interleaving observes. Such a law names steps and predicates only, so
writ's prover and the kernel route read it (profile-page's and
mirror's `never` are proved). It walks instead (tested only, each run
expanded into every merge of its branches) where a branch loops, has
more paths than the composer takes, or the points the branches may
have got to pass 4096 (below).

Past 512 merges, and for an `any` of more than 4 steps, the law is not
spelled out order by order (writ-s87.23): writ.spec.temporal's
merged-form and raced-form make the monitor's form at each (how far
each branch has got, monitor state), or (steps entered, monitor) for a
race, once, bound to a name in a `let` around the rest, so the law is
the same conjunction over every order and grows with the positions,
not the orders (fan-out-spec, 34650 orders, and race5-spec are proved;
their -broken twins fail with the breaking order). Below those counts
the law is spelled out as before, so no law already made changed. A
walked or recorded run is read on every order too: temporal/order-ends
explores (node, monitors) over the trace, a node where each sequence
and each branch of a `{:par ..}` has got to, so every order is read
without listing them (interleavings, which lists at most 512, was what
the verdicts read, and an order past them that broke a pattern went
unseen; it is now for showing only).

A race written with a promise (writ.spec.returns/promise-race) reads as
`alts!!` does, only where nothing else can happen: a `let`'s `(promise)`,
every delivery the whole of a `future`/`thread`/`go` that is a binding
or statement of that `let`, one plain deref after them all, nothing
the delivered values read rebound in between. Anything else stays
effect code. A deref with a timeout is not read away.

Where the steps call each other, the step whose edge forks is the
join's driver: it must call every step the fork names (else a static
error), and its paths give the join's transitions, read as a driver's
are (routing/step-path's join cases), with what it passes on checked
against the join. The join's edge laws are exists laws over its code
paths (`chained-join-laws`), and the laws after the join compose
through its call (code-hops from the forking step).

A join passes on a shape, `(Tuple ...)` of its members' values for an
all-`:ok` combination, else the value of the member whose outcome it
gives (behaviour/join-shape, in edge-shapes), and reads of an item of a
vector input, `(:k (nth in i))`, are checked against it
(behaviour-chain/read-key, interface's `nth` of a Tuple).

**What an edge passes on, as built.** `(passes step {o (fn [v] ..)})`,
registered as `:behaviour-passes`, says an edge passes on `(f v)`
instead of `v`. It is applied where an edge's value is: outcome hops
(so laws of the next step compose through it), edge shapes, `:out`
laws, walks and writ.run. A driver that routes the edge gets a law per
path, `g:s:o#passes`, that what it passes is `(f v)` where the path
gives `o` (routing/passed-on; the path's tests of what the next step
then gives are dropped from it, as they say nothing of what is passed).
It is a static error on a join's edge, a nested step, an unknown
outcome, or an edge a step routes in its own code.

On an edge into a join (writ-s87.23) it says what that step hands the
join: walks and writ.run apply it as the step's outcome is read
(behaviour-run/passed), the join's value and shape are built from what
each member's edge passes (behaviour-join/member-value; with a
combination, the edge of the outcome the member gave, tested outcome
by outcome where the fns differ), and a driver's join source may hold,
for a member `passes` gives a fn, any form of its one call's result
(routing/join-source). routing/join-passes then makes a `#passes` law
per member, outcome and path, that what the driver hands the join for
the member is `(f v)` (or v, where that outcome has no fn but the form
is not the value as it is). order-count-spec proves it; -raw and -off
fail it. Where a step starts the join's steps in its own code it is a
static error (routing/own-join-passes), as for an edge a step routes.

**writ.run, as built** (writ.run, writ.spec.recorded). `(writ.run/run
target resources input opts)` finds target's behaviour spec as a nested
step is found (writ.spec.behaviour-graph/spec-of) and follows the
machine writ.spec.behaviour-run builds for walked laws, so a step's
outcome is read exactly as walks read it: a tagged vector (or its
constructor), `outcomes` predicates or states (exactly one must hold).
It returns `[outcome value]` with the trace on its metadata. A result
tagged with an outcome that has no edge, or in none, throws naming the
step, the result and the edges. A nested spec runs by its own graph;
`all` runs each branch in a future to its join and combines as
`combined` does (the default, or the spec's combination, passing on the
vector of values, else the first non-`:ok` member's value); `any` runs
its steps in futures and goes on from the first to deliver. Resources
are bound to `writ.run/*resources*` (futures convey it), not passed as
an argument, so a step stays the one-argument fn the check reads.
`:depth` caps a run (no cap by default). The trace is the walk's trace
without `:kind`: `{:step s :v x}`, `{:step s :outcome o :v v}`, `{:out o
:v v}`, `{:par [trace ...]}`, a join's outcome after its branches, a
nested outcome with `:nested`, the nested run. `:digest` maps or
(`:none`) drops values. Every run, finished or not (a throw, `:depth`),
goes to `:record` or `*record*`; `record-runs` appends to an EDN file.

Routing: a fn of the target (the `:entry` one first) that calls
`writ.run/run` with the target quoted makes the routing kind `:graph`:
nothing is read, the fn is the router (not an unspecified public fn),
and the report notes and the plan say the routing is the graph.

`recorded`: entries with `:trace` are runs of a behaviour spec's graph.
Each is read against the graph as a monitor: first step, each outcome
an edge, each move that edge, a fork's branches each from one of its
starts to the one join, the join's outcome `combined` of its members',
a race's steps those `any` names, the end the edge's outcome, nothing
after; a `:nested` run is read against its spec and must end in the
outcome given. Then each temporal pattern runs on every interleaving
(writ.spec.temporal's monitor), a position without `:v` taking its
predicates every way (a set of monitor states), so a verdict needs
every valuation to agree: on a finished run `:holds` or `:violated`, on
one cut short LTL3 (`verdict`). Any disagreement is `:inconclusive`,
which fails the check. Then the values (writ.spec.behaviour/value-laws,
built from the same step-law items, predicates and frames as the laws):
at each outcome position the value that entered the step and the one
it passed on meet the step's `ensures`, `when` and `changes` for that
outcome and its `at` (an `at` of every step included), and a step read
by `outcomes` gave the one outcome its predicates read of its result
(law `g:step`). Inputs are paired with outcomes per branch, a race's
winner by the entry in its `{:par ..}`; a `:nested` run is held to its
own spec's laws, its messages prefixed with the outer position; join
steps have no step laws. A failure names the run, the position (with
branch), the law and the values. A law whose values the run did not
keep (no `:v`, `:digest :none`) or digested (writ.run now marks the
trace `:digested true`) is listed as not checked with why, in the
result's `:unchecked` and the report, and does not pass or fail the
check; a digested run's values no longer feed pattern predicates (they
were read as the values, deciding patterns on hashes). The `:out` laws
are checked on the values too: value-laws, given the law context the
check makes (law-ctx, read once per recording; without the code when
writ cannot read it, so only `:out`'s own shapes count), adds out-items
for the step's edges to the spec's outcomes, a join's included. Each
fn step with a kept input is replayed: its fn, as the walked laws'
machine runs it, is called on the input and its outcome read as the
machine reads it, and must equal the recorded outcome and value (a
throw, or a result in none of its outcomes, is a failure). A step is
replayed only when writ can read its fns' source and finds them pure
(its fn, the fns a `step` form maps it to, or a state's header `:step`
fn, as the machine runs them): no effect (writ.spec.effects/effects-of)
and no read of `writ.run/*resources*` on any chain of calls
(effects/uses); else the
replay is listed as not checked with why. The values must also pass
along the edges as they are: the first step's input is the run's `:in`,
each entry the value the outcome before it passed on (a fork's branches
the value before the fork), the end the last outcome's value. With
`passes`, writ.run's outcome position keeps what the edge passes on as
`:v`, as walks do (so a pattern's outcome predicate reads the same
value), and the step's own value as `:own`: the step laws but `:out`,
and the replay, read `:own`, and `:v` must be `passes`' fn of it (not
checked on a digested run, whose digest of `:own` says nothing of it).
A run without `:own` there leaves those laws unchecked, and is replayed
by comparing `passes` of the code's value with `:v`.

**Migration, as built** (writ.spec, writ.spec.surface,
bin/migrate_behaviour.clj, docs/migrating-to-behaviour-graphs.md).
`machine`, `flow`, `invariant` and a `graph` named by a symbol with a
map of rules (and the oldest `{:states .. :edges ..}` graph) are macros
that fail, naming the migration doc and the script. Every replacement
registers what the old form did, and the same checks run on it, so no
check got weaker and law names are kept:

- A spec without `:in` or `:out` opens its `graph` with a map. With
  `:step`, the graph's states are values: `(graph {:step f :final ..
  :states .. :events .. :name m} state {event state} ...)`, the first
  row's state the start, is a machine (registered `:value-graph`, kept
  as `:machines`), checked exhaustively as before. Without `:step`, the
  map is the rules of the graph of types the anns make: `:start`,
  `:final`, `:tested`, `:witnesses`, `:actors`, `:model`, `:runs`,
  `:depth`, and `:name`, which keeps the old graph name, and so the law
  names proofs, hints and baselines cite (default: the target's last
  part). A graph of types has no rows.
- `(never a b)` and `(before a b)` in such a spec are the path rules
  `:never` and `:before`: two types go to the graph of types, two values
  to each graph of values that has both states (one that names a state
  none has is a graph error). The other patterns stay behaviour-only.
- `(at State pred)` in such a spec is the invariant of that state
  (`at` with a step stays a step law in a behaviour spec). The graph
  name it once had to repeat is gone, so "names a graph the spec does
  not have" can no longer happen; an `at` of a type that is no state is
  still an error.
- `flow` is `(calls f [param ...] chain ...)`: the chains, checked by
  calls/flow-facts as before.

Where this first differed from "The one model": the ann step options
stayed on the anns, and a graph of types was not written as edges. The
first is closed, below; the second is a decision. `bin/migrate_behaviour.clj` rewrote every spec in the
repo, the examples and the trial projects mechanically, with no TODO; it
runs `bin/migrate_graph.clj` first, and leaves a TODO only for an
`invariant` whose keyword names no type the file declares.

**Graphs of types, step mappings, states and split, as built**
(writ.spec, writ.spec.surface, writ.spec.behaviour-graph,
writ.spec.behaviour, writ.spec.behaviour-split).

- *The ann step options are step forms.* `when`, `changes` and a new
  `by` say what a graph of types' step does beyond its types; `:tested`
  is the graph's `{[State f] "why"}`. A form names its step by its fn
  (every ann of it that is a step, or every ann of it when none is one
  without options) or by `[State fn]`, the ann that steps from State, and
  takes one value or a map of the step's targets to values. A guard map
  is a step of cases, in the map's order; `changes` and `by` then take
  one value for all cases or a map per target. `rederive` folds the forms
  into the anns' edges before the graph is made, so the edges, and with
  them every law (step, `->target`, `:refused`, `:when`, `:when.N`,
  `#k`, `:cases`, `:frame`, `:model`), are those the options made: the
  migrated demo and trial specs give the same law names and the same
  propositions. An ann's step options fail, pointing at the migration
  doc. One thing the options said that a guard map does not: two cases
  into one target; the script leaves such an ann with a TODO (none
  exists).
- *A graph of types is not written as edges, by decision.* Its edges are
  its anns: `(ann withdraw [Open Nat -> Open])` is the edge Open to Open
  by withdraw, with a Nat beside the state. Rows would restate each
  ann's types, and its steps are fns of any arity on a state, not one
  routed step of one input. What the design asked of the edges, the
  behaviour forms, is what the step forms give.
- *A behaviour guard's clauses.* A behaviour `when` whose guard is an
  `and` gets `g:step:o:when.N`, some input reaching the step fails clause
  N while the others hold (composed, so proved or witnessed; a walked or
  chained step notes it is not checked). The refusal and
  some-value-passes laws of a graph of types' guard are, for a behaviour
  step, the `when` law itself (where the guard fails the edge is not
  taken) and the edge law `g:step:o` (some input that reaches it takes
  the edge, and so passes the guard). No law name changed.
- *Step mappings.* `(step charge f)` or `(step charge [f g])`: the step
  is `(g (f s))`. The lowered defns the graph is read against
  (`behaviour/defns-of`) gain the step as a defn of that body, and every
  call `(g (f x))` in the target's code is read as `(charge x)`, so the
  outcomes, routing and data chain read it as a fn step; each behaviour
  law's call of the step is rewritten to the chain
  (`bgraph/with-mapped-calls`), so laws run and are proved over the real
  fns; walks and `writ.run` run the chain. A driver that binds the
  intermediate result (`(let [r (f x)] (g r))`) is not read as a call of
  the step.
- *Steps named by a state.* The header's `:step f` names the fn that
  moves the program's state; `(step s (fn [v] ...))` makes s a state.
  It is a step mapped to f whose outcomes are predicates: an edge to a
  state step is the target's predicate, the one edge to `:out` is "in no
  state" (several need `outcomes`), and its own predicate is an `at` of
  it, on the first step too (then over `:in`). So the laws are the
  refinement check: every move from the state is an edge, each edge is
  taken, no result is in two states, what reaches it is in it. Calls of
  f are not rewritten (f is every state's), so a driver that loops over
  f is read as no routing, a caller's.
- *Split.* `spec/split` proposes each region a step dominates (two or
  more steps, not the whole graph, no fork or join) as a nested spec:
  its rows, its `:out` (the edges leaving it, an outcome in `:out` kept,
  a step named as a keyword), the `:in` edge-shapes infers for its entry,
  the outer graph's rows with the region as one step, and the forms that
  name a moved step. What the design leaves undefined, and `split` does
  not do: moving the steps' code into the nested spec's namespace, and
  rewriting the routing so the outer code calls the nested entry.

**State vars, as built** (writ.spec.behaviour-vars, writ.spec.vars,
writ.lean.clj-model.state, writ.spec.recorded-vars; writ-c7d.1).
`(vars {cash Nat, sales Nat})` declares the target's atoms, refs and
volatiles the steps share, with the shape of each value; the graph's
state is the step, its value and the vars, as a TLA+ spec's state is its
variables.

- *Effects.* Each step's reads and updates of the vars are read through
  the call graph, from the same rewrite the kernel route uses, after
  quint's effect system (src/effects: the reads/updates effects, the
  pure/view/action modes, the multiple-updates check; Apache-2.0,
  Copyright 2022 Informal Systems). Several updates of one var in a step
  are sequential composition, not an error: the step's update is the
  composite. What the rewrite cannot model (a var as a value, a fn
  literal, loop, try, lazy or deferred form over one) is the
  step's `:unread`, noted in the report.
- *Laws.* Every behaviour law also binds `v__var` of the var's shape and
  runs its body in `(with-vars [var v__var ..] ..)`, which sets the vars
  under a global lock and puts them back. `ensures` of four arguments
  relates the vars before and after; `at` of two reads them as the step
  is entered; `changes` names vars beside keys, and a frame that leaves
  out a var the code updates is a static error (the frame inferred from
  the code caps it). `g:step:vars` is that a step that may update a var
  leaves it of its shape. Static: undeclared references of the target,
  non-references, validators and values not of their shape.
  The static check reads the target with each op on a declared var
  replaced by the value it computes (`purified`; an op on a local that
  shadows a var's name is left alone), so the code is still type- and
  purity-checked; any other effect is refused as before.
- *Independence.* The state map takes each var to be a cell only its
  ops change. A var with a validator or a watch, two vars holding the
  identical reference, and a reference inside a var's value break that
  (`independence-problems`, in the trusted rewrite) and are refused
  statically, by the kernel route's `with-vars`, and for a recorded
  replay. A step whose code changes state the vars do not name, through
  any namespace (an alias of a declared atom elsewhere, a watch added at
  run time), is `:unread`: refused in a fork and never taken to pass its
  state on round a loop. `add-watch`, `set-validator!` and the other ops
  that change what later updates do count as `:state` effects.
- *Kernel.* A law's body is rewritten so each fn that reaches a var
  takes the vars as a trailing map and returns `[value map']`, in
  evaluation order (ANF), and the target's fns are modelled from their
  rewritten source. The rewrite refuses rather than approximates; such a
  law is `:not-checked`. Checks are slow: 30 s to 2 min per law on the
  drawer demo, more than the default 60 s budget for several.
- *Concurrency.* The pure-branch argument (a law over one interleaving
  of an `all` holds of all of them) holds only when no branch updates a
  var another reads or updates (Bernstein's conditions). An `all` that
  breaks them is no error: the laws that read its branches in turn are
  refused, and the model check, the ranks and action properties state it
  as its interleavings (writ-c7d.14, below). No update in a step an `any`
  races (the losers run on), and no unreadable effects in either, are
  still refused statically.
- *Loops.* A loop that passes its input on unchanged but whose steps
  update a var is not taken to bring nothing new (`passes-on?`), so its
  steps range over every round, not only the first.
- *Runs.* `writ.run` records `:vars` on each step position, the values
  as it was entered and as it gave its outcome. `recorded` holds the
  vars' laws to them, and replays a step whose only effects are on
  declared vars with the entry values set, comparing what it leaves in
  the vars it updates; a run without `:vars` leaves those unchecked.
- *Agents* (writ-c7d.10). `(vars {jar (Agent Nat {+ [Nat]})})` declares
  an agent var by its value's shape and the actions the steps send it,
  with their arguments' shapes. Its state is `{:value x :pending [[action
  arg ..] ..]}`, an action named by the qualified keyword of the var that
  holds its fn. A send appends to the queue and runs nothing; the agent
  running its first action is an environment move, taken at every step
  by the state search and the model check, and an obligation of its own
  in the induction (`s:jar.+`). The action's own sends go after the rest,
  as Clojure holds them until it ends. That is faithful only if a step is
  one atomic move over each agent, so a step that reads an agent twice
  or after it sends to it is refused (a reduction, after Lipton), as is
  an action that touches another var, `send-via`, `await`, and a send
  whose value is used. Laws composed past a step that touches an agent
  are not given: its actions may run in between, which only the search,
  the induction and the model check state.
- *Guards and walks* (writ-c7d.11). A `when` guard may read the vars,
  `(fn [s s' v])` or `(fn [s s' v v'])`. A walked run keeps the vars each
  step was entered with and left, so a step's laws over them are tested
  on walked runs as on composed ones. A step that calls the next in its
  own code hands on the vars it was entered with when its own code
  updates none, and its laws over them compose; one that updates a var
  before the hand-off has those laws, and those of the steps after it,
  noted, not claimed.
- *Not built.* Nested specs sharing a var with their outer spec. Filed
  under writ-c7d.
- *Inductive invariants* (writ-c7d.4). `(invariant name pred-or-map
  :by [...])` is a new form rather than an extension of `at` or
  `always`: `at` is a step's precondition, checked where the step is
  entered from its predecessor's laws, and `always` a run property
  over walked or composed runs; neither carries a strengthening or a
  per-transition proof. An invariant is proved by induction over the
  graph's transitions (`writ.spec.behaviour-induction`, which reads
  them off the hops the step laws use, so a new kind of transition
  adds a case there): an obligation law per transition, one for the
  first state, and a bounded runs law that tells a real violation from
  a counterexample to induction. The composition is checked by the
  kernel as Quint's `holds%` (`writ.lean.reachable`, Veil's
  reachable-state library and Quint's `#gen_steps`, `holds_by_invariants`).
  Not stated, so left unproved with the reason: a step with no carrier,
  a nested spec when vars are declared, a fork whose branches update
  vars. Quint's lock and semaphore fixtures are conformance demos
  (`quint_lock*`, `quint_semaphore*`), over a script of moves in place
  of nondet choice.

### Environment and nondeterminism, as built (writ-c7d.3)

- *Form.* `(on from {:with {p S}}? {event target-or-{:to :when :by :with}})`,
  `from` a step, a vector or `:any`. Next is the disjunction of the
  steps' code and the enabled events, each guarded over the step (the
  position), the value and its parameters. A wait step is a row whose
  every outcome is an event of an `on` naming it explicitly, with no
  `:to`; it has no fn. `:out {}` makes a spec whose runs never end, its
  default depth 20 (quint's `--max-steps`).
- *Decision.* Events are graph edges, so the graph-decided patterns, the
  soundness of :out and the diagram see them, but they are not code: no
  step law, routing or replay applies to them, and a step an event leads
  to has what reaches it sampled from runs.
- *Choice.* Ported from quint (writ.spec.nondet, writ.spec.env-run):
  squares-rnd's generator, the picker's bounds and pick, `oneOf`'s
  retries over mixed-radix positions when every bound is below 100,
  `false` on an empty set, a large powerset picked once, and
  `actionAny`'s shuffle-then-first-enabled. Divergences: writ iterates
  sets in sorted order where quint uses hash order; a nested `maps-of`
  range is picked by its own bounds; a bigint is built from 32-bit draws.
- *Checks.* Patterns over runs the environment moves are tested, never
  composed: per input a breadth-first search of every [step value]
  state, when each parameter set has at most 100 values and there are
  at most 20000 states (lassos for `leads-to`/`once`), giving the
  shortest violating run; else 16 sampled runs per input. `g#deadlock`
  (no enabled event at a wait step, not at an end) and `g:step:event`
  (some run takes it) are the environment's own laws. quint's simulator
  does not report deadlock; writ does, since a wait step that no event
  can leave is a stuck system.
- *Conformance.* quint's picker_tests, stateful action_any, the
  NondetChecker rule (a `:with` must be a set), oneOf_empty_test,
  tictactoe ok and violation, Veil's lock, two_phase_commit ok (288
  states, as Veil counts them, plus the state before init) and bug
  (consistencyInv broken) are writ tests (test/writ/nondet_test.clj,
  test/writ/behaviour_env_test.clj).
- *Invariants.* Each event is a transition of kind `:env` in
  writ.spec.behaviour-induction: its obligation ranges over the step's
  type (a wait step's `ann`) and, by `every?`, over every value of its
  parameters drawn in turn, guard => the invariant after `:by`. An
  infinite parameter set leaves it unstated, so the invariant is
  `:unproved`; a failing one gives a CTI showing the event. Lock `safe`,
  semaphore `mutex`/`freeWhenEmpty` and ballot (`counted` alone is not
  inductive; with the keys of votes the participants it is) are ported.
- *Events over vars* (writ-c7d.16). An `on`'s `:when` reads the vars
  and its `:by` updates them; the state search, model check, induction
  and kernel certificate keep them in the state, and each value of an
  event's parameters starts from the same vars. Quint's lock (`safe`
  inductive, `mutex` alone not, at enter) and semaphore (model checked)
  are ported driven by their environment. Temporal properties may read
  the vars, `(fn [s v] ..)`, and a `:rank`'s obligations carry them
  (writ-c7d.24); a rank of a property about steps over vars is not
  stated yet.
- *Not built.* `g:s:e:out` shape laws for events; composed or
  kernel-checked event laws; events at fork
  branches; a driver-routed graph with wait steps. Filed under writ-c7d.

**Fairness and liveness, as built** (writ.spec.liveness-forms,
writ.spec.liveness, writ.spec.liveness-rank, writ.lean.temporal).
`(fair :weak a)` and `(temporal name formula :fair .. :rank .. :within ..
:via ..)`, and `:fair` on an `on` event. Translated from Quint, not
designed afresh:

| writ | source |
|---|---|
| `Writ.TL.*` (sp, act, always, eventually, leads_to) | lean/Quint/Temporal.lean |
| `Writ.Liveness.eventually_of_leads_to_not`, `leads_to_by_rank`, `wf1_inv`, `leads_to_mono` | lean/Quint/Liveness.lean (Lentil's rules) |
| `G.live` held to `holds_temporal%` shape and the three axioms | lean/Quint/Liveness.lean, Tests/TemporalProofs.lean |
| WF/SF, ⟨A⟩_v needs s' ≠ s | Quint's `weakFair`/`strongFair` (TLA+) |
| fair-lasso search: Tarjan SCCs, Emerson–Lei for SF | TLC, Veil's checker |
| lasso `:loop` convention | src/veilItf.ts |

Divergences, each forced by writ's shape: formulas are over state
predicates and step relations, not arbitrary temporal formulas, so the
rules are stated for those (`wf1_inv`'s premises at absolute indices);
`or_and_implies` is not ported, cases on `Step`/`Fair` do its work;
`wf_of_sf` and `always_eventually_of_leads_to_true` are added to get SF
and infinitely-often from WF1; rank obligations range over a position's
type with Quint's invariant `inv := True` (no reachability invariant
yet); fairness is declared on the spec and per property rather than in
the formula's antecedent; writ's `init` is a step, so a port declares
`(fair :weak init)` where Quint's init is no step; Quint's state
constraint (counter.qnt's `belowFive`) has no form, the search's 1000
states per input bound it instead. The Dwyer-pattern `leads-to` of
`writ.spec.temporal` is unchanged: the new forms live in `temporal`.

- *Conformance.* kettle.qnt's lasso (kettle_lasso.out), tlcLeadsTo's
  four verdicts and its lasso, fairness.qnt's three, fairness_proofs
  (stepFairDone proved, noopFairDone refused), weakFairness and
  strongFairness (SF holds, WF alone and WF of the sensor fail), and
  counter.qnt (unbounded: tested within the bound, proved by a rank) are
  writ tests (test/writ/liveness_test.clj, test/writ/lean/temporal_test.clj).
- *Found ranks* (writ-c7d.22, writ.spec.rank-search). With
  `{:synthesize true}` a property with no `:rank` is given one: the
  distance to Q over the explored graph (fair steps first, then any),
  fitted per position to a constant or `c - f`/`f + c` of a measure (the
  value, a number field of it or of the vars, a collection's count), so
  that it is stated over the whole type, not only the states seen. A
  candidate is screened over the explored states (natural, never raised,
  lowered by A, A enabled) and the first that passes becomes the
  property's `:rank`, proved by the obligations above and the kernel.
  Several fairness and no `:via` tries each. The table of distances
  itself is never proposed. counter.qnt's rank (6, then 5 - n) is found.
- *Synthesized strengthenings* (writ-c7d.19, writ.spec.updr). UPDR, as
  Veil's `#updr`, over the states the obligations range over, enumerated
  (finite types; a position typed Any ranges over what the search saw),
  the transitions run through the code. Vocabulary: Bool fields,
  `(Set T)` fields as relations over T, small enums, the position; a set
  field of the value no move changes is the instance's domain (quint's
  `const`). The result is a `:by` map `{step (fn ..)}`, proved as any
  `:by`. semaphore_updr.out's clause is found and kernel-checked;
  token_updr.out's "no universal invariant" comes back as the abstract
  counterexample. Divergence: sorts are finite (the domain field gives the
  sizes), where Veil's are unbounded.
- *Not built.* Reachability invariants as the
  rank's region; liveness over vars (forks, joins and nested specs below); an
  SF-specific rule (SF1), so a rank's helpful action is WF-used even when
  declared strong (`wf_of_sf`). Filed under writ-c7d.

### A spec the environment drives, as built (writ-c7d.27)

Before this, an induction (#104), a model check's certificate (#106, #108)
or a rank (#105, #109) of a spec with `on` events and no `:entry` was
capped at `:tested`: "no :entry, so routing is unchecked". For a spec
the environment drives, that cap asked for something that is not there.

- *What is proved.* When the spec has events and nothing in the target
  routes its steps (routing kind `:none`: no `:entry`, no fn named `run`,
  `handle` or the graph's name that calls a step, no step calling a
  step), the graph is the routing, as a TLA+ spec's Next is: the
  environment, not code, picks which enabled event fires, and the code
  steps (an `init`, a step an event leads to) are run where the graph's
  edges put them. A `:proved` verdict is about that system: the spec's
  model of an environment-driven system, with its event fns and step
  code proved. It says nothing of some other code that might call the
  same fns in another order, and the report says so ("proved about the
  spec's model of an environment-driven system ...").
- *What it rests on* (writ.spec.event-basis, called from
  `behaviour-induction/routing-basis`, which the model check and the
  rank share):
  (a) the events' guards and effects, which are code: every obligation
  over an event runs its `:when`, `:by` and `:with` through the real
  fns, so each must be proved, as before; and each must be a function of
  the state, since the model takes it as one: writ.spec.effects reads the
  target fns the events call and the event forms themselves (read as a
  fn of the spec's namespace), and an effect (`swap!`, I/O, the clock)
  leaves the verdict `:unproved`;
  (b) every fn step giving only its declared outcomes and passing what
  its edges say: its step law (`g:step`, `#same`, `#passes`) proved, as
  an `:entry`'s routing laws are; a fn step with no `g:step` law among
  the results is `:unproved`, not passed over;
  (c) nothing outside the steps and events changing the vars: with no
  driver no code outside the steps runs, and an event's effects on the
  vars are read as its transition's (writ.spec.event-basis reads them with
  the vars purified), so (c) holds of every spec this proves.
  A fn of the target that calls a step (by `writ.spec.calls/call-graph`)
  is a driver the spec names no `:entry` for: `:unproved`, its routing
  unchecked. A target whose source writ cannot read is `:unproved` too.
- *Mixed and driven specs* keep #104's basis: an `:entry`, or a driver
  writ finds by name, has its routing laws (`#route`, `#cases`) and the
  outside-updates check. A spec with no events and no `:entry` keeps the
  cap: code nothing in the target is seen routing could be routed any
  way.
- *Kernel-checked laws.* Under `{:kernel true}` a law writ only tested
  that the kernel checked is a proof, of the same statement, so a
  routing law, an induction or rank obligation, or a certificate law
  that is kernel-checked counts as proved for the verdict (its `:status`
  stays writ's). This is what takes the demos over: the prover does not
  prove a constant `init` step's law (`g:init`, stuck on `vector?` of
  the literal it returns), and the kernel does.
- *Bug fixed on the way.* With no `:entry`, a driver writ found by its
  name (`run`) was never read for updates of the vars outside the steps
  (`outside-updates` looked only at `:entry`), so an invariant the driver
  breaks between steps could be proved. It now reads the routing's fn.
- *Demos.* `:proved`, kernel-checked: counter-mc-bounded (model check),
  event-counter-inv (induction), event-counter-rank (rank, the bound as
  its region), two-phase-mc (289 states, 150 s). Bakery at N = 2 is no
  longer capped, but stays `:tested` on its init step's law, which the
  kernel cannot model yet (writ-c7d.43). Never `:proved`: a start step giving an
  outcome its graph lacks, a `:by` the prover cannot read
  (event-counter-tested), an event that logs to an atom, a target fn
  driving the start step, a driver named `run` updating a var
  (test/writ/event_basis_test.clj).
- *Not built.* Quint's lock, semaphore and ballot inductions stay
  `:tested`: their obligations are neither proved nor kernel-checked
  (the prover stops at `writ.spec.nondet/items` and `set?`, the kernel
  model has no `(Or :a :b :c)` type, `conforms-in?` or `zipmap`;
  writ-c7d.39). The prover's proof of a constant step's law
  (writ-c7d.40), so that no kernel is needed. Events over vars
  (writ-c7d.16). Drivers in other namespaces than the target
  (writ-c7d.42).

### Forks, joins and nested specs in the model check and liveness, as built (writ-c7d.28, writ-c7d.24)

- *The search.* `writ.spec.model-search/moves-of` takes steps at once the
  way walks and the temporal patterns already read them: an `all` starts
  its branches together and each then moves in turn, every order taken. A
  state inside a fork is the branch that moved last, at its step with its
  value (or at the join it reached), with where the others are
  (`:par`). The last branch to reach the join takes the join's outcome,
  combined as `writ.run` combines it, and the join's edge. An `any` goes
  on from each of its steps as the winner. A nested spec is taken as the
  outer spec sees it: each outcome its edges take, with every value of the
  shape its `:out` gives that outcome, when that shape is a finite type;
  otherwise the search is open. Events at a branch's step, a nested spec
  on a branch and a nested spec in a spec with vars stay open.
- *The certificate.* The model check states the induction's transitions
  for these too: the fork's (to each branch's first step), each branch's
  edges, the join's (from the step that forks, the branches run in turn),
  and a nested spec's, over every value its interface allows
  (`obligation-prop`'s `:binder-values`), resting on the nested spec's own
  check (`:relies`). R holds each value once per position, whichever
  branch positions it came with. With pure branches that leave the vars
  alone every state of an interleaving is one branch's own state, so these
  transitions cover every state a run is in; a fork whose branches update
  the vars stays unstated, as in the induction. profile-page, split-tally
  (fork past the first step), mirror (a race) and crossing (a nested walk
  light) are proved and kernel-checked.
- *Violations through an interface.* A nested move is the interface's,
  not the code's, so a state breaking an invariant reached through one is
  reported `:violated` only when the nested spec's own runs from that
  value make each such move (`model-check/interface-only`); else it is
  `:unproved` (crossing-loose).
- *Liveness search.* `writ.spec.liveness` searches every spec through the
  same moves (the separate `env-moves` path is gone from it), so temporal
  properties read forks, joins and nested specs; a property reads the
  branch that moved last. A move's label is the step whose outcome it
  takes, the branch that moved inside a fork. A run that ends at an
  outcome in `:out` stays there as a stuttering state, as the vars' and the
  shared searches already had it.
- *Ranks.* `writ.spec.liveness-par` states an `all` for a ranking as
  positions where every branch is (each at a step of its branch or at the
  join with its member's outcome, and which moved last), its value the
  vector of the branches' values, typed by the Tuple of theirs. Its
  transitions are the fork's entry and each branch's step from each
  position, the last arrival taking the join's outcome on. A rank there is
  the sum of the branches' ranks at their steps; P, Q and R read the branch
  that moved last; the :invariant region holds of every branch. These
  replace the branches' steps, the fork and the join in the system the
  kernel checks (`writ.lean.temporal` takes positions as data, so it needs
  no change). An `any` is a transition per step it may start. A nested
  spec is a transition over every value of its interface's finite shape;
  since its interface does not say its runs end, the fair action may not
  take it. split-tally's `finishes` is proved by a rank over the fork,
  crossing's `goes-across` with the nested light as a transition.
- *Forks and nested specs over the vars* (writ-c7d.12, writ-c7d.14,
  writ-c7d.83). A fork whose branches update the vars, or with an event
  at a branch's step, is stated by the model check's certificate and by
  the ranks as the positions where every branch is and each branch's step
  or event from each, the vars set around it (pair-bump, pair-ack). The
  same positions carry action properties, by induction and by the
  certificate, and a `◇□[A]_v` premise: at a fork's position `[A]_v` and
  the view read the value of the branch that moved last, as the search's
  state is that branch's. A nested spec in a spec with vars keeps the
  outer vars when no code it runs touches state beyond its own vars and
  none of its vars holds a reference the outer ones hold
  (`behaviour-vars/nested-frame`, crossing-tally); otherwise its
  transition is unstated (shared-crossing).
- *Not built.* A nested spec's run shown to end, so it may be a rank's
  fair action; nested shapes that are not finite types.

## Sources

Mycelium and Maestro (github.com/yogthos/mycelium,
github.com/yogthos/maestro), Dwyer/Avrunin/Corbett property specification
patterns, Declare (LTLf templates), van der Aalst's workflow-net soundness,
LTL3 three-valued monitoring (Bauer et al.), P's PObserve, TLA+ trace
validation (Cirstea et al. 2024), XState v5 `setup()`, Scribble and
choreographic projection, Event-B refinement, and Clover's consistency
checks for LLM-written specs. The research notes are in this session's
survey; the links are in its comparison table.
