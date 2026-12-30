# Changelog

## Unreleased

### Behaviour specs

- A spec whose header gives `:in` or `:out` is a behaviour spec. Its graph
  maps each step's outcomes to the next step or to an outcome in `:out`.
  The static check covers step binding, targets, reachability of every
  `:out` outcome, soundness and nesting cycles. Laws are generated per step
  and per edge. (#68)
- Outcomes are read from the step's code. A tag the graph has no edge for,
  or an edge no path produces, is a static error naming the path. Steps
  that return plain values give outcomes as predicates with `outcomes`.
  Walked runs stop at `:depth` (default 10000), and a run cut off there is
  inconclusive instead of passing. (#69)
- Routing is checked against the code. A driver fn (named by `:entry`, or
  `run`, `handle` or the graph's short name), steps that call each other, or
  both together are read for the transitions they take. An edge the code
  takes that the graph lacks, or the reverse, is a static error. A route
  decided by data becomes a `g:step#route` law. (#71, #74)
- Step laws range over what reaches each step, composed from `:in` through
  the upstream steps, so the kernel can check them. Over the demo specs the
  kernel-checked step laws went from 5 of 18 to 14 of 19. (#71)
- New step laws `ensures`, `when`, `changes` and `at`, per step or per
  outcome. They are ordinary laws and go to the prover and the kernel route
  like the others. (#77)
- `:out` shapes are checked (`g:step:o:out`), and `:out` may be a vector or
  left out so writ infers it. Steps after a nested spec range over its
  interface, and steps after a loop that changes its value range over the
  loop's root and invariant. A law that rests on a nested spec's interface
  says so, and the outer check fails when the inner one does. (#83)
- Each fn step's frame is read from its code, per outcome, and shown in
  `plan`. A `changes` cap the frame breaks is a static error. The data chain
  is checked before any law: every key a step reads has to be brought by
  `:in` or by an edge into it. A driver that alters, drops or invents what
  it hands between steps is reported with the code path. (#91)
- `(all a b)` starts steps at once, `(join a b)` waits for them and
  `(any a b)` races them. The graph is checked at load for proper
  completion. Routing reads futures, `pmap`, `pcalls`/`pvalues`, core.async
  `thread`/`go`/`<!!` and sequential calls the same way, and reads `alts!!`
  as a race. A race written as futures delivering to one promise is read
  too. (#89, #98)
- `(passes step {o (fn [v] ...)})` lets a driver change what an edge hands
  on, only as the fn says, with a law per driver path. A join passes on a
  `Tuple` shape, and pattern laws over `all` and `any` compose from `:in`
  over every order of the branches. (#98)
- Step forms replace the ann options on a graph of types: `(when f guard)`,
  `(when f {Target guard ...})`, `(changes f ...)`, a new `(by f #{:role})`
  and `:tested {[State f] "why"}`. `(step charge [price settle])` maps a
  step to the code that does it, a header `:step` with `(step locked (fn [s]
  ...))` makes steps states of one step fn, and `spec/split` proposes
  single-entry cuts as nested specs. An `and` in a `when` guard gets a law
  per clause (`g:step:o:when.N`). (#96)
- `machine`, `flow`, `invariant` and the named graph are retired in favour
  of the behaviour-graph forms. The old forms fail with a pointer to
  `docs/migrating-to-behaviour-graphs.md`, and `bin/migrate_behaviour.clj`
  rewrites a spec. (#92)
- `plan` prints a behaviour spec: interface, bindings, edges, how outcomes
  are read, the laws each step gets, routing and loops. `mermaid` draws it
  as a `stateDiagram-v2` with nested specs as composite states. (#79)
- Static errors and composed law text show destructured locals by their
  source name instead of the macro expansion. (#78)
- The README and the skill guide lead with behaviour specs, with a worked
  example. Writing it turned up two bugs in the spec-alone check, which
  skipped behaviour graphs and called a law over a step vacuous. Both are
  fixed. (#76)

### Temporal patterns

- Behaviour specs take `never`, `always`, `once`, `before`, `after` and
  `leads-to`, each with an optional scope (`globally`, `before r`,
  `after q`, `between q r`, `after q :until r`). A pattern no path breaks
  holds with no law, and one every route breaks is a static error naming the
  run. The rest become `g#kind` laws, proved where the steps compose and
  walked otherwise. (#81)

### State variables and environment events

- `(vars {cash Nat, sales Nat})` declares the state a behaviour spec's steps
  share, so atoms, refs and volatiles can be modelled. Reads and updates of
  the vars are inferred through the call graph. `ensures` takes
  `(fn [s s' v v'])`, `at` takes `(fn [s v])`, and `changes` names vars as
  well as keys. Sharing a var across `all` branches, or updating one in a
  step raced by `any`, is refused statically. (#101)
- `(on from {event target-or-{:to :when :by :with}})` declares events from
  the environment. A step whose every outcome is an event is a wait step
  with no code, and `:out {}` makes a spec whose runs never end. Deadlock at
  a wait step is its own law (`g#deadlock`) and each event gets a witness
  law. Choice follows Quint's picker, `oneOf` retries and `actionAny`, in
  `writ.spec.nondet`. (#103)
- Quint's effect-inferrer, mode-checker and ITF tests are ported as
  conformance tests. They found and fixed several bugs: updates on both
  branches of an `if` or `case` counted twice, an update in a fn called
  twice counted once, a law predicate that updated a declared var was
  accepted, same-named vars from different namespaces were read as one, and
  a trace holding a value EDN cannot carry passed validation and then failed
  to read back. (#102)

### Invariants, model checking and liveness

- `invariant` in a behaviour spec says what holds in every state a run
  reaches. It is proved by induction with one obligation law per transition
  plus one for the first state, and `:by` strengthens it with other
  invariants. A failing obligation comes back as a counterexample to
  induction (an EDN trace marked `:kind :cti`), and a separate bounded runs
  law looks for a real violation. The report's `:invariants` gives each
  verdict. With `{:kernel true}` the composition is checked in
  `writ.lean.reachable`. (#104)
- `(model-check {...})` explores every reachable state with a BFS, steps run
  their code and `on` events run with every value they draw. A violation is
  the shortest run, as a `writ.trace`. A complete search certifies the
  invariant through chunked `every?` laws that the kernel can check.
  `:max-steps`, `:max-states` and state constraints leave the verdict
  `:inconclusive`.
  Semantics are ported from Quint's Veil checker. (#106)
- `fair` and `temporal` add fairness and liveness. A property's law searches
  for a fair lasso (Tarjan SCCs, Emerson-Lei for strong fairness) and
  reports it as a `writ.trace` with `:loop`. With `:rank`, each obligation of
  Quint's `wf1_inv` and `leads_to_by_rank` is a law the kernel composes. (#105)
- `(temporal n (always-action (fn [s s'] ..) :keep [:k ..]))` states an action
  property, TLA+'s `[][A]_v`: every step meets A or leaves the view as it was.
  The search reports the run to the first step that breaks it. It is proved by
  induction, a `keep:` and an `act:` law per transition, or by a model check's
  reachable set, and the kernel checks the composition (`writ.lean.action`).
  `(=> (eventually (always-action ..)) (eventually p))` is searched too.
- `(infinitely-often (must-change A v))` states `[]<><<A>>_v`, quint's
  `always(eventually(A.mustChange(v)))`. The search looks for a fair lasso
  whose loop takes no `<<A>>_v` step, over the model check's graph too when the
  spec has one. A `:rank` proves it, and proves the `◇□[A]_v` premise forms,
  their step obligations taken only over steps that meet `[A]_v`; the kernel
  checks both compositions (`writ.lean.action-live`).
- Action properties work in a spec with `vars`: A may read them,
  `(fn [s s' v v'] ..)`, and so may the view, `(fn [s v] ..)`. The search keeps
  the vars in its states, the induction's laws range over their shapes, and
  `writ.lean.action`'s state carries them. Where a spec's model check saw
  every state, the temporal search from an input reuses its graph instead of
  stopping at 1000 states, so credits' `changeProp` holds rather than being
  bounded. (#120)
- `check` with `{:synthesize true}` searches before it proves. An invariant
  that is not inductive gets a strengthening found by UPDR (Veil's `#updr`)
  over the enumerated states, with no SMT; when no universal one exists it
  reports the abstract counterexample, as `token_updr.out` does. A temporal
  property with no `:rank` gets one fitted to the distance to its goal over
  the explored states (a constant, or `c - f` of a measure of the value or a
  var). What is found goes through the normal induction or ranking laws and
  the kernel, and the summary's `:synthesized` gives it in the form to paste.
  `:by` also takes a map of steps to predicates, the shape the search returns.

### Running and recording

- `writ.run/run` follows a behaviour spec's graph, calls each step, reads
  its outcome as the check does and takes that edge. Nested specs, loops and
  `all`/`any`/`join` are covered. Resources are bound to `writ.run/*resources*`.
  `record-runs` appends runs to an EDN file. A spec's `recorded` form holds
  those runs, or hand-written ones, to the graph and its temporal
  patterns. (#90)
- A recorded run's values are checked against the step laws. Values the run
  did not keep, or digested ones, are listed under `:unchecked` and do not
  count as passed. `writ.run` marks a digested trace with `:digested true`,
  and `recorded` no longer feeds hashes to pattern predicates. (#97)
- `recorded` replays each pure step on its recorded input and compares the
  outcome and value. Steps with effects or that read `writ.run/*resources*`
  are reported as not checked, with the reason. It also checks that values
  flow along edges unchanged, applies the `:out` shape laws to recorded
  values, and replays mapped and state steps through the fns that do them. (#99)
- `writ.trace` is one EDN trace format (meta, vars, states, loop) with a
  validator, a reader and a one-line printer. Runs, failing laws, broken
  patterns and `leads-to` lassos all use it, and `recorded` still reads the
  old `{:run :trace}` map. Fixes a crash on a recorded run cut short after
  breaking a pattern. (#100)

### Proof bundles

- `bundle/verify` rebuilds the target's generated laws and holds each
  termination, `ensures`, totality, graph and loop law to what the check
  gives. A law's proof filed under another law's name no longer replays. The
  bundle schema moved to 2. (#87)
- `verify` requires the spec namespace and rebuilds every law the check
  runs through `writ.spec.check/law-statements`. It also compares statuses,
  runtime evidence, assumptions, dependencies and the prover arguments a
  proof replays with, and holds sources to the classpath. `verify` runs
  project code, as a check does. The schema is now 3. (#93)
- A nested step's spec is resolved only from its target's `<target>-spec`
  namespace, so the result no longer depends on what the process loaded
  first. A spec that fails to load reports its load error instead of "no
  spec". (#94)
- `verify` rechecks each assumption the way `check` does and refuses a
  forged held status with `:assumption-failed`. Bundles carry the bundles of
  nested specs (`:nested`), which `verify` checks recursively. Every
  assumption is listed under `:trusted` with the laws that rest on it. The
  schema is now 4. (#95)
- A bundle names kernel-checked totality laws in the kernel reference
  (`:required`), and `verify` fails them without the evidence file. (#66)
- `f:loop-decreases:N` laws are checked on `verify` for what the loop gives,
  not only by name. (#84)

### Lean kernel checks

- `{:require :kernel}` on a spec, a law or a check asks that writ's kernel
  check the law, and runs the kernel for it. A law's `:evidence` is now a set of
  `:test`, `:writ-proof` and `:kernel`, where it was `:test` or `:proof`. (#228)
- A fn whose running definition is not the last top-level one of its name in its
  file (a `defn` inside a `when`, one after an `in-ns`, a file edited since it
  was loaded) is no longer modelled or unfolded from that one. (#226)
- `writ.kernel` is a Lean 4 kernel ported to Jolt from Ansatz's Java kernel
  (attribution in `NOTICE`). It admits Lean's Init subset from an empty
  environment and refuses corrupted declarations. It requires nothing from
  `writ.prove` or `writ.solve`. (#61)
- `(writ.spec/check ns {:kernel true})` sends each proved law to the kernel
  as a theorem. A law over Nat, Int, Bool, String, Keyword, lists, tuples,
  optionals, records or non-recursive data is marked `:kernel-checked` when
  the kernel admits it with no axiom beyond `propext`, `Quot.sound` and
  `Classical.choice`. Otherwise it gets `:not-checked` with a reason. The
  option is off by default because it is slow. `jolt -M:bench --kernel DIR`
  prints the same per spec, and bundles carry the kernel declarations. (#62)
- The kernel route matches `throws?` by the var it resolves to, so a target
  fn named `throws?` is no longer rewritten. A read error in a target's
  source is an `:error` naming the file and line, where it used to drop
  every `defn` after it. (#63)
- Laws over map parameters get map lemmas, so `get`, `assoc`, `contains?`,
  `get-in`, `assoc-in` and `update-in` on a literal path are no longer
  stuck. (#64)
- When the kernel checks a totality law, the fn counts as proved total and
  `{:require :total}` is met. Without the kernel nothing changes. (#66)
- Step laws that read a value with `(nth r 1)`, `(first r)` or `[o v]` are
  kernel-checked. The ticket demo's step laws all check. (#72)
- The model has one node per arity, so a short arity that fills in defaults
  for a long one is an ordinary call. Records are their own value and never
  equal to a plain map. A closed multimethod is modelled as the fn
  `writ.multi` expands it to. (#75)
- Laws that call a recursive fn with a literal, such as
  `(= (tot nil acc) acc)`, no longer fail with a type mismatch. (#70)
- `empty?` answers for every string and an `if` on `(seq x)` is read as one
  on `(empty? x)`, so signup and onboarding laws kernel-check. Inside `and`,
  `or`, `when` and `cond` tests, `(seq s)` over a `String` no longer fails
  with "Proof incomplete". (#80, #86)
- The model's op lemmas are made once per session instead of inside each
  check's first law, which had made laws such as `add-commutes` time out on
  CI. (#88)
- A bound on a count, `(< (count v) K)`, costs the same at any K. Definitions
  had opaque reducibility hints, so the kernel evaluated a law's body instead
  of unfolding the law, peeling K one step at a time. A structural fn that
  matches another argument before its recursive one gets split equations
  instead of one stating its brecOn encoding. (#165)

### Spec forms and checks

- `lawful` and `inverse` state a family of laws in one line, `fails` declares
  a fn's failure modes and the inputs that cause each, `rejects` names wrong
  implementations the laws must tell apart (checked before the code
  exists), and `brand` gives nominal types the static check keeps apart. (#56)
- A graph's steps are the anns of its fns, `(ann close [Open -> Closed])`,
  with `(Or A B)` for several targets. The old `:states`/`:edges` form is
  refused and `bin/migrate_graph.clj` converts it. `forall` binder types come
  from the anns, `(spec)` defaults its target to the namespace minus
  `-spec`, and the signatures of pure `clojure.string` and `Math` fns need no
  `assume`. (#56)
- Literal types: a keyword, string, number or boolean is a type. writ
  reports constructors a fn returns that no `fails`, law or ann mentions,
  and case arms no ann lets in. (#57)
- Effect sets are inferred for shell fns (io, state, time, random) and
  pinned in the spec. Effect fns get fakes, laws over the recorded effect
  log and fault injection. Recorded real calls are checked against anns,
  contracts and `fails`, and effects can be written as values with a pure
  request builder and reply handler. (#57)
- Each signed fn gets a totality law `f:total`, run on generated inputs and
  proved by symbolic evaluation with every throw noted. `{:require :total}`
  asks for it to be proved. This changes results for existing specs: a fn
  that throws on an input its ann admits now fails the check. It found a
  real bug in the `parcel` demo's `pay`. (#58)
- Multi-arity fns (as `f%n`, one per arity), fields-only `defrecord`, closed
  `defmulti` on literal dispatch values and `declare`d mutual recursion are
  read as forms writ already checks. A data type with a list-of-itself field
  no longer generates 25k-node trees. (#59)
- Calls of a generic fn (`{:writ/forall [a]}`) are type-checked. At each call
  the type variables are instantiated from the argument types, and two
  unrelated types are reported. Matching is shared in `writ.pattern`.
  `org.clojure/core.logic` is dropped from `deps.edn` because nothing used
  it. (#60)
- A loop-spec measure outside the linear fragment, or one named by
  `decreases-via`, is proved as the law `f:loop-decreases:1`. Termination
  laws run before the target, and when one fails the fn's other laws are
  skipped. A loop binding that shadowed a param bounded by `:requires` no
  longer lets a loop that never stops be certified. (#82)
- `writ.loop` certifies a loop whose body branches through `if`, `cond`,
  `case`, `let` and `do` to several tail `recur`s and exits, with one law per
  `recur` and path. (#84)
- Laws can name a target's private vars. Before, laws over private fns were
  qualified wrong and came out vacuous or threw. (#73)

### Fixes

- Checks no longer leak state into each other: gensym'd parameter names in
  reports, proof evidence order and the kernel route's environment varied
  with the order of checks in one process. Each kernel check now runs from
  Init in its own session. (#85)

## v0.1.17 - 2026-12-07

- Termination measures are inferred first. Structural descent runs, then for
  integer params writ reads candidate measures off the fn's own `if` guards
  (`(< i n)` gives `(- n i)`) and keeps one only if it certifies at every
  self-call. `ann :decreases` is for measures no guard names. (#54)
- Nonlinear and collection measures such as `(count xs)` or `(* n n)` become
  proof-required `f:decreases:N` laws. `decreases-via` only supplies hints,
  and a `hint` on a generated law name takes precedence. These laws cannot
  be downgraded to tested. (#54)
- `loop-spec` certifies a loop's entry, preservation, termination, Nat
  preservation and exit with replayable bundles. `:invariant` (default
  `true`) and `:decreases` (read off the guard) are optional. A signed fn's
  tail loop whose guard gives a measure needs nothing. (#54)
- `recommends` adds execution-triggered diagnostics for spec helpers. (#54)
- `{:profile true}` profiles quantifier instantiation and warns about
  matching loops. Explicit triggers were dropped. (#54)

## v0.1.16 - 2026-11-25

- Fixes `check-defn` on Jolt 0.8.30. `destructure-temp?` only matched the
  older `temp__5__auto` name, so an `and`, `or` or `if-let` inside a checked
  `defn` was rejected as an affine binder used twice. (#53)
- The BFS walks in `spec.clj` (`reachable`, `literals`, `reachable-from`) use
  `clojure.lang.PersistentQueue` instead of copying the work list on every
  step. Visit order and results are unchanged. (#53)

## v0.1.15 - 2026-11-19

- Fixes the let in `check-defn`'s rest-parameter check, which was left open
  so the parameter-name check read as part of its body. Results do not
  change. (#51)

## v0.1.14 - 2026-11-05

- `doseq` is lowered to the first/next walk it means, so the termination
  check no longer depends on the macro's expansion. Jolt 0.8.24 walks a
  chunked seq by block, and every `doseq` failed the check on it. (#50)
- `dotimes` is accepted as a count up to a Nat bound. It was always
  rejected before. A `let` copy of a Nat counts as a Nat. (#50)
- Errors no longer name macro binders such as `s__431` and `G__5`. (#50)

## v0.1.13 - 2026-10-26

- Lemma-reuse quarantine diagnostics are exposed, and one index is reused
  across a suggestion run. (#48)
- The bench compares ranked lemma reuse at equal workload and budget on
  tuning and held-out corpora. (#48)
- The trusted base is documented in `docs/trusted-base.md` and hash-pinned
  in `docs/trusted-base.edn`, with a test-runner gate. (#48)
- Shared proof bundles were measured and rejected (size grew 132%), so
  bundles stay on schema 1. Results are in `bench/bundle-baseline.edn`. (#48)

## v0.1.12 - 2026-10-26

- Adequacy evaluation on recursive targets no longer grows exponentially.
  Ordinary stand-ins and baselines use the uninstrumented originals, and
  mutants keep their probes. (#47)
- Law and contract qualification keeps local lexical binders, including
  vector and map destructuring, namespaced options, aliases, nested
  patterns and `:or` defaults. (#47)
- The CDCL union-find uses union by rank and path compression. A
  3,200-variable chain benchmark went from about 1,585 ms to 48 ms. (#47)

## v0.1.11 - 2026-10-25

- Every cached law proof and function-contract trace is replayed before it
  is accepted. (#46)
- Standalone proof bundles verify laws, contracts, aliases and dependencies
  without loading project code or running search. (#46)
- Direct and transitive assumptions are tracked per law through reports,
  records, attestation and bundles. (#46)
- Proof suggestions retrieve lemmas by a normalized, assumption-aware match,
  and fall back to full search. (#46)
- Fixes duplicate target-set construction, canonical `Cons`, UTF-16 and
  numeric identity, alias handling and schema validation. (#46)

## v0.1.10 - 2026-10-08

- A graph witness that does not hold for its step is reported. Before, it
  was dropped, and the report only said no generated value takes the step.
  The report now says the given witness is not one, and says so when its
  value count does not match the variables. (#45)

## v0.1.9 - 2026-10-08

- A law's search is bounded by steps, not time. The prover config has
  `:law-steps` (500,000) in place of `:law-ms`, and the rewriter, both
  solvers and symbolic evaluation spend from it, so whether a law proves no
  longer depends on the machine's speed. Each attempt reports its steps. (#43)
- The 20 second cap on an unproved law's extra trials is gone. They stop at
  900 trials or the coverage check. (#43)
- The length left by `rest` of a vector of unknown length is named once, so
  taking the rest of a rest no longer doubles the term. Sixteen chained
  rests took about a second and forty never finished. (#44)

## v0.1.8 - 2026-10-08

- Symbolic evaluation stops recursing down a vector or map of unknown
  length, as it already did for opaque values. A spec that took 6 to 37
  minutes (and ran CI out of memory) now takes under a second. (#42)

## v0.1.7 - 2026-10-07

- A data field typed by a refinement is read as its base type in the
  prover, as the type checker already did. Laws over such data, and
  induction over a vector of it, close again. (#41)

## v0.1.6 - 2026-10-07

- Fixes proof regressions in order and select specs. `(nth xs i)` of a
  `(List T)` is typed as a `T` again when the facts put `i` inside `xs`.
  The destructor guard only looks at argument places the recursion moves, and
  a constructor literal opens only when the other arguments are variables or
  literals. (#40)

## v0.1.5 - 2026-10-07

- Fixes two proof regressions. A recursive call whose guards the facts
  already decide down to a non-recursive branch opens again, and a case's
  scrutinee, map literals and `recur` arguments count as reads, so induction
  over a loop no longer unrolls until the fuel runs out. (#39)

## v0.1.4 - 2026-10-06

- The prover proves a law's invariant lemmas and the laws that rest on
  them, such as `simplify` being idempotent. A recursive definition opens on
  a constructor literal but not on a part read off another value, and a test
  of one tag is split on alone. (#38)
- Clausification is no longer quadratic. Prover time over the demo corpus
  went from 60.4 s to 41.0 s and over the trials corpus from 44.7 s to
  21.0 s. (#38)
- `bench` and `tune` check specs `--jobs N` at a time, one per processor by
  default. (#38)
- The skill guide has a section on laws that need an invariant. (#38)

## v0.1.3 - 2026-10-05

- A spec whose target is not written yet is checked alone: its types are
  drawn, its examples fit their signatures and `:requires`, and each law
  runs at the examples. (merge of spec-first-and-components)
- `(spec x {:uses [y-spec]})` takes y's target as a component. A failing y
  fails x, y's fns are typed and held to their `:requires` where x's code
  calls them, and y's types may be named in x. A component's fns are sealed
  in proofs, which cite its proved laws. A used spec's data types reach the
  target's check.
- `f:keeps-requires`: a signed fn that calls a component fn with a
  `:requires` never throws, with the broken `:requires` among the ways to
  throw.
- The prover reads `count` and `nth` through `map`, `mapv`, `map-indexed`,
  `range` and `repeat`, merges, `merge-with`, `zipmap` and keyed folds,
  filtered maps and `(into {} (filter f m))`. A fold whose step the prover
  cannot read becomes an unknown fn of what it closes over. Laws over tagged
  data prove with more shapes (constructor field types, `first` or `second`
  in a case clause, a law run at an example through the value its call
  builds).
- Laws are run where the order of tied items decides a fn's result, found by
  turning the sorts' ties around. A tie-break no law pins is reported as a
  gap. Draws take scalars from the values beside them, and a record's
  keyword fields from what the code compares them with.
- The report names the and/or operands no law saw decide alone, tests no law
  took both ways, and laws whose hypothesis held on fewer than 50 trials.
  Laws only tested are no longer called unproved when the spec asks for no
  proof.
- A graph step's laws, its refusal among them, are under its fn's
  `:requires`. `{:build f}` may name a fn of another namespace, and
  `:tested {[state f] "why"}` lets one step off proof.
- Two data types may share a constructor's name when they give it different
  fields. Imported refinements are called by their spec, and the prover
  reads used specs.
- A law's whole search is bounded at 30 seconds (`:law-ms`), after which the
  law is left to its tests with "the search ran out of time".
- Documentation covers how case clauses read a data value's fields, what
  the prover reads of tagged data, and how a law reaches an example. The
  skill guide grew by about 150 lines.

## v0.1.2 - 2026-10-04

- Proofs run several times faster with the same results. The certificate
  checker numbers literals once and propagates units through only the
  clauses of each falsified literal (101 pong certificates went from 98 s
  to 3.6 s), and the CDCL search and the prover's control flow were
  tightened. Cold example runs: `pong` 700 s to 111 s, `life` 344 s to 40 s,
  `shortener` 1399 s to 427 s, `fetch` 74 s to 14 s. (#37)

## v0.1.1 - 2026-10-03

- Same code as v0.1.0.

## v0.1.0 - 2026-10-03

First release. writ checks plain Clojure on Jolt against a spec kept in its
own namespace, so the code never mentions writ.

- Static rules after Bend: pure code only, host interop such as
  `System/getenv` rejected, recursion that provably terminates (including
  index loops that count up to a bound), definitions in order, and types
  that fit.
- Specs are written with `ann` signatures (with `:requires` and `:ensures`),
  `law`s, `refine`, records, `Index`, `assume`, `throws?` and fn-typed
  `forall`s. A law is run with test.check on inputs generated from the
  spec's types. writ also rejects laws any implementation would satisfy and
  reports fns the laws do not pin down. `(spec target)` defines a
  `writ-check` `deftest` in the spec namespace.
- Laws are proved from the code by rewriting and induction, or by symbolic
  evaluation handed to `writ.solve`, a CDCL solver for linear arithmetic
  with certificates a small independent checker replays. The report says
  which laws are proved and which only tested, and `{:require :proved}`
  fails on anything unproved. A proof namespace (`proof-of`, `lemma`,
  `hint`) holds what the prover needs, and proofs are cached per source.
- State graphs, `machine` and `flow` forms with guarded edges, `:actors`
  and `:by` roles, `:changes` frames, `invariant`, seeded `:runs` and
  `:witnesses`. `calls` with `:through` and `:not` states how an effect
  shell is wired to its pure core.
- `plan`, `spec/elicit` (the decisions a spec's types leave open),
  `(question ...)`, `spec/obligations`, `check :record` and `spec/attest`,
  which names every way a spec got weaker.
- `writ.bench` and `bin/bench` measure the prover over the demo corpus, with
  `--save`, `--baseline` and `--tune`.
