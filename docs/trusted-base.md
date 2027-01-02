# What you have to trust

A Writ proof is only as trustworthy as the semantics and checkers that give it
meaning. This page names that boundary. `docs/trusted-base.edn` pins the
corresponding source files by SHA-256, and `writ.trusted-base-test` fails when a
listed file changes without a deliberate manifest update.

The hashes make trusted-code changes visible. They do not prove that the code is
sound, and they are not evidence that a law holds.

Which files are pinned is not a list kept by hand. The trusted base is every
`writ.*` namespace that writ's entry points (`:roots` in the manifest:
`writ.core` and `writ.spec`) load, following each `:require` and each
`requiring-resolve` of a quoted name, and stopping only at a namespace listed
under `:outside` with the reason it is not trusted: a proof or certificate
producer whose output is checked, the meta layer the kernel checks, a budget
that only stops a search, or the randomness behind tested evidence. The test
fails unless the pinned sources are exactly that set, and unless every
resource a pinned source names by path (the kernel's Init export) is pinned
too. So an entry lost in a merge, a trusted file that starts requiring a new
namespace, an `:outside` entry nothing trusted requires any more, and a pin
nothing loads all fail, and each needs a decision recorded in the manifest.

## Semantic and replay code

The manifest covers these parts of an end-to-end code claim:

- **Source and specification semantics:** lowering, static purity and
  termination rules, measure translation, loop obligation construction and
  replay in `writ.loop`, types and data, quantities, annotations, matching and
  the one-way pattern matcher `writ.pattern` it shares with the rewriter, and
  the specification/proposition forms and check-time helper instrumentation in
  `writ.spec`, and `writ.proposition`. The laws a family, an `inverse` or a
  `fails` stands for are built in `writ.family`, and the brand rule of the
  static check is `writ.brand`.
  `writ.spec.instrument/wrap!` and `unwrap!` run one at a time, so two
  checks that wrap one var at once cannot take each other's wrapper for the
  original fn and leave it installed after both have finished.
  Deferred recursive-call collection and proposition rendering live in
  `writ.termination`; generated termination laws use the ordinary checked proof
  and replay path.
  Explicit termination and loop proof search are untrusted;
  their solver certificates must replay against the regenerated obligations.
  A multi-arity fn is read by `writ.arity` as a defn per arity, `f%n`, with
  each call sent to the arity its argument count names; every rule and proof
  about the fn is about those defns, so that reading is trusted too.
  A fields-only defrecord is read by `writ.record` as its constructors
  `->R` and `map->R` for the static rules; the prover is not given them.
  The kernel route models them over a record of R's class: `CljM.V.vrec`,
  a constructor appended last to the model's value type in
  `writ.lean.clj-model` (its tag the class, its entries the fields first),
  which an op answers no claim on unless it names it, and `->R` and
  `map->R` modelled from the defrecord in `writ.lean.clj-model.sources`
  (`record-defns`), as Jolt's `map->R` builds one, unequal to any map.
  A closed multimethod is read by `writ.multi` as one defn dispatching
  with `case`, by the static rules, the prover and the kernel route; that
  rests on dispatch values being literals, for which `isa?` is `=`. The
  kernel route takes it only while its methods are the ones its source
  defines.
  Fns that call each other through a `declare` are checked for
  termination as a group in `writ.check` (`check-groups!`): one parameter
  per member, never growing on a call within the group, shrinking on every
  cycle. The prover marks each member recursive (`writ.prove.translate`),
  and the rewriter takes an integer-valued call of a definition from its
  body, with the calls it is already reading taken to be integers
  (`writ.prove.rewrite.known`).
  A self-reference, or a reference to a member of the group, is an
  unqualified name. Every way into the checker reads a name qualified with
  the defn's own ns, or an alias of it, unqualified first
  (`writ.check/normalize-names`): a book against its ns form, or the ns it
  is checked in when it has none, and `w/defn` and `check-standalone`
  against the ns they are expanded or called in (`current-ns-names`). So a
  qualified name is another namespace's, and the group's call graph
  (`writ.book/recursive-groups`) reads it so too. The checker once read
  `bank/burn-coins` in a fn named `burn-coins` as the fn itself, and so
  refused the call as an unmarked recursion or an escaping self-reference
  (writ-c7d.143). Reading a qualified name as foreign without that
  normalization let `(w/defn f [x] (my.ns/f x))` through unmarked. `var` is
  a special form, so the ordering rule no longer reads its head as an
  unknown name; the name `(var x)` takes is checked as before.
- **Behaviour specs:** `writ.spec.behaviour` parses a behaviour spec, runs
  its graph's static checks (binding, targets, soundness, nesting, and,
  before the code exists, `spec-errors`), and makes the laws the graph
  stands for: per step, per edge, `#cases`, `#route` and `#same`, each
  over the paths from `:in` that reach the step, or over walked runs.
  `writ.spec.returns` reads a fn's return paths from its lowered source,
  which is how a step's outcomes and the routing code are both read, and
  decides whether a loop's states bound it (`loop-bound`), a termination
  argument the static check accepts in place of descent or a measure.
  A closed form past 1024 nodes is read as `opaque`, and a path that holds
  one, or that stops following a loop whose later rounds may call a step, is
  `:unread`: the step call it may hide is no transition, so
  `writ.spec.routing` leaves the path open, for a driver and for steps that
  call each other alike. `loop-bound` only refuses more for either limit.
  `writ.spec.routing` turns those paths into the code's transitions and
  judges them against the graph. They are trusted because their verdicts
  are not tested afterwards: a route judged the graph's statically gets no
  law, an outcome read from the code gets none of its own, and a step law
  composed over the wrong paths would check something other than what the
  graph says.
  A spec's `vars` (the atoms, refs and volatiles its steps share) are read
  by `writ.spec.behaviour-vars`: what each step reads and updates of them,
  the frames and relations over them, and the refusal of steps at once
  that interfere through them; a verdict there that passed a fork it
  should refuse would let a law over one interleaving stand for all.
  `writ.spec.vars` sets the vars for a law's run and gives the static
  check the code with each op on a declared var read as the value it
  computes (`purified`); `writ.spec.behaviour-explain` words a step law's
  failure, and `writ.spec.recorded-vars` replays a recorded step with
  the vars it was entered with.
  `writ.spec.recorded-vars` holds what a replayed step leaves in the vars
  to what the run recorded, and `writ.trace` reads a recorded run
  (`problems`, `as-run`) before `writ.spec.recorded` holds it to the spec;
  both were missing from the manifest though `recorded` was pinned.
  An agent may be a var too (writ-c7d.10). Its state is its value and the
  actions sent to it that have not run, `{:value x :pending [[action arg ..]
  ..]}`. A send appends to the queue and runs nothing (`vars/with-held-sends`,
  and `clj_model/state`'s `tr-send` in the kernel's model); the agent running
  the head action is an environment move (`vars/run-next!`, the walks of
  `writ.spec.behaviour-run`, `env-run/choose`, and
  `behaviour-induction/agent-transitions`), its own sends held after the
  rest, which is how Clojure runs them: one at a time, in the order sent,
  after the sending action ends. `behaviour-vars/agent-use-errors` and
  `clj_model/state`'s `law-agent-problem` refuse a step that reads an agent
  twice or after it sends to it, so a step is one atomic move over each agent
  (a reduction: the agent's actions between its reads would otherwise be
  missed); a missed refusal there, or an agent move left out of the search
  or the obligations, would let an invariant pass that a run breaks.
  `behaviour/reach-of` gives no composed laws past a step that touches an
  agent, since its actions may run between the steps.
  A walked run keeps the vars each step was entered with and left
  (`behaviour-run/*vars*`), which `visits-meet?` passes to a law over them;
  and a step that calls the next in its own code hands on the vars it was
  entered with, so its laws and those after it over the vars are composed
  only where its own code updates none (`behaviour-vars/own-updates`). A
  missed update there would compose a law over vars the run does not have.
  `behaviour-run/step-fn` fails by name on a step the target defines no fn
  for (it dereffed nil, and the run said only that nil is no Future); it
  changes no step that runs.
  `nondet/member?` says whether a run's or a recorded event's parameter is
  drawn from its set by the set's form (an interval's bounds, a cross's
  positions, a powerset's base, a set of maps' domain and range), where
  `env-run`'s check walked the set's items: 2000 in the maps from 0..3 into
  0..MAX_UINT never came. A wrong answer there would let a run take, or
  refuse, an event whose parameters the spec's `on` does not draw.
  A law that some run takes an event (`behaviour-run/env-takes?`) samples its
  runs with `env-run/*witness-draws*` on: where quint's pick from a set too
  large to retry leaves the event not enabled, `env-run`'s `draw` also tries
  `nondet/candidates` of the set at the state (the set's bounds, 0, 1, -1, the
  state's integers and those either side, and the values inside the state),
  each kept only where `member?` says the set holds it. A bid from
  0..MAX_UINT of at most 21 was never drawn. A candidate that is no member
  would make a run the spec does not have the witness of an event no run
  takes.
  `returns/unscheduled` keeps the deref of a var holding state: reading it
  away (as for a future) made a law compare the atom, not its value.
  A spec's environment is read by `writ.spec.env-graph` (the events at each
  step and where each leads, which `writ.spec.event-basis` takes as the
  routing), run by `writ.spec.env-run` (which events are enabled at a step,
  and every value a parameter is drawn from, through `writ.spec.nondet`'s
  `items`), and turned into transitions by `writ.spec.behaviour-env`
  (`transitions`, `transition-form`, `resolved-sets`), which
  `writ.spec.behaviour-induction` states obligations over. A transition or a
  drawn value missed there would let an invariant pass that a run breaks, as
  a successor missed by `writ.spec.state-search` would, so all four are
  pinned. `nondet`'s random choice of one run only picks which runs are
  sampled.
  `env-run/groups` carries the spec's `model-check` :max-values (default
  `env-run/max-values`, quint's 100) and `every-value` takes each item of a
  parameter's set up to it, else the search is open; ics23's trees draw each
  valuing of up to four leaves, 6561 maps (writ-c7d.144). `model-check`'s
  :max-heartbeats gives its search (`model-search/explore`, through
  `state-search/search`) a budget of its own, and a search cut by it says to
  raise that option, not the check's `:search`, which never reached it. A set
  taken only in part would leave states unexplored, which the search reports
  as open, never as a proof.
  A parameter an event draws from Int or Nat is one more input of its
  obligation: `transition-form` leaves it free, `p__k`, and
  `behaviour-induction/transition-body` binds it in the law's `forall` with
  `behaviour-env/unbounded-binders`, so the law ranges over every integer (or
  natural) as it does over the state (writ-c7d.142; the obligation was left
  unstated before). A parameter left free and unbound, or bound to a smaller
  type than its set, would make an obligation weaker than the transition. The
  model checker's obligations over a domain bind no parameter, so
  `model-check/unstated` still refuses such an event there.
  A parameter drawn from an interval, `(interval lo hi)` past 4096 items or a
  `:with` fn of the state whose body is an interval, is bound the same way, as
  an Int, and `transition-form` (opts `:intervals`) says what follows only of
  the values with `(<= lo p hi)`, the fn's arguments let-bound to the state
  and the parameters drawn before (writ-c7d.139). `resolved-sets` writes the
  interval's head as `writ.spec.nondet/interval` only where the spec's name
  for it resolves there (or is the bare `interval` a `:with` binds), so a fn of
  another name is never read as an interval. It wrote a constant interval out
  item by item, which for 0..2^256-1 never ended; past 4096 items it now keeps
  the interval, and in an inductive invariant's obligations past 16
  (`obligation-literal-items`): ERC20's amounts from 0 to 100 made every
  obligation 101 cases, and the prover spent seven minutes on them
  (writ-c7d.140). The model checker's obligations still write such a set out. A bound read wrongly, or a hypothesis weaker than the set,
  would let an obligation leave out values the event draws.
  A behaviour spec's `invariant` is proved by `writ.spec.behaviour-induction`:
  it reads the graph's transitions off the hops the step laws use and states
  an obligation law for each, and for the first state, from the vars'
  initial values in the target's source. A transition it missed, or an
  obligation weaker than the one the transition needs, would let an
  invariant pass that a run breaks, so it is trusted. It needs six helpers of
  `writ.spec.behaviour` public (`outcome-hop`, `join-hops`, `carrier`,
  `run-hops`, `inner-shape`, `apply-pred`), unchanged otherwise. Its
  verdict rests on the routing laws and on
  `writ.spec.behaviour-vars/outside-updates`, which reads what the driver
  does to the vars outside the steps; a route or an update it missed would
  let the induction claim a transition system the code does not have.
  `outside-updates` reads the routing's fn when the spec names no `:entry`
  but writ finds a driver by its name; before, it read nothing then.
  An event's `:with` set that names a constant def is written into each
  obligation as the quoted literal of its items (`behaviour-env/resolved-sets`),
  and one built by a plain collection fn of the state (`keys`, `disj`, `map`,
  `filter` and the rest, `behaviour-env/items-form`) is read as that call,
  so the obligation is over exactly the items the event draws. An obligation
  states its carrier through `writ.spec.prove/erase-law`, which keeps a choice
  of literals (`static/erase-keeping-choices`) where it erased it to `Any`
  before, and the carrier's shape test reads an alias refinement with no
  predicate of its own as its base (`interface/shape-test`), as the conform
  check does; either narrows what the law is over only to values the spec's
  types already admit. A refinement `(refine T [x base] pred)` with no
  builder is read the same way as its base's shape test and then
  `(let [x v] pred)`, which is what `conforms?` checks of it, so the prover
  reads a landing in T where it gave up on `conforms-in?` (writ-c7d.36).
  A `(Vec Any)`, `(Set Any)`, `(List Any)` or `(Map Any Any)` shape tested
  its kind and then `nil` in place of its items' test (`interface/every-test`),
  so every obligation landing in such a shape was false and an inductive
  invariant was reported not inductive; the items' test is now `true`
  (writ-c7d.15). A law no trial met the hypothesis of was given the brief
  solver budget of a law a trial refuted (`spec.prove/law-opts`
  `:sym-budget`); it now gets the full budget, and still stands only with
  the solver's witness of its hypothesis.
  For a spec with `on` events and nothing in the target routing its steps,
  `writ.spec.event-basis` (pinned) gives the basis in place of the cap a
  spec with no `:entry` gets: the graph is the routing, and the verdict is
  about the spec's model of an environment-driven system. It holds the
  verdict back when a fn step has no step law among the results, when a
  fn of the target calls a step (`writ.spec.calls/call-graph`), when an
  event's forms or the target fns they call do an effect
  (`writ.spec.effects/effects-of`), or when the spec has vars. A driver it
  missed, or an effect it did not see, would let the proof claim a system
  the code is not; a step law it passed over would let a step give an
  outcome the graph lacks.
  `effects-of` read every symbol in a fn's body as a call, so a local
  named as an effect fn, `(fn [s {:keys [pr]}] ..)` or `(let [send ..])`,
  was read as clojure.core's `pr` or `send`, and a quoted form as code: an
  event over a parameter named `pr` held a proof back for an `:io` it does
  not do. It now reads the free symbols of the body (`effects/free-syms`:
  fn, let, loop, the if-let family, for, doseq and letfn bind their names,
  destructured ones too, and quote reads nothing). A map pattern's `:or`
  defaults are read as exprs, under the names bound before the pattern,
  since a default runs when its key is missing. A binding form it does
  not know is read as before, every symbol a call, which can only see an
  effect that is not there (writ-c7d.15).
  `env-run/eval-in` compiled an event's guard, effect and `:with` set once
  per process, so a check after the target or spec namespace was reloaded
  drew from the set an earlier check computed, and ran fns bound to the old
  vars. Within a check it now compiles them once per check
  (`check-scope/cache`), from the namespaces as they are loaded then.
  `env-run/set-of` took a `:with` naming a fn, `{p ns/f}`, for a set of the
  state and called it with the value and the parameters, which a fn of the
  value alone refused with an arity error mid-search; it now refuses the
  name when the spec is read (`behaviour-env/set-errors`), as it does any
  other value that is no set.
  `Int` and `Nat` were checked with `int?` and `nat-int?`
  (`prop/named-conformer`), which are false of a bignum, though the prover
  (`integer?`) and the kernel read them as unbounded: a run that reached
  quint's coin.qnt MAX_UINT, 2^256 - 1, failed an `ann` check, and an
  invariant over it was reported violated. They are now `integer?` and a
  non-negative one; `interface/literal-shape` reads a bignum literal as
  `Int` too.
  Both read only the target: a fn in another namespace calling the steps
  in an order of its own, or changing a declared var between them, was
  not seen. `writ.spec.step-callers` (pinned) reads the rest of the
  project for it, and `routing-basis` holds the verdict back for every
  routing (an `:entry`, a driver found by name, or none) when a fn outside
  the target, not reached from the spec's driver, names a step or uses a
  declared var other than by deref; when, where a driver routes the graph,
  a fn of the target that neither the driver nor the steps reach calls a
  step (a second driver); when a form that names the target
  resolves a name at run time from anything but a quoted symbol; or when
  a file naming the target cannot be read. It reads the deps.edn `:paths`
  and the target's own source root, never loading a file, and leaves out
  writ's own source root (`writ.run`, the sanctioned executor), the
  writ.spec forms (`spec`, `graph`, `on`, the laws) of a namespace that
  defines a spec with them (its other code is read), and test namespaces
  outside the `:paths` (under `:paths`, one named like a test is read). A caller it missed would let the proof
  claim a routing the code does not keep to; a file it reads only when its
  text names the target's namespace (its last segment), so a name built
  from pieces by code that never names it is outside what it can see.
  The verdicts of the induction, the model
  check's certificate and a rank now take a law the kernel checked as
  proved though writ only tested it (its `:status` is unchanged), since
  the kernel's theorem is the law itself.
  `writ.lean.reachable` holds the Lean library (Veil's `reachable` and its
  soundness theorems) and builds each invariant's system, Quint's `Step`
  with a constructor per transition and `holds%`, whose theorem is held to
  that statement exactly and to the three standard axioms; a system with a
  transition the graph lacks, or a statement weaker than `holds%`, would
  make the kernel's check say less than the report claims.
  A system's declarations, and a library's, go into the session as one
  build (`eval-forms!` there and in `writ.lean.clj-model`, through
  `writ.lean.core/atomically`): when one fails none is kept, so a theorem
  is never checked against a system left half built by an earlier attempt.
  The namespace `eval-forms!` evaluates them in is made and set up once
  (`writ.lean.state/prepared-ns`): a thread that asks for it while another
  is still setting it up waits, rather than evaluating forms where its
  aliases do not yet resolve.
  The session the kernel checks laws in (`writ.lean.clj-model.laws/
  ensure-session!`) is built the same way: the model, its codecs and the
  lemma library go in together or not at all, so a failed install is never
  taken for a ready session.
  A spec that declares `model-check` proves its invariants by
  `writ.spec.model-check` instead. For the model check the search
  (`writ.spec.model-search` over `writ.spec.state-search`) is untrusted,
  like proof search: it only proposes R, the states it reached per
  position. (`writ.spec.model-search` is pinned all the same, as the
  liveness search runs its moves; see below.) It tells states apart by `state-key`, which keeps what `=`
  forgets (a vector from a list, 1 from 1.0, a sorted map from a hash map)
  but not the iteration order of an unsorted map or set, the same states
  the certificate's `=` membership test (`writ.spec.model-states`) sees. `writ.spec.state-search` queues the states a state's moves reach first
  in the order of those moves, each by the first move to reach it, so the
  run a goal search reports does not hang on the states' hashes. `writ.spec.state-search` is pinned all the same, as
  `writ.spec.liveness` builds its state graph with it (`state-graph`, with
  `:all-moves?`, its moves per state in turn), and a successor it missed
  would let a broken temporal property pass as tested. A search spends
  heartbeats (`state-search/spend!`: a state explored, a move taken, an
  event guard tried in `writ.spec.env-run/fire`), from a budget a law's
  trials share (`writ.spec.laws/test-law`, the check's `:search`
  option); past it, or past its `:timeout-ms`, the search is `:open` with
  its `:limit`, never `:holds`, and its caller treats it as it treats a
  search past `max-states`. `writ.spec.behaviour-run/env-search` keeps no
  result a budget cut short. `env-run`'s `every-value` sorts the items of
  a set once per call, and `enabled` builds its result eagerly; neither
  changes which events or values it gives, or their order.
  `writ.spec.nondet/one-of` sorts a collection's items once per draw and
  takes its bound from their count, where `pick` sorted them at every
  position tried: the same item at each position, so a sampled run makes
  the same choices. Past a search it could not finish, a law's sampled runs
  (`behaviour-run/sampled-walks`) spend heartbeats too, a move and a guard
  tried each, from a budget of their own the size of the searches'
  (`state-search/spending`, `*walk-budget*`); runs that spend it throw a
  cut-off, so the law is inconclusive, never passed. Each run's seed comes
  from the law's seed, the input and how many runs the law sampled before it
  (`check-scope/with-samples`, bound by `laws/test-law`, by a check, and by
  `adequacy` for each stand-in), so a verdict does not depend on what else the
  process checked, and the seed a law reports replays its runs.
  `behaviour-run`'s compiled predicates and its searches (`pred-fn`,
  `env-search`) are kept in the check's scope, so a later check in the same
  process reads the spec and its code as they are loaded then; `adequacy`
  judges each stand-in in a scope of its own, since a search kept from the
  real fn's runs once answered for a stand-in too. `nondet/rand64`
  computes Squares on 64-bit words with wrapping arithmetic instead of on
  big integers, and `nondet/items` gives numbers already in increasing order
  as they are, without sorting them again: the same draws and the same
  items, so a sampled run makes the same choices. The certificate is
  trusted: it states #104's obligations for the invariant strengthened by
  membership in R (`behaviour-induction/obligation-prop` with
  `:domain-form`, an `every?` over a block of R, or `:vars`, the vars fixed
  at their initial values for the first step's law). R at a position is
  one value, a vector of blocks, held by a var of `writ.spec.model-states`
  (pinned) marked `:writ.lean.clj-model.literal/shared`; the laws name the
  var, and the model defines its value once as a kernel constant,
  `CljM.lit.<sha256>`, that every law reads (`writ.lean.clj-model.literal`,
  pinned: it writes the value's `CljM.V` term directly, which must be the
  term `encode` elaborates to; `clj_model_literal_test` checks the two are
  definitionally equal). A transition's obligation over R is one fn of
  [n i] (`model-states/obligation`): R has n blocks (`count-form`), and the
  obligation holds of each state of block i, read with `(range (count
  block))`. `writ.spec.check` defines it (`define-law-fns!`, the form
  qualified as a law's prop is) as a var of `writ.spec.model-states.ob`
  whose source `writ.lean.clj-model.callees` reads off the var's
  `::callees/source`, so the kernel translates it once, and the law for
  block i is the call `(o n i)` (in a spec with vars, the fn's body at n and
  i, as the kernel reads the vars' state in a law's own body). Each law
  carries the fn as its `:template`. The kernel then builds, in the
  session where it checked the laws (`writ.lean.clj-model.laws/check-laws`,
  `certificate-of`), the theorem `G.mc` (`writ.lean.reachable/certificate!`):
  for every theory, if each obligation Cⱼ of G is discharged by what its
  laws state (Dⱼ → Cⱼ), G's assumptions hold. Dⱼ for a transition's blocks
  is `∀ i < n, P i`, P i the conformance of the template, defined as the
  model `G.chkⱼ`, at n and i, proved from the block laws' own theorems
  (`Writ.MC.forall_lt_succ`, a cast the kernel checks without evaluating the
  law again); for any other law, its theorem's statement. So the kernel now
  checks what Clojure did: that a transition has a law for each block 0 ..
  n-1 (each of which says R has n blocks), and that the laws discharging an
  obligation are its own (`model-check/coverage-problems` only decides
  writ's verdict without the kernel). `G.mc` and `G.holds` go into the
  kernel evidence's export with the laws' theorems. What stays trusted is
  that the template is transition j's obligation and that its laws discharge
  Cⱼ (the hypotheses Dⱼ → Cⱼ, `model-check/kernel-certificates` pairing each
  transition with its laws), the same link as #104's `obligation-prop`; and
  `model-check/kernel-verdict` reads the certificate's result by invariant.
  The kernel evidence records each checked certificate (writ-c7d.95),
  `:certificates [{:invariant :system :theorem :certificate :obligations}]`,
  `:obligations` per obligation of G its parts, `{:laws [..]}` or `{:blocks n
  :laws [..]}` (`model-check/obligation-parts`). `writ.bundle.kernel/verify`
  holds G.holds to holds% of G exactly (`holds-statement`, built as
  `reachable/holds-form` elaborates), and G.mc to `∀ th, H₀ → … → Hₖ →
  G.assumptions th`, one hypothesis per conjunct of G.assumptions' value: the
  conjunct itself when it has no laws, else D → it, D the conjunction of what
  its laws' theorems state, a transition's blocks `∀ i < n, P i` with each `P
  k` definitionally the statement of block k's theorem, n blocks in all; both
  on the standard axioms. `writ.bundle` holds each recorded certificate to one
  a check of the spec makes (`law-statements` gives `:certificates`,
  `model-check/certificate-shapes`), so a certificate of another invariant,
  another spec's system, or other laws is refused, and reports the checked ones
  as `:kernel-certificates`. What G's own declarations (its Theory, Step,
  assumptions) are stays as trusted as the export's models: the bundle does
  not rebuild them. R's var is now named by the sha256 of its value's text
  (`model-states/shared`), not by how many values the process interned
  before it, so a bundle's verify states a model check's laws as its check did
  (before, it refused every model check bundle as `:law-mismatch`).
  An action property's certificate (writ-c7d.96) is built the same way:
  `action-model/kernel-certificates` gives check-laws each property's
  transitions and their laws, and `writ.lean.action/certificate!` builds
  G.mc over its system's obligations, K_i then O_i, each by transition i's
  laws (`reachable/obligations-certificate-form`, the invariant's form over a
  given list of obligations, and `certificate-theorem!`). Coverage of R's
  blocks is then the kernel's; `coverage-problems` decides writ's verdict
  without it, and where a law the certificate needs is not kernel-checked the
  verdict falls back to `action-proof/kernel-system`, the composition alone,
  as before. The evidence records it as `{:property ..}` and
  `writ.bundle.kernel` holds G.always to `always-form` (`always-statement`).
  `liveness-rank/results-with` passes the kernel's certificates to
  `action-model` in its ctx.
  A block law's witness (writ-c7d.149), that a successor is one of R's states
  at the [block index] pairs its source state's hints give, was a scan of the
  pairs with `same?` for each successor: a state with n successors cost n²
  comparisons. Past `model-states/wide` (16) successors of a state, a
  transition's laws now ask `(contains? ws__m x)`, ws__m the set of those
  states, bound once per state of the block (`model-states/witness-binding`,
  by `behaviour-induction/obligation-prop`'s new `:bind`; `member-pred`'s
  `:witness-set`), n set lookups. The law says the same: a hash set's
  membership is Clojure's `=`, and the model reads `contains?` as CljM's `=`
  (`CljM.containsQ`). The kernel's reduction of the set is no cheaper (CljM's
  sets are lists, built by n insertions), and on two-phase's narrow
  transitions it was much dearer (44 million heartbeats where the scan took 7
  million), so a narrow transition keeps the scan.
  `laws/resolved-hyps` models a block template once per certificate: an
  action property's transition discharges K_i and O_i by the same block laws,
  and modelled the same template twice as G.chk<j> (pair-bump-action's
  certificates fell from 535k to 429k heartbeats). The two definitions were
  equal, so what G.mc states is unchanged.
  `writ.spec.model-search/code-of`, which keys a check's search on the
  target's code, reads through the wrappers `writ.spec.instrument` puts in
  the target's vars (`writ.spec.wraps`, pinned), so a check searches once
  however often it wraps; a fn redefined is a new value, wrapped or not,
  and `writ.spec.liveness/same-code?` reads the fns it is given the same
  way. Membership is Clojure's `=` as the
  CljM model has it: the block laws test it with `model-states/same?`,
  which the translator models as `CljM.eqS`, `CljM.eq` with a structural
  fast path (`CljM.ident`, true only for the same term with no double and
  no seq of unknown order in it; `clj_model_same_test` checks it answers
  as `CljM.eq` on every pair it tries); the search keys states finer than
  `=` (`state-key`), so it never drops a representation the code reaches. An
  env parameter's constant set is written into the law as the literal of
  its items (`behaviour-env/transition-form` takes a quoted literal as its
  items), which must be the items the search drew. For this,
  `behaviour-induction` makes `obligation-prop`, `init-prop`, `carrier-of`,
  `preds-at`, `meets?`, `why-unstated`, `kernel-system` and `J-of` public
  and `obligation-prop` takes those options; `behaviour-run/take-step` is
  public for the search. `writ.spec.check` runs the certificate's laws in
  place of the induction's for such a spec and does not call them vacuous
  for not calling the target (`checked-law`); `writ.lean.clj-model.laws`
  takes a binder-free certificate law, decided by evaluation, to the kernel
  as `f.conforms` with the proof `Eq.refl` (`boundary/check-closed-conforms!`,
  pinned): the kernel reduces the law once, as Lean's `by decide` leaves a
  closed Bool equation to it, where the `rfl` tactic reduced it, then the
  extracted proof was checked twice more; no `f.spec` is derived. A law the
  kernel rejects falls back to the usual script. The verdict rests
  on the routing laws exactly as the induction's does, and a search started
  from given `:inputs` is at most tested, since it says nothing of the first
  step's other inputs. `writ.spec.report` no longer lists a kernel-checked
  `:evaluated` law as only tested, nor a certificate law's one-sided clause.
  `writ.spec` adds the `model-check` form, which checks its options, and
  `writ.spec.surface` its registry kind, `:behaviour-model-checks`.
  A behaviour spec's `temporal` properties and `fair` declarations are read
  by `writ.spec.liveness-forms` (with the `fair` and `temporal` macros in
  `writ.spec`, the `:fair` key of an `on` event, and their registry keys in
  `writ.spec.surface`). `writ.spec.liveness` searches every state a spec's
  fair behaviours reach from an input (`writ.spec.model-search/moves-of`)
  for a fair lasso that breaks a property,
  TLA+'s semantics as Quint's `Temporal.lean` gives it: a search that missed
  a successor, or judged fairness wrong, would let a broken property pass as
  tested. A search past its state bound passes a law only as tested, and
  `writ.spec.behaviour-run/inconclusive` takes a search that cannot run as a
  cut-off (`search-cut-off-note`). `writ.spec.liveness-rank` proves a property
  with a `:rank`: an obligation law per transition and position, over the
  transitions `writ.spec.behaviour-induction` reads, and the same routing
  basis an invariant's induction rests on; an obligation weaker than Quint's
  `wf1_inv` and `leads_to_by_rank` need, or a transition it missed, would let
  a property be proved that a fair behaviour breaks. Its obligations of the
  spec's predicates alone are proved of no code (`:spec-fact`, which
  `writ.spec.check` carries and `writ.spec.prove` lets prove without the
  target, as a termination law). `writ.lean.temporal` ports Quint's
  `Liveness.lean` rules into the kernel's library and builds each property's
  fair system, a `Step` constructor per transition and a `Fair` one per
  transition of the action that lowers the rank; its theorem is held to the
  property's statement exactly (`always (Next) → fairness → property`, WF or
  SF as the action's fairness is) and to the three standard axioms.
  `writ.spec.check` adds the properties' laws, takes a failing search law's
  run to be its lasso, and puts each verdict in the report's `:temporals`
  (`writ.spec.report` prints them); `writ.spec.behaviour-reading` reports a
  property or fairness naming a step, event or outcome the spec lacks.
  The lasso search's graph algorithms (Tarjan's SCCs, the fair part of a
  component, paths) are in `writ.spec.lasso`; a fair action may name an
  event's parameter values (`[step :event {p v}]`), which `takes?` matches
  against the edge's label. Besides eventually, leads-to and
  infinitely-often, the search reads `(always (=> p (always q)))` (a lasso
  is a finite run to a p state, then to a ¬q one), `(eventually (always
  q))`, and a leads-to whose left side is a conjunction of
  infinitely-often's (`fair-part` then asks the fair part to hold a state of
  each): a wrong negation would pass a broken property as tested. A rank's
  obligations range over each position's type, so writ also asks that each
  transition from a state of the type keeps it (`keep:` laws, the region T),
  and the hypotheses of the rest add the invariants `:invariant` names (J),
  which must be proved for the rank to prove anything; `writ.lean.temporal`
  takes T(e 0) and □J as premises, carries T by Quint's `always_inv`, and
  ports `leads_to_mono_inv` and `rank_wf_inv` for the obligations' region.
  Without T a step that left the type reached values no obligation spoke
  of, and a false property was proved.
  An action property, TLA+'s `[][A]_v` (`always-action`), is read by
  `writ.spec.action`, which also says what one step meets (A of the values
  before and after, or the view, the value's entries under `:keep` or a fn
  of it, the same; with no view the whole state, position and value) and
  searches the state graph for the first step that breaks it, or for a
  `◇□[A]_v` premise a fair lasso whose loop takes only steps that meet it
  (`restrict`; `writ.spec.lasso/enabled?` reads a restricted graph's moves
  before the restriction, `:enabled-succ`, so a fairness is enabled by any
  step and taken only by the loop's). A wrong stutter, or a fairness judged
  on the restricted moves, would pass a broken property as tested.
  `writ.spec.action-proof` proves `[][A]_v` by induction: per transition
  a `keep:` law (the region T, as a rank's) and an `act:` law (from the
  region, every way the transition goes reaches a state out of it or one
  the step to which meets `[A]_v`), the same routing basis, and the
  `:invariant` region proved by its own proof; `writ.lean.action` ports
  the step hypothesis of Quint's `wf1_inv` under `□⟨next⟩ ∧ □⌜inv⌝` as the
  rule `always_action_inv` and builds each property's system, a `Step`
  constructor per transition, `Ok` its `[A]_v`; its theorem is held to its
  statement exactly and to the three standard axioms. An `act:` law weaker
  than `O_i`, or a transition missed, would prove a property a step
  breaks. `writ.spec.action-model` proves it by a model check's reachable
  set instead, with `writ.spec.model-check`'s `r-at`, `member-pred`,
  `unstated`, `block-laws` and `first-step-laws` (now public, unchanged):
  each law over a block of R says R is closed under the transition and
  the step meets `[A]_v`, the same system with R for T.
  In a spec with vars an action property's state carries them, as an
  invariant's does (#102, #104): A may read them, `(fn [s s' v v'] ..)`,
  and the view, `(fn [s v] ..)`; the whole state is the position, the value
  and the vars. `writ.spec.action-proof`'s laws range over the vars' shapes
  too and set them before the transition runs, T says the vars are of
  their shapes (so a `keep:` law asks each step to leave them so), and the
  `act:` law reads them before (the binders) and after (`vars-now`); in
  `writ.spec.action-model` a first step's law reads them as the search
  starts them. `writ.lean.action`'s state is now `pos`, `v` and `st`, as
  `writ.lean.reachable`'s is, every transition, T, J, A and w of all
  three; a spec without vars leaves `st` alone. A law that set the vars
  other than its binders, or read them other than after the run, would
  make an `act:` law weaker than `O_i`. The search keeps the vars in its
  states (`writ.spec.liveness`, `[step value vars]`, by
  `writ.spec.model-search/moves-of`); a step that changed only the vars
  read as a stutter would pass a broken property as tested.
  An event's guard and effect read and update the vars (writ-c7d.16):
  `writ.spec.env-run/vars-fire` sets them, runs the guard (a guard that
  changes them throws), runs `:by` and reads them after; `enabled` sets them
  again before each value of the event's parameters, so one value's effect
  is not the next one's start. The state search, the model check and the
  induction keep them in their states (`writ.spec.behaviour-run/var-moves`,
  the root position from `:start-position`). An event transition's law
  (`writ.spec.behaviour-env/transition-form`, `:state`) sets the vars to the
  law's binders inside the per-parameter body, the guard and effect inlined
  (`applied`); a law over runs starts the vars at their defs' values, as
  TLA+'s Init does (`writ.spec.behaviour-vars/with-init-vars`). A reset
  missed between parameter values, or a law whose vars were set outside
  the run, would let a step that breaks an invariant pass. The state
  rewrite (`writ.lean.clj-model.state`, trusted) now reads a fn literal
  outside any `with-vars` by its body, which must leave the state alone
  (`tr-fn`); one that changes it is still refused. Liveness over the vars
  (writ-c7d.24): the temporal search reads every kind over them, a state
  predicate may read them (`(fn [s v] ..)`, an error in a spec without
  vars), and `writ.spec.liveness-rank`'s obligations range over their shapes,
  set them before the transition runs and read them after (`vars__post`), T
  says they are of their shapes and a stutter keeps them too.
  `writ.lean.temporal`'s and `writ.lean.action-live`'s states now carry
  `st`, as `writ.lean.action`'s does; P, Q, R, T, J and the rank take it.
  `writ.spec.action-proof` sets an event's vars inside the per-value body
  the same way. A rank of a property about steps
  (`writ.spec.action-live-rank`) over a spec with vars is still not stated. Sampled runs from one input each
  start from the vars as the walk found them, not as the run before left
  them.
  Where the spec asks for a model check whose search saw every state, the
  temporal search from an input is that search's graph from it
  (`writ.spec.liveness/shared-graph`, every move kept,
  `writ.spec.model-search`'s `:moves`), not one of its own cut at
  `max-states`: it is used only when the search was complete, the input is
  one of its initial states, and the code it ran is the code the law runs
  (`:code`, the target's vars by identity; `writ.spec.model-check/search`
  searches again when they differ). A graph of other code, or a partial
  one taken as complete, would let a search law hold of a run it never saw.
  A check keeps its searches, the model check's graph and the temporal
  verdicts, in a scope of its own (`writ.spec.check-scope`), dropped when it
  returns; only a search made outside any check is kept for the process.
  `writ.spec.action-live-model` builds its graph over the model check's
  states by the same `writ.spec.liveness/model-graph`, which keeps every
  move of the search; it read the graph's `:edges`, one per pair of
  states, so of two actions from one state to the same next state only
  one was a move there, and a fairness on the other was judged never
  taken.
  Steps at once and nested specs (writ-c7d.28, writ-c7d.24):
  `writ.spec.model-search/moves-of` interleaves an `all`'s branches (a
  state the branch that moved last with where the others are, `:par`),
  takes an `any`'s steps each as the winner, and a nested spec as its
  interface allows (every value of a finite `:out` shape). It is now
  pinned: `writ.spec.liveness` searches every spec through it (no longer
  through `behaviour-run/env-moves`), so a successor it missed would pass a
  broken property as tested, as for `writ.spec.state-search`. A move's
  label is the step whose outcome is its first position (inside a fork the
  branch that moved); labelled by the node's step, a fair branch's move was
  judged never taken. The model check's certificate states the fork's, the
  branches' and the join's transitions as the induction has them
  (`behaviour-induction/interleaving-unstated` keeps a fork whose branches
  update the vars, and a nested spec with vars, unstated), R holding each
  value once per position; a nested spec's law ranges over its interface's
  values (`obligation-prop`'s `:binder-values`) and `:relies` on its check;
  a violation reached through a nested interface is `:violated` only when
  the nested spec's own runs make each such move
  (`model-check/interface-only`). `writ.spec.liveness-par` (pinned) states
  an `all` for a rank: positions where every branch is, their values a
  vector typed by the Tuple of the branches', a rank the sum of theirs,
  and each branch's step from each position; an obligation it left out,
  or a position it missed, would let a property be proved that an
  interleaving breaks. `writ.spec.liveness-rank` puts them in place of the
  branches' steps, the fork and the join, and states a nested spec's
  transition over its interface's values, refusing it as the fair action.
  `writ.spec.liveness-rank` hands action properties to it, and takes a
  search law that failed by throwing (no counterexample, an `:error`) as
  no verdict: it reported such a law as a property broken by a lasso it
  never found. `writ.spec.behaviour-induction` marks an invariant's law
  over an event with no code a fact of the spec (`:spec-fact`), as a
  rank's `keep:` law of one is: it was left `:vacuous`, calling no target
  fn, and the invariant unproved.
  `□◇⟨A⟩_v`, `(infinitely-often (must-change A v))`, is read by
  `writ.spec.action-live` (`liveness-forms/parse-formula` asks it first):
  a step meets `⟨A⟩_v` when A holds of it and the view changes, a throwing
  A or view meaning it does not, and the search for it is the one for a
  `◇□[B]_v` premise with B the steps that are no `⟨A⟩_v` step
  (`action/violation`, `view-fn` now public): a wrong dual would pass a
  broken property as tested. In a spec with `model-check`,
  `writ.spec.action-live-model` runs that search over the model check's
  graph from a root stepping to each initial state; it can make a property
  violated, never proved. `writ.spec.action-live-rank` states a rank's
  obligations for it (`keep:`, `rank:` a step is `⟨A⟩_v` or raises no
  rank, `fair:` a fair step that changes the state is `⟨A⟩_v` or lowers it,
  `enabled:` at every position), and for the premise forms `◇□[A]_v → ◇p`,
  `→ □◇p` a ranking of `◇p` (`□◇p`) whose `rank:` and `fair:` laws also
  hold of a step that breaks `[A]_v`; `writ.spec.liveness-rank`'s builders
  are public for it, `plan` hands these kinds to it, `plan-with` takes the
  forms (`:ok` adding the premise's disjunct), and `kernel-system` calls
  the plan's own `:system!`. `writ.spec.action-proof/same-form` is
  `ok-form`'s view test, split out unchanged. `writ.lean.action-live`
  proves the rules: `recurrent_by_rank` (wf1_inv's argument by
  contradiction and leads_to_by_rank's induction on the rank, with a step
  as the goal), `premise_suffix` (from `◇□⟨Ok⟩`, the suffix whose steps
  are `Next ∧ Ok` and which is fair to `D ∧ Ok`), and
  `eventually_of_suffix`/`always_eventually_of_suffix`; it builds each
  property's system as `writ.lean.temporal` does (`forms-ctx`,
  `by-position`, `sf-tactics`, `keep-theorem-form`, `conj-of` and `proj`
  now public, unchanged), with `G.Goal` (`⟨A⟩_v`) or `G.Ok` (`[A]_v`), and
  holds the theorem to its statement exactly and to the three standard
  axioms. All four system builders declare through
  `writ.lean.temporal/build-system!`, which refuses a system an earlier
  build left half declared (it was retried and failed on its first
  declaration, with the wrong reason). An obligation weaker than the theory's hypothesis, a fairness
  judged on the restricted moves, or a transition missed would let a
  property be proved that a fair behaviour breaks.
  Strong fairness (writ-c7d.25): a rank whose `:via` is strongly fair may
  give `:enable-rank` (and `:enable-via`, the action that lowers it), and is
  then proved by SF1, ported from Lentil's `Rules/SF.lean` (`sf1`, with an
  invariant as Quint's `wf1_inv` has one) into `writ.lean.temporal` as
  `sf1_inv`, composed by `rank_sf_inv`; its third premise, that while
  `R ∧ ¬Q` holds the action is enabled again and again, comes from the
  second rank by `enabled_by_rank` and `rank_down`. `writ.spec.liveness-rank`
  states the second rank's laws (`lead-step:`, `lead-fair:`,
  `lead-enabled:`, and `enabled:` only where it is 0, each also asking it be
  a natural number), and the system's statement carries the lead action's
  fairness as a premise of its own. Without `:enable-rank` a strong
  fairness is still weakened to the weak one (`wf_of_sf`) and WF1 runs.
  A first wait step (writ-c7d.58): a position no transition enters, which
  the helpful action does not leave, is skipped by the rank's laws. For `◇`
  and `□◇` (and `□◇⟨A⟩_v`) an `entry-enabled:` law asks that a fairness
  the property assumes leave it, and the kernel takes that fairness as a
  premise, leaves the entry positions by WF1 (`entry_left`), and runs the
  rank over the suffix past them (`always_from`, `wf_from`, `sf_from`,
  `eventually_of_suffix`, `always_eventually_of_suffix`, now in
  `writ.lean.temporal`, and `writ.lean.action-live`'s
  `recurrent_of_suffix`); a leads-to asks `entry:` that P imply Q there
  (`leads_to_of_suffixes`). A state past the entry is `G.Out`, an inductive
  predicate of its position, and a transition from an entry position is
  closed by `G.out_p`, no state there being past it. A statement probe's
  name carries a hash of these options, so a theorem of one system is never
  held to another's statement. The `◇□[A]_v` premise forms take no entry
  route: their laws still range over every position. A missed entry
  position, or a law weaker than the kernel's premise, would prove a
  property a fair behaviour breaks.
  Forks and nested specs over the vars (writ-c7d.12, writ-c7d.14,
  writ-c7d.83): an `all` whose branches interfere through the vars
  (`behaviour-vars/interference`, Bernstein's conditions) is no longer a
  static error. Reading its branches in turn is one interleaving of many,
  so `behaviour/join-hops` gives such a join one hop marked `:unstated`
  and `join-reach` none: its laws over the join are refused, never
  proved. The model check (`model-check/par-forks`, `lifted`,
  `transitions-of`, `positions-of`) and the ranks
  (`liveness-rank/transition-system`, now `action-proof/system`) state
  such a fork, and one with an event at a branch's step, as
  `writ.spec.liveness-par`'s positions where every branch is and each
  branch's step or event (`:par-env`) from each, with the vars set around
  it; a position, transition or event left out would let a property be
  proved that an interleaving breaks. `behaviour-induction/fork-updates?`
  read `(get m from o)` and was always nil, so a fork whose branches
  update the vars was taken as not updating them and an invariant over its
  join "proved" by running the branches in turn (now `get-in`).
  `model-search` and `behaviour-run/walks` take an event at a branch's
  step as a move of that branch (`branch-move`, `branch-action`): missed,
  a broken property passed as tested; a join whose branches take events
  walks (`behaviour-env/branch-event`). A nested spec in a spec with vars
  keeps the outer vars only when `behaviour-vars/nested-frame` finds that
  no code it runs touches state beyond its own vars and none of its vars
  holds a reference the outer vars hold; otherwise its transition is
  unstated. Its laws bind each interface value with `let` (no fn literal,
  which `clj-model.state` refuses inside `with-vars`). Action properties
  by induction and by the certificate (`action-proof`, `action-model`,
  `action-live-rank`) take the same fork positions, with `[A]_v` and the
  view at a fork's position read of the branch that moved last
  (`action-proof/focused`), as the search's state is that branch's, so a
  `◇□[A]_v` premise over a fork is no longer refused. `clj-model.state`'s
  `rewrite-law-body` kept only the last `with-vars`' touched fns, so a law
  body with two of them was refused (now their union).
  Invariant obligations (writ-c7d.20, .21, .37): an induction obligation
  carries `:vacuous-ok`, as a ranking's does, so one whose hypothesis no
  trial meets goes to the prover, which may prove it vacuous;
  `behaviour-induction/summary` counts one it does not prove as undecided,
  never tested on nothing. A breach at a step is shown on the walk that
  entered it (`violation`). `writ.spec/step-pred` binds a destructuring
  parameter in a `let` around the body (`surface/plain-params`); `interface/type-of`
  reads `(update m :k f ..)`, the shape a step's carrier is inferred from,
  so a wrong shape there would narrow what an obligation ranges over. The
  Clojure model gains `mod` and `rem` (`CljM.mod`, `CljM.rem`: a zero
  divisor or a double is no claim; checked against Jolt in
  `clj-model-test`). The omega frontend, which is not trusted, reads a bare
  `Int.emod`, as `even?` and `odd?` spell it.
  A law's trials stopped by its spent search budget (`laws/budget-stop`,
  `state-search/budget-spent?`) are not shrunk, and the law is
  inconclusive on the first, never passed: a trial stopped that way passes
  for test.check, so a real failure among the others still fails the law.
  A rank's transitions take an event's constant sets as the literal vector
  of their items (`behaviour-env/resolved-sets`, moved there from
  `writ.spec.model-check`, which calls it), in its `every?` (`keep:`, `rank:`,
  `fair:`) and its `some` (`enabled:`) alike; a literal that were not the
  items the search draws would let an obligation range over other values. An
  obligation is marked `:vacuous-ok`: trials that never meet its hypothesis
  leave it `:tested` with no inputs held (`writ.spec.check`, as a
  termination law), and the prover may prove it without the target
  (`writ.spec.prove`'s `:allow-vacuous`). A transition that cannot fire from
  the region is one `wf1_inv` need not follow, so a hypothesis no input
  meets proves such an obligation; a spec's own law with one is still
  refused, as before, unless the solver finds an input that meets it.
- **Law names:** `writ.spec.laws` resolves a law's free names (a proof
  namespace's own defns, the target's publics, the spec's helpers, then
  the target's private vars the spec's namespace does not resolve itself),
  and runs a private one through its var, `@#'target/f`. The law and what
  the prover and the kernel route read still name the fn itself.
- **Rewrite rules:** each pattern rule in `writ.prove.rewrite.rules` is applied
  only once known to hold. The first time it matches in a session it is
  sampled against the runtime (200 tests, seed 42): one a sample refutes is
  not applied; one the samples bear out is applied as tested and named in
  the proof's `:tested-rules`, so a proof resting on it says so. A rule is
  proved, and no longer named, once the kernel has checked it in the session:
  `writ.prove.rewrite.rules/kernel-check!`, off the clock and off the prove
  path (about two minutes for all of writ's rules, most of it building the
  model's session). `writ.lean.clj-model.rules` (trusted) states a rule as
  kernel theorems about the Clojure model: for each kind of seq the left side
  reads (list, lazy seq, vector), the right side is defined wherever the left
  side is and equals it up to the representation `=` ignores (`CljMR.norm`,
  which reads a vector and an ordered seq as a list). The scripts come from
  `writ.lean.clj-model.rule-proofs`, which is not trusted; a theorem must
  rest on `propext`, `Quot.sound` and `Classical.choice` alone. Of writ's 112
  rules, 64 are kernel theorems (`test/writ/lean/clj_model_rules_test.clj`
  checks every one each run). 28 the model cannot state (`apply`, `abs`, a fn
  as a value: `sequential-fn`, `not-fn`). 20 no script proves yet, listed in
  `rule-proofs/unproved` (19 the scripts fail on, and `take-elems`, proved but
  too slow to check each session). Before this change all 112 were applied
  unchecked, resting on CI's sampled self-test; after `kernel-check!`, 48
  rest on sampling. `lower`'s `for` desugaring is
  kernel-checked equal to the kernel route's model of `for`
  (`test/writ/lean/clj_model_desugar_test.clj`); `doseq` and `dotimes` have no
  model of the original form to agree with (a body run for effects; `long`).
- **Clojure model ops:** `writ.lean.clj-model.core-ops` is the table of the
  clojure.core and clojure.string functions the translator models and how
  each call translates, moved out of `translate.clj` unchanged.
- **Proof meaning and replay:** `writ.prove` and its term, translation, rewrite,
  induction-scheme, symbolic-evaluation, SMT, and replay namespaces. The search
  heuristics are untrusted, but the semantics they share with replay are not.
  That includes how a totality law takes a call: a recursive call of the
  fn it is about, and a call of a fn already proved total, is replaced by
  some value of the callee's return type only once its arguments are
  shown to fit the callee's parameter types and `:requires`. The recursive
  case rests on the static check's descent proof.
  Symbolic evaluation reads a variable of a choice of literals of one kind,
  `(Or :white :black)` or `(Or 0 1 2)`, as one solver variable that is one
  of them, and a choice of other types as one of its parts; a tuple as a
  vector, as writ draws it and its shape test asks; `seq?` as a sequential
  value not known to be a vector; a vector applied to an index as its `nth`
  (a seq or nil applied throws); `assoc` on a vector at an index up to its
  count (past it, Clojure throws); and `nth` of a map or a set as a throw.
  An `assoc` that removes an entry whose key is known to be, or not to be,
  the key assoc'd defines no fresh guard for it. The translator resolves a
  def in the code's namespace, so an alias (`ewd/nodes`) reads the var the
  code does. A law's goal `(every? (fn [x] body) c)`, `c` a literal vector
  or quoted set of scalars, is a goal per item, `x` bound to it
  (`writ.prove.scheme/goal`), the binding taken inside a nested such
  `every?` and an `and` so they come apart too; each goal is the body at
  its item, as `every?` is true when the body is at each.
  A law's goal `(every? (fn [x] body) (range lo hi))`, after its foralls,
  `=>`s and `let`s (`writ.prove.scheme/intro-ranges`), `lo` an integer
  literal or absent, the range maybe a fn literal's body applied to
  arguments, is `(forall [x' Int] (=> (<= lo x' (dec hi)) body))` with `x'`
  a name the law has nowhere and the forall moved out past the `=>`s and
  `let`s: universal introduction, as each element of the range is such an
  integer and each such integer an element. A `let` passed is put over
  each side of the `=>` it holds (writ-c7d.36).
  A set variable of a choice of literals, `(Set (Or :a :b :c))`, is one
  Bool per literal, its element when it holds: each subset and no other
  value; a map variable of literal keys, `(Map (Or :a :b) V)`, one guarded
  entry per key. A set built by `hash-set`, `set`, `conj`, `disj`, `into`
  or a literal is marked a Clojure set; two such sets are `=` when they
  hold the same elements, and a set is never `=` to a seq or vector, nor
  are two seqs whose order is not known (the `vals` of two maps), which
  are compared only when both are known in order. `some` over a set is
  any one of its truthy answers, picked by fresh Bools for each
  evaluation, as the set's order is not known. `keys` and `vals` of a map
  whose entries may all be absent are nil there, as `(keys {})` is; a
  record type's value may hold keys it does not name, so reading all of
  its keys, its count or its emptiness rests on `:none` (it holds no
  others), which a hypothesis then states only where that holds and a
  goal asks for. `zipmap` pairs a vector of keys with a vector of values
  in order, and a set or vector of keys with `(repeat v)`. A def's value
  is a constant of the prover when it is plain data: a scalar, or a
  vector, seq, map or set of plain data.
  A record type's keys may be literals other than keywords,
  `{"c1" Int "c2" Int}` or `{1 String}`, as writ's conformer reads any
  map type of literal keys: each key is its literal's value, so a string
  key is never the keyword of its name, and the record stays open (it
  may hold keys it does not name). A lookup, `assoc` or `dissoc` of a
  key that is none of a record's keys as a term, a variable of
  `(Or "c1" "c2")` say, gives up unless the path forces it to equal one
  of them (`named!`: the path with that equality false is one the solver
  refutes), so a key that may be another is never read as one it names.
  `conj` onto a vector of unknown length adds after its last element.
  `assoc` onto one at an index below its count is a vector over a base of
  its own, of the same count, whose element at each index the formula
  reads it at is the new value at that index and the old vector's
  elsewhere (a frame fact, stated at each such index as a prefix sum's
  step is); at its count it is `conj`, and anywhere else it throws.
  `(every? f (range lo hi))` and `(some f (range lo hi))` of symbolic
  bounds quantify over the integers in [lo, hi) as over a vector's
  indices: the test's failing side at a fresh key, its holding side
  instantiated at the keys of the index set, which is every index a vector
  of unknown length is read at, every key a range quantifier fails or is
  instantiated at, and every integer the body compares its failing key
  with (Bradley, Manna and Sipma's index guards). An instance is only an
  assumption the quantifier gives, so fewer of them proves less, never
  more. The quantified facts are instantiated after the prefix steps and
  frame facts of a round, so the indices those read are instantiated at
  the same round. An element of a vector of unknown length of a choice of
  literals of one kind is one of them, as a variable of that type is
  (writ-c7d.36). Two vectors of unknown length are equal exactly when
  they are as long and equal at every index: their equality is a boolean
  the solver chooses, true where they are as long and agree at a fresh
  index, and where true, equal at each index of the index set (stated as a
  prefix step is). Met while instantiating a quantifier it says only that
  equal vectors are as long, a weaker fact. Prefix steps carry the
  generation of the round they are taken in, as instances do, so steps
  that read new indices stop at the same depth. `fold` reads `(+ 0 x)` as
  `x`.
  A goal the solver cannot settle whole is proved in parts, each its own
  smaller formula, outside `:total` (where a value that throws counts as
  truthy): `(or a b)` by a, or by b; `(or (and c x) b)` by x under c and b
  under `(not c)`; `(and a b)` by a, then b alone or under a;
  `(if c x true)` by x under c; and a fn literal applied to arguments by
  its body with the arguments put in place of its parameters (a
  capture-avoiding substitution of terms without effects). The
  certificate names the parts and `verify` rebuilds each part from the
  goal the same way, so the checker replays each part's formula. The
  formula rests on what a goal holds, not on which of its parts are one
  object: equal subterms of the goal, its hypotheses, and each called
  definition or `:requires` term are interned bottom-up into one
  canonical DAG (`state/intern-terms!`), so a goal read back from a
  bundle gives the same DAG and `if` branches repeating their test are
  told in O(1) by identity on interned terms (or structural comparison
  otherwise). An `if` node referenced from more than one place in that
  DAG is run once on a path of its own (`evaluate/run-once`, keyed by
  its canonical id, captured environment, own-entry marks, `*same*` and
  generation), noting its throws and walks at each use and falling back
  to the caller's path if it gives up off-path, as `ev-fn` does; so
  shared DAGs such as composed behaviour laws over many interleavings
  do not unroll exponentially. A part may spend more decisions than the whole (100000, not 20000). A
  counter-model of the whole skips the parts only when the formula has no
  quantified facts, which an incomplete instantiation could make spurious.
  `subvec` of a vector is its elements from i up to j, a vector, and
  throws unless 0 <= i <= j <= its count: of a vector of unknown length a
  slice of its base, when the path keeps all or none of what was
  `conj`'d after it; of a vector of known elements at indexes not known,
  each slice that fits under the indexes it is at; of a list, nil, a set,
  a map or a scalar, a throw. The rewriter's `subvec` rule keeps its
  value a vector, `[:sq (take ...) :vector]`: it gave the elements of
  `take` and `drop`, a seq, so the normal form of `(vector? (subvec [] 0
  0))` ran to false (ground check, seed 5). The ground check draws
  `conj` onto vectors, `subvec` and lookups in maps of literal keys.
  `mapv` and `filterv` were read as `map` and `filter`, seqs, by both
  the rewriter and symbolic evaluation, so `(not (vector? (mapv inc
  xs)))` and `(= (str (mapv inc [])) "()")` were proved, false on Jolt
  (writ-c7d.44). Now each is its elements as a vector, `[:sq [:elems
  (map f xs)] :vector]` (symbolically `vec` of `map`), and `=` takes
  that term to equal the `map` it holds when the elements are `=` to
  themselves (`elems-of?`, `reflexive?`), as it did when they were one
  term.
  Symbolic evaluation runs a fn literal on the same values, closed over
  and passed, once (`evaluate/run-once`, as `app-body` runs a defn): a
  let's value is put in at each place the binding is read, a step's fn
  literal with it, and the coin's obligations ran out of steps reading
  each again. It runs on a path of its own and notes its throws and its
  walks of records at each use, as `app-body` does, and where it gives up
  there it runs again on the caller's path, which may prune the branch.
  A hypothesis is read with its variables' facts assumed (`:assumed`),
  as the goal is: a lookup at a variable of `(Or "a" "b")` in a record
  of those keys is at a key it names only when those facts say so, and a
  hypothesis that could not tell was left out (writ-c7d.127).
  A law variable of type `(Set T)`, T finitely many literals, carries a
  token for its own object (`:obj`, read by `value/obj` only while its
  elements are the ones it was made with). `some` over it shares its
  choice of which truthy answer comes first with an earlier `some` over
  the same token that read the same test of each element: one object
  iterates in one order every time. `set`, `conj` and `disj` drop the
  token, since `(set s)` is a new object on Jolt, and an equal set built
  otherwise is never taken for the same one (writ-c7d.49).
  The rewriter reads `(= [:sq [:elems x] k] c)` as `(= x c)` where x is
  a seq or vector never nil and x or c a call that makes a fresh lazy seq
  (`equal-sides`, also for an induction hypothesis's sides): both are
  sequential, their elements compared in turn, and only identity, which
  = meets first, could tell them apart. A call of a definition whose
  parameter is read only by `first`, `count`, `empty?`, `seq` as an if's
  test, or passed on (as is, or its `rest`/`next`) to itself at the same
  place takes `(vec x)` there as x (`seq-only-param?`).
  A map whose keys are all named and an open record are equal or not
  as a boolean the solver may choose (`map-equal`), but only where at
  each key both name they agree in presence and value, and every entry
  of the closed one is in the open one (`named-agree`): a key the record
  does not name may still hold one of the other's entries, so nothing is
  asked of those (writ-c7d.59).
  `=` is not reflexive on Jolt: `##NaN` is not `=` to itself, and a
  collection holding one is `=` to another only where `=` meets the same
  object first. A NaN reaches a law's values under an open record's
  other keys and as a value of a ! type (`Double!`, `Float!`, `Any!`),
  alone or as an element. The prover took both to be NaN-free, and so
  proved `(= (dissoc (assoc m :c 1) :c) (dissoc m :c))`, `(= (assoc m :a
  2) (assoc m :a 2))` over a record, `(= (rest xs) (rest xs))` over a
  `(List Double!)` and the like, each false on Jolt when a NaN is there
  (writ-c7d.111, `test/writ/prove_nan_test.clj`). Now: the rewriter's
  `float-free?` holds of no record type (its other keys may hold a NaN)
  nor of any type with one in it, and a syntactically equal pair is `=`
  only when `self-equal?`: float-free, or one of the law's variables of
  a type never `##NaN` itself (`writ.kind/nan-type?` names the ones that
  may be), which is one object. Symbolic evaluation gives up on a
  collection whose elements, keys or values may be `##NaN` itself, and
  marks a record variable's value (and a record a map of unknown size or
  a vector of unknown length holds) as that one object (`ident`), a mark
  an `assoc` or a `dissoc` of it drops and merging under a test keeps
  as a formula. Two maps over one record's other keys are `=` exactly
  where both are that object, or else a boolean the solver may choose
  that holds no more than their named entries agreeing and holds where
  they do and the other entries are each `=` to themselves (or there are
  none, `:none`). One symbolic value is `=` to itself, and an equality
  the solver chooses is the same answer for the same two values, only
  when no map rebuilt from a record's other entries is in it
  (`self-equal?`); else each comparison is its own Bool. A set's
  membership and a map's keys are compared by `=` whatever compares the
  set or the map. `writ.spec/same` is evaluated symbolically as `=` with
  a record's other entries the same as themselves (`*same*`), sets and
  keys still by `=`, and a fact stated later at an index a formula reads
  is of the comparison that made it (`with-same`). The proof of a law
  takes its variables to be one object each, so a lemma or an induction
  hypothesis is read at a term only when the term is one object too (a
  variable) or holds no NaN, or the variable's type has none, or the
  variable is evaluated once in each of the rule's sides and hypothesis
  (named once, in no fn literal), where each side is what it is of
  whatever object the term makes there (`one-object?`); a generalised goal's variable stands for a call at
  each place it is, so under `:generalized?` no variable is taken to be
  one object; and the value of a call left uninterpreted is no
  variable's object, as two calls return two objects.
  A term that only arranges such objects and picks them out of each
  other, `[m]`, `(conj ms m)`, `(assoc mm k m)`, `(get mm k)`, is `=` to
  itself too, though each read makes a new collection: `=` meets the
  same objects part by part (`whole?`, writ-c7d.122). It counts only
  where every part is one: a collection spliced in or picked from has
  parts of a type never `##NaN` itself (not a record, whose other keys
  are anything; not a `!` type), and nothing in it is rebuilt.
  An `assoc` of the very object a map holds at a key returns that map on
  Jolt, so `(= (assoc p :name (:name p)) p)` holds over an open record
  (writ-c7d.121). Symbolic evaluation marks what a lookup reads at a
  literal key of a variable's own object (`value/own-entry`, metadata,
  which `=` between values does not read), and an `assoc` of a value so
  marked, as the assoc's own argument, at that key onto that same object
  is the object itself (`fns/core-assoc`). Only a lookup and `identity`
  keep the mark: every other core fn's value is unmarked (`unmark`),
  since it may make a value equal to the entry but a new object (a
  string or a bignum built again), and then `assoc` copies the map, and a
  NaN under another key makes the copy unequal. A lookup unmarks what it
  takes out and marks it again only from the map it reads, so a mark
  deeper in a value is never read; and a call kept by its arguments
  (`app-body`, a fn literal's, below) is kept by their marks too
  (`value/marks`), so a value equal to an entry is never taken for one.
  A Closed record's predicate, `(writ.spec/closed? m ks)`, is the
  prover's `writ.prove.term/closed?` (the same test as writ's,
  `writ.spec.prop/closed?`), and a refinement's predicate as the prover
  reads it is the one `refine` defines (`writ.spec.prop/refine-pred`):
  it read `(refine T (Closed {...}))` as `T?` true of every value, which
  left out that it has no other keys, and an Index's that its records are
  kept under their key, so a landing in T was proved of any map
  (writ-c7d.68). Of a map of guarded entries, `closed?` is each entry
  present at a key of ks, and of a record's value also `:none`, where ks
  holds only keys the record names (its other keys are apart from those);
  where ks holds others, a boolean the solver may choose, but true only
  where each entry is at a key of ks, and true where it holds no others.
  Of anything but a map it is false; of a map of unknown size or a value
  of type Any it gives up. A hypothesis `closed?` so says `:none`, under
  which the walks of a record's entries (count, keys, every entry) are
  exact, and two maps each holding no keys but their entries
  (`holds-no-others`: a map built whole, or a record's value under
  `:none`) are `=` exactly when each covers the other, where before they
  were `=` or not as the solver chose, as an open record still is.
  Merging two values of one record keeps its `:none`. A counterexample's
  record whose `:none` the model makes false is given `:writ.spec/other`,
  a key no record names, before it is run. A counterexample decodes a
  set of finitely many literals, a Boolean apiece, as the literals whose
  Boolean the model makes true; it decoded none, so a record's set field
  was left for a random value to fill and a hypothesis witness that read
  it was never found (writ-c7d.108). Two sets, one of known elements and
  one the solver may fill, are equal at the element it picks and hold
  each other's known elements: implied by their being equal, so no proof
  changes, but a model of their equality now holds those elements. The
  counterexample is still run before it is believed. The rewriter decides
  `closed?` of nil (false), a map term of literal keys, an `assoc` of a
  key of ks (closed where what it is assoc'd onto is, or is nil) or of
  another (false), and a `dissoc` of a key of ks (as closed as what it is
  dissoc'd from).
  A literal key a record's value does not name, where every key it names
  is a literal too, is apart from those, so an `assoc` or `dissoc` of it
  sets it apart from the record's other keys (`set-apart`): the result
  names it, present with its value or absent, and its other keys are a
  new rest, `[:without r k]`, one per rest and key, as one rest is one
  record's other keys. Its `:none` is a boolean the solver may choose
  but true where the record's was: a record holding no other keys holds
  none of these, and one whose others were only k holds none now. Where
  before both gave up (`named!`), `(count (assoc m :c 1))` of a closed
  m is 3 and `(closed? (assoc m :c 1) #{:a :b})` false (writ-c7d.75).
  A walk of a record's entries is noted under the path it is on
  (`note-walk!`), so one on a branch not taken asks nothing of the
  goal; and a fn body, evaluated once per arguments and its value
  reused (`app-body`'s memo), keeps the walks it rested on and notes
  them again at each call. It noted them only at the first, so a
  hypothesis that called `(size m)` took the walk, and the goal reading
  the same call took its value, the count of the named keys, with
  nothing asked: `(=> (> (size m) 5) (< (size m) 3))`, false, was
  proved. A memoized value that rests on a walk, reused where no walk
  may be noted, gives up as the walk would.
  `writ.spec.graph/guard`, the hypothesis `erase-law` makes of a law's
  refined binders, reaches the refinements nested in a binder's type as
  writ's check of the type does (`prop/conforms?`): a record's fields,
  by `get`, nil where absent, which an `(Opt T)` field's guard allows;
  an Opt's value unless nil; each element of a List, Vec or Set and each
  key and value of a Map. A choice of types guards nothing, as its value
  need meet one alone. It guarded the top-level binder alone, so a
  Closed record in a refinement's field was read open (writ-c7d.74).
  A map term keeps the order its keys went in, and how it was built: on
  Jolt a map literal and an `assoc` onto one keep their keys in the order
  they went in (an array map, up to 64 keys), and `hash-map`'s are in
  hash order. The rewriter read a map literal as `hash-map` and rebuilt an
  `assoc` or `dissoc` onto one with its keys sorted, so two maps of one
  set of keys built in different orders were one term, and a law on the
  order of their keys, `(= (keys (assoc {:a x} "a" nil)) (keys {"a" nil
  :a x}))`, false, was proved (ground check, seeds 6, 10, 12, once it drew
  `keys` of `assoc`'d maps). A map literal is now an `array-map` term in
  the order written (`hash-map` past 64 keys), a map value's term is
  `array-map` or `hash-map` as the value is, in its own order
  (`writ.prove.term/value->term`), and the rules (`writ.prove.rewrite.maps`)
  `assoc` a key in its place or after the others, `dissoc` it in place,
  past 64 keys make an array map a hash map, and leave a hash map that a
  `dissoc` empties alone (`(hash-map)` is an array map). `=` and `same` of
  two map terms of literal keys compare their entries, in any order. The
  ground check draws `closed?` of maps, with `assoc` and `dissoc` of keys
  they do not name, and `count`, `keys`, `vals`, `empty?`, `map?`, `=` and
  `same` of them.
  Keys of one hash keep that order too (writ-c7d.76): Jolt's hash map
  holds keys of different hashes in hash order, a function of the keys,
  and keys of one hash in a bucket in the order they went in, nil first,
  a key given again in its place and a removed one leaving the rest in
  order (`collections.ss` `bucket-add`, `alist-replace`, `alist-remove`),
  which is how the rules build a term. Only a transient's `dissoc!` moves
  a bucket's last key into the hole, and the rewriter has no transients.
  A sequential term carries its kind when it is known, as a part of the
  term rather than metadata, so terms that differ in kind are never one
  term to the rewriter's memo or a fact: `[:sq E :vector]` for a vector
  literal, `vector`, `vec`, and `conj` or `into` onto a vector;
  `[:sq E :seq]` for `list` and a quoted list; `[:sq E]` when it is not
  known. `vector?` and `map?` are decided only on a known kind, a map or
  set built as one, or a value that is no collection; everything else
  reads only the elements, so a rule's `[:sq ?E]` matches each kind and
  builds a term of unknown kind, and `=` compares a vector and a list of
  the same elements equal, as Clojure does. A closed `str` is computed
  only when the kind of every sequential in it is known, as a vector
  prints `[..]` and a list `(..)`.
  A term's meaning, `writ.prove.term/evaluate`, which the rule self-test
  and the normaliser's ground check run, makes a sequential that is not a
  vector a lazy seq, an element computed when its place is reached, so a
  term is no less lazy than the Clojure it stands for. `(apply + xs)`
  sums from the left, as Clojure does, so a sum of doubles rounds as it
  does and `(apply + [nil])` is `(+ nil)`; it is re-associated only over
  integers. `(drop n (seq v))` is read as `(drop n v)` only for an integer
  `n`, as a vector's `drop` tests `n` before it is walked.
  Symbolic evaluation reads `sort`, `sort-by`, `distinct`, ordered filtered
  seqs, `(apply <= / < / >= / > xs)`, aggregates over filters closing over
  maps, and record folds over sequences of unknown length (writ-6h6):
  `(distinct xs)` is exact on known-length sequences (up to 16 elements), a
  no-op on already-distinct collections, and a `:distinct` view step on
  vectors and views of unknown length whose count is bounded in `[0, n]`,
  at least 1 when non-empty, and equal to `n` iff elements are pairwise
  distinct (failing side at fresh witness keys, holding side instantiated at
  ground index pairs). Ordered filtered seqs support `vec`, `first`, `rest`,
  `last`, `vector?` and `seq?`, while unordered sets never expose an element
  order unless sorted. `fn-sig` / `sig-parts` read closed-over maps, vectors,
  sets and unions so aggregates over filters closing over maps stay
  consistent across equal closures. `(sort xs)` and `(sort-by k xs)` over
  views of unknown length produce a fresh `:seqv` of the same count, ordered
  by `<=` (or `<` for `sort` on already-distinct integer views), with
  forward and backward membership connecting its elements to the source
  view; `(apply <= / < / >= / > xs)` throws on empty and quantifies over
  adjacent/ordered pairs. A record fold `(reduce f init xs)` over a `:seqv`
  discovers preserved fields by fixed-point iteration and relates folds over
  the same sequence and initial record by bisimulation induction checked in
  the formula itself. Quantifier and distinctness axiom emission tracks
  polarity (omitting dead antecedent axioms only), `lift` drops alternatives
  syntactically contradicted by the current path, and `splits` splits
  `(every? (fn [p] (and a b)) xs)` and non-recursive defn calls whose bodies
  split (recording unfolded names for `verify`). Soundness invariants keep
  these tight: `seq-append` clears `:distinct` (and `merge-same` intersects
  it), `infer-view-type` and `view-key-type` widen or refuse `:seqv` suffixes
  and `:amap` `:stores` of incompatible types before sorting and distinctness
  witness generation, `sig-parts` and every `sig-set` variant (including
  `:interval`) retain observable collection flags (`set-flags`: `:clj-set`,
  `:distinct`, `:ordered`, `:kind`), `merge-key` partitions `:set` values by
  `set-flags` (and `merge-sets` preserves matching `:ordered` and `:kind`) so
  conditional merges never erase set/seq/vector identity, `fn-sig` encodes
  callable set elements structurally via `sig-parts` instead of flattening
  shapes,
  `view-agg` keys aggregates by view `:proj` (`:keys`, `:vals`, `:entries`),
  `core-set` / `clj-set` strip `:ordered` and `:kind` while `core-seq?`,
  `core-contains?`, `apply-fn`, and `equal-seqs` distinguish actual Clojure sets
  (`:clj-set`) from guarded vectors (`:kind :vector`, where `contains?` checks
  integer index bounds `0 <= k < count`) and unordered distinct seqs so
  `(seq #{x})` is `seq?` and never compares unequal to `[x]` by shape alone,
  `set-conj` and `set-disj` build fresh `:set` maps (dropping stale `:interval`,
  `:pred`, `:obj`, `:closed-elems`, and `:closed` metadata) whenever membership
  changes, record-fold induction checks exact record shape, presence guards, field/store types (requiring guarded
  `:index` equalities to be syntactically entailed by active guards), and
  `seq-nth` elements (covering `:off` and `:sfx`), and `run-once` keys memos
  by `:total` mode so hypothesis-cached bodies never skip totality obligations.
  The evaluation is `symbolic.clj` and, under `symbolic/`, `state.clj` (fresh
  names, paths and throws), `value.clj` (values, merging and lifting),
  `unbounded.clj` (maps and vectors of unknown size), `vars.clj` (a
  variable's value by its type), `coll.clj` (equality, lookups, applying a
  fn), `signature.clj` (which fn a fn value is), `views.clj` (quantifiers,
  aggregates, `distinct` and `sort`), `fns.clj` and `evaluate.clj`. All are
  pinned.
  `writ.prove-false-laws-test` keeps false laws the symbolic prover used to
  prove, most of them because it read a call as a throw, which a partial
  proof takes as done, where Jolt returns a value. What it assumes now:
  a string is a seq of chars of unknown length, not a value `count`,
  `first` or `nth` throws on; `sort`, `sort-by` and `(apply <= xs)` over keys
  that are no integers are given up on, as is `nth` of a seq the model holds
  as a guarded set; a set's equal elements count once under `map`, `sort` and
  `mapcat`. Two sets of unknown elements are `=` by a fresh element of each
  shape theirs may have (`elem-tmpls`), and by a boolean of the solver's where
  that is not known. Two maps of unknown size are `=` when they agree at a
  fresh key of every key type either may hold and at each key given to them
  one by one (`key-cover`). `assoc` on a vector of unknown length keeps the
  vector's type only for an item of it, to the shape (`of-shape?`), and gives
  up otherwise. Every fact in `:defs` is assumed on all paths, so one worked
  out while the path ruled an alternative out is stated under that path
  (`facts!`), and what is memoised for later paths is worked out on none
  (`off-path`).
  `map`, `filter`, `keep` and `concat` throw only once their seq is walked,
  so where walking it would throw their value is given up on (`lazily`), and
  so is an image under a fn that throws, whose set may be empty. `keys` and
  `vals` of a map of unknown size are nil where it has no entry, unless read
  by a fn that takes nil as an empty seq (`ev-args`); a sum is one
  only from an integer, over elements that are all integers; and a map given
  a key its type does not have, as `(assoc m -1 x)` of a `(Map Nat Int)` is,
  has its entry there quantified over too (`stray-elems`). Under `:total` a
  fn mapped or filtered over a view is run at any element (`step-view`), as
  a count reads none; an argument that threw makes its call throw; and
  `(contains? #{} x)` still evaluates `x`.
  `writ.prove.symbolic.unbounded/template` now models `Any` (the same
  eight-way union of scalar shapes and `:opaque` as `vars/any-var-value`),
  literal types, and non-recursive parameterless `data` types (each
  constructor a tagged vector of its field templates, choosing the
  constructor by an uninterpreted tag when there are several), so
  `step-view` under `:total` can check callbacks over collections of data
  elements (such as `(Vec Alarm)` in `alarms_spec`, #308).
  `writ.spec.prop/conforms-data?` (and `writ.spec.gen/other-keys-in-data`)
  require `simple-keyword?` on constructor tags so runtime conformance
  rejects namespaced constructor keywords (such as `:other/Alarm`),
  matching `data-template`, generators, and `case`. `value/merge-key` keeps
  vectors with distinct concrete keyword heads apart so equal-arity
  constructors retain their guarded alternatives, `unbounded/fit-shape`
  validates both concrete and symbolic constructor tags under their guards
  and uses `if-some` for literal-`false` record fields, `fns/seqv-assoc`
  keeps untouched `:sfx` elements intact and preserves concrete collections
  written into `Any` slots via guarded `:writes` on `:seqv` (tracked through
  `seq-elem`, `merge-seqv`, `seq-equal`, `signature`, `views`, and
  `evaluate`), `value/num-test` gives up on `:opaque` under `:total` so
  numeric tests on non-numeric `Any` values cannot be claimed total, and
  `value/check-opaque-seq!` requires proven sequence compatibility
  (`:seq`, `:seqable` on `List`, or path-forced `sequential?`/`vector?`/
  `seq?`/`map?`/`set?`) before opaque `count`, `first`, `rest`, `seq`,
  `empty?`, `second`, or `next` succeed under `:total`.
  `writ.prove.check/check-proof` enforces symbolic-only proof traces
  (`:symbolic`, or `:cases` with `:symbolic` / `:data-cases` /
  `:hypothesis-false` leaves) for top-level `:total` obligations (and
  `writ.prove/law-search` skips `by-accumulator` under `:total`), preventing
  forged `:rewriting` traces from proving totality while keeping induction's
  internal `:total` sub-goals intact. `symbolic/evaluate` applies
  reachability and slice guards before validating accumulated `:writes` and
  supports `Any` and named-data element conformance in `val-conforms-one?`;
  `symbolic/views` validates compatible non-scalar elements and `:writes`
  rather than failing scalar-only widening on sorted views over updated
  `Vec Any` or `Vec Alarm`. `writ.prove.scheme` computes deterministic
  capture-avoiding case-split and induction field names (`taken-vars` /
  `fresh-name`) passed identically by search (`prove.clj`) and replay
  (`prove/check.clj`) so colliding outer binders (such as `x-box1`) cannot be
  captured by `:data-cases`, `:list-cases`, or `:induction`. Symbolic
  variables and templates for `(List T)` (`symbolic/vars.clj`,
  `symbolic/unbounded.clj`) model nullability explicitly as a guarded union of
  `{:nil true}` and `{:opaque ... :seqable true :elem-ty T}`, and `fit-shape`
  accepts `{:nil true}` and compatible `:elem-ty` values for `List` slots so
  `nil?` branches stay reachable and `[:Box nil]` writes remain sound.
  `symbolic/evaluate.clj` (`seq-scalar-fold`) handles scalar `:int`/`:bool`
  `reduce` over typed opaque `(List T)` (checking `(contains? xs :elem-ty)` so
  literal `false` element types are included, validating exact 2-arg callback
  arity for `:fn`, `:dfn`, and allowlisted 2-arg `:cfn` callbacks, and enforcing
  arity in `ev-fn`, `app-body`, and `core*` rather than silently dropping extra
  arguments) by running one abstract step on a fresh accumulator and element of
  `T` on the current path (recording any reachable throw under `:total` and
  requiring every reachable step result to preserve the scalar kind), returning
  a fresh scalar of that kind and setting `:acc-fold` so `symbolic.clj` and
  `prove.clj` emit the `"generalising the accumulator"` summary hint without
  weakening `check-proof` replay or marking over-approximated goals refuted.
  `symbolic/value.clj` (`merge-shaped` `:opaque`) preserves `:elem-ty` when both
  merged branches agree on it, and `symbolic/coll.clj` (`seqv-get`, `get-value`)
  includes the default argument `dflt` in every `unknown-value` cache key for
  `get`.
  `prove/translate.clj` (`strictly`) only omits `writ.prove.term/strict` when
  `init` is guaranteed non-throwing (a bare symbol, `#{:lit :nil :fn :cfn :dfn}`,
  or a `:sq` recursively built solely of guaranteed non-throwing items), never
  discarding potentially throwing calls such as `count`, `first`, or `get`;
  `let-term` checks each binding against its remaining bindings and body via
  `always-read-bindings?` (stopping immediately when a later binding in the
  same `let` shadows the name, so shadowed throwing bindings still emit
  `writ.prove.term/strict`), `always-read?` tracks `:loop` bindings/bodies and
  shadowing, and `prove/rewrite/known.clj` unwraps `writ.prove.term/strict` in
  `call-int-valued?`, `call-float-free?`, `whole-call?`, `boolean-term?`, and
  `boolean-app?` since its return value is its body.
  Map-entry provenance (`:entry true`) is tracked wherever symbolic map entries
  are constructed (`symbolic/coll.clj`, `symbolic/evaluate.clj`,
  `symbolic/fns.clj`, `symbolic/unbounded.clj`, `symbolic/views.clj`), preserved
  across `symbolic/value.clj` merges only when every merged arm carries
  `:entry true` (and cleared by `conj`/`assoc`), never leaked from a lookup
  argument onto a plain vector stored in a set (`symbolic/coll.clj` `set-lookup`
  used by both `apply-fn` and `core-get` returns the matching stored element
  when `:elems` are known, always merging duplicate matching elements
  nondeterministically via a fresh choice bit so nested `:entry` or `:kind`
  differences remain reachable, and otherwise returns `unknown-set-hit` (when
  membership is not statically `false`) which recursively strips `:entry` and
  generalizes sequential `:kind` between `:vector` and `:seq` while giving up
  on `:opaque`/`:seqv`/`:amap`/`:mmap`/`:view`/`:repeat`/unordered set-seqs
  whose predicates or base reads could correlate with or reconstruct original
  nested kinds; unknown-set membership (`symbolic/vars.clj` `set-var-value*`
  and `symbolic/coll.clj` `image`) checks `may-match-tmpl?` when `flat` returns
  `nil` and gives up whenever a lookup key or nested component (`:opaque`,
  `:seqv`, `:view`, `:repeat`, non-set `:set` seq, or `:union` arm) cannot be
  proven disjoint from the stored element shape while still returning `false`
  for definite type mismatches; `symbolic/value.clj`
  `merge-key` includes `:kind` and `(boolean (:entry v))` for `:vec` and
  `(:kind (:seqv v))` for `:seqv` so equal-length `:vector`/`:seq` or
  entry/plain arms stay in guarded `:union`s instead of dropping `:kind` and
  letting `kind-is?` correlate independent `vector?` choices), and
  required by `core-key` and `core-val` so plain 2-element vectors such as data
  constructors are rejected.
  Zero-argument `(comp)` in `symbolic/fns.clj` returns an exact-1-arg
  arity-checked `identity` (`:named [:cfn 'identity]`) so wrong-arity calls in
  direct or nested folds are rejected.
  `prove.clj`, `prove/check.clj`, `prove/rewrite/known.clj`,
  `prove/scheme.clj`, `prove/symbolic.clj`, `prove/translate.clj`,
  `symbolic/coll.clj`, `symbolic/evaluate.clj`, `symbolic/fns.clj`,
  `symbolic/signature.clj`, `symbolic/state.clj`, `symbolic/unbounded.clj`,
  `symbolic/value.clj`, `symbolic/vars.clj`, `symbolic/views.clj`,
  `spec/prop.clj`, and `spec/gen.clj` are repinned for this.
- **`nth` at a negative index:** the rewriter (`nth-rule`, `nth-call-rule`)
  took it as a throw. `(nth nil -1)` is nil, so it is one only of a value
  known not to be nil, and `(nth xs -1 d)` is `d`, not the head of `xs`.
- **Lazy seqs no one reads:** `filter`, `keep`, `take` and `drop` test an
  element once it is asked for, but their rules gave an if in the seq's place,
  which `lift-if` then moved in front of the call that held the seq. A test
  that throws closed the goal, though nothing had run it: with a fn `k` that
  never reads its first argument, `(k (filter (fn [x] (= 1 (nth [] 0))) [1])
  m)` was proved, and is false. The rules now give the elements of an if
  (`[:sq [:elems [:if c a b]]]`), which only a fn that reads the seq opens.
  In `writ.prove.rewrite.lazy` a lazy fn over one keeps it closed
  (`over-unread-if`), and it is opened early only where `writ.prove.returns`
  says the test returns (`seq-maker?`). And `(count (map f a b))` is the
  least of both counts only where counting each runs nothing that may throw
  (`counted-freely?`): `map` stops at the shorter, and never reaches the end
  of the other.
- **Induction hypotheses and lemmas:** a proof says a law holds or its code
  gives no value: it throws, or never ends. So a law is a fact only of
  arguments at which it returns, whether it is an induction hypothesis (the
  law at a smaller value) or a lemma (at the arguments it is used at). Each
  rule made from a law carries it (`:law`), and the rewriter uses the rule
  only where the return check below says that instance returns, its own
  hypothesis and both its sides (`instance-returns?` in
  `writ.prove.rewrite.known`); an induction hypothesis becomes a fact, or is
  used right to left (`cross-fertilize`), only where it returned wherever the
  goal did (`those-that-returned`). The arithmetic reads 0 <= t from
  contracts alone, not from another lemma. A split on a test that the goal
  did not run is noted (`split-opts`, `:unran`), since the test may throw
  and then neither case holds: its facts are used, but do not say that the
  calls in them returned, and it substitutes no call. Before this, `(=>
  (cons (nth ss 0) ov) (seq ov))` was proved by induction on `ss`, and is
  false at `ov` `[]`, `ss` `["a"]`; a lemma `(= (f x) (g x))` where `g`
  throws and `f` does not proved things of `f` at the inputs where only `g`
  throws; and the checker took a trace that split on a test that throws.

  The cases of an induction with hypotheses are proved under `:total`, where
  a throw is not done (`induction-case`). An induction one of whose cases
  throws is tried again guarded (`:guarded` in the trace, which
  `writ.prove.check` replays the same way): a throw is done there, and a goal
  reads only the hypotheses that returned if it did. An equation split on
  puts no call in (`split-equation`), and a guarded case is not
  cross-fertilised or generalised, and an element-by-element goal in one gets
  no hypothesis.
- **The return check:** `writ.prove.returns.check` says that a term returns,
  a value and all it holds, so that a lazy sequence whose elements throw does
  not. No kernel theorem says it is right: it is Clojure code, and what backs
  it is its tests and a fuzz against the runtime. It answers from three
  things.

  What ran: a goal that gave a value ran every call it does not choose
  between (`ran-in`), and so did the facts, but for those of a split nothing
  ran. Calls are compared as they stand, since unfolding a helper may drop a
  call in it that throws.

  What the code returns: a call returns when its arguments do and the fn
  returns at arguments of their types. `writ.prove.returns.infer` gives the
  types (`writ.prove.returns.types`), a type claiming only what a value is
  where there is one: from the terms, the facts, the fn's own code, or its
  declared type, that being proved as its contract, or assumed, and its
  arguments of the types it declares. A proof that rests on one names the
  contract or the assumption (`uses!`). `writ.prove.returns.core` lists, for
  each clojure.core fn, the arguments at which it returns; a fn that is not
  there is not known to. Its table now covers the remaining 20 core fns the
  prover translates (`assoc-in`, `bit-shift-left`, `bit-shift-right`,
  `butlast`, `comp`, `complement`, `disj`, `get-in`, `into`, `key`,
  `keyword`, `map-indexed`, `merge-with`, `name`, `sort-by`, `subvec`,
  `update`, `update-in`, `val`, `zipmap`), together with `(Set T)` and
  namespaced internal type heads `::Seq`, `::Ne`, `::Entry`, `::HashMap`,
  and `::HashSet` in `writ.prove.returns.types` and
  `writ.prove.returns.infer` (preventing any collision with user-defined
  `(data Entry ...)`, `(data Seq ...)`, or `(data Ne ...)` symbols;
  separating strict Clojure vectors `(Vec T)` whose length fits in 32-bit
  `int` from general non-nil sequences `(::Seq T)` including lists, `range`,
  `repeat`, and lazy seqs; and distinguishing unsorted maps/sets
  `::HashMap`/`::HashSet` produced by `{...}`/`#{...}`/`hash-map`/
  `array-map`/`zipmap`/`hash-set` (and `set` on non-sorted inputs, since
  `(set sorted-set)` returns the sorted set unchanged) and preserved across
  unsorted map/set updates from bare `(Map K V)` / `(Set T)` / record `{:k T}` parameters,
  which admit `sorted-map`/`sorted-set`/`sorted-*-by` values whose
  comparators throw on incompatible keys or elements). Because comparing a
  `sorted-map` against a map with incompatible keys using `=` also invokes
  the sorted map's comparator and throws on key equality (even inside
  `array-map`, colliding `hash-map`/`hash-set` buckets, `zipmap`, `set`, and
  `distinct`), `writ.prove.returns.types/eq-safe?` recursively checks that a
  type (including recursive `data` types via cycle guard) contains no bare
  `Map`, `Set`, record map `{...}`, or `Any`. Every map/set lookup, mutation,
  merge, and construction operation (`get` on map/set, `get-in` along map/set
  steps, `contains?`, `assoc`, `assoc-in`, `update`, `update-in`, `dissoc`,
  `disj`, `conj` onto set, `into` onto map/set, `merge`, `merge-with`,
  `hash-map`, `array-map`, `hash-set`, `zipmap`, `set`, `distinct`, and
  `(distinct)` transducers) as well as higher-order keyword and `hash-set`
  application in `writ.prove.returns.check` requires equality-safe stored map
  keys / set elements AND incoming keys / elements (while keeping `get` on
  `sequence?`/`scalar?`/`data?` safe since those never compare keys with `=`).
  Likewise, 2-arg `=`, `not=`, and `writ.prove.term/same` (`eq-returns?`)
  require either operand to be scalar (or `None`, since scalar-vs-sorted-collection
  equality never invokes comparators in Jolt) or both operands to be
  equality-safe (`term-eq-safe?` / `eq-safe?`), preventing both direct
  `(= {:a 1} sorted-map)` and higher-order `(merge-with = {:a {1 2}} {:a sorted-map})`
  throws. When checking whether an induction hypothesis or lemma ran in the
  current goal (`returns/ran`, `returns/ran?`, `returns/check.clj`,
  `scheme/those-that-returned`), calls that ran in both branches of an `:if`
  (set intersection) and calls in ran (non-`:unran-facts`) facts are included,
  `ran?` matches 2-arg `=` in `equality*`'s canonical operand order (with
  2-arg `not=` delegating to `=` in `call-returns?`), `ran-whole?` accepts
  any call whose return type is strict (`ty/whole-type?`, recursively excluding
  lazy sequence types, open records, tuples, and `Any` while accepting scalars,
  strict collections of whole types, and `data` types whose constructor fields
  are whole), and `prove.clj` skips the `case-context-after` search shortcut
  whenever a parent induction hypothesis has not yet returned.
  Accordingly, `get`
  (arity 2/3, including direct keyword invocation `(:k m)` lowered to `get`
  in `writ.prove.translate`) requires a comparator-free target (and eq-safe
  keys on maps/sets); `contains?`
  (arity 2) requires an unsorted mapping or unsorted set; `conj` requires a
  sequence or unsorted set target; `disj` (arity >= 2) requires an unsorted
  set or `nil`; `assoc` (odd arity >= 3) and `dissoc` (arity >= 2; 1-arg
  `dissoc` returns its argument without invoking a comparator) require an
  unsorted mapping target; `merge` (arity >= 2; 0/1-arg `merge` returns
  without invoking a comparator) requires all arguments to be unsorted
  mappings; `into` (arity 2/3) requires a sequence, unsorted set, or
  unsorted map target; `update`, `assoc-in`, and `update-in` require every
  traversed container along the path (including empty path `[]`, which
  invokes `(assoc m nil ...)`) to be an unsorted mapping; `get-in` requires
  an empty path or comparator-free containers at every lookup step;
  `merge-with` (arity >= 3) requires all arguments after the combining
  function to be unsorted mappings (so a custom-comparator sorted map holding
  distinct keys that are hash-equal in the destination map cannot trigger an
  unchecked callback collision, and `merge-with-type` widens the value type
  to `Any` whenever any map may be sorted); and higher-order keyword and
  `hash-set` application in `writ.prove.returns.check` require
  comparator-free, equality-safe targets/elements alongside `comp`/`complement`
  application. `bit-shift-left`, `bit-shift-right`, and `repeat` require
  operands (and `repeat`'s count) to be proven within signed 64-bit `Long`
  range (literals, shift results, or terms with proven lower and
  `<= Long/MAX_VALUE` upper bounds — `count` is not exempt because Jolt
  computes exact `BigInt` lengths for large `range`s and throws on
  out-of-range `BigInt` shift operands and `repeat` counts); 2-arg `drop`
  requires a count `<= Integer/MAX_VALUE` (Jolt's `IDrop` casts positive
  counts to 32-bit `int`), and `nth` requires proven signed 32-bit `Int`
  indices (on 2-arg `nth`, a `vector-valued?` `(Vec T)` target or a literal
  sequence with known length `<= Integer/MAX_VALUE` also suffices since
  `0 <= i < (count x)`, while `(::Seq T)` / `(List T)` targets are not exempt
  because they may hold a large `range`). `sort-by` validates
  comparator eligibility independently of collection emptiness (since Jolt
  rejects collection comparators before inspecting the input), and `subvec`
  requires a proven vector value (`(Vec T)`, `vector?`, or vector-returning
  form) with in-bounds integer indices. When `writ.prove.translate/defs-of`
  specializes `conj` or 2-arg `into` on a `(Vec T)` parameter to
  `[:sq ... :vector]`, it strips source metadata from parameter and local
  symbols, uses private namespaced markers (`::vector` / `::vector-deps`) so
  user metadata such as `^:vector` cannot trigger specialization, and records
  the relied-upon parameters in `:vector-params`. The guarded operations that
  type, return-check, unfold, prune, split, or symbolically evaluate a def's
  specialized `:body` — `returns/infer.clj`, `returns/check.clj`,
  `returns.clj`, `rewrite.clj` (`unfold` and `prune`), `rewrite/known.clj`
  (`int-valued?`), `symbolic.clj` (`unfold-split`), and
  `symbolic/evaluate.clj` (`app-body`, via `sym-vector?`) — refuse to use
  that specialized body unless every `:vector-params` argument is
  vector-valued, preventing a call on a non-vector sequence (such as
  `(list 1 2)`) from inheriting vector-specialized typing, rewriting,
  splitting, or symbolic evaluation. Likewise, `rewrite/known.clj`'s
  `form-has-type?` and `recognized-type?`, `scheme.clj`'s `recognizers`
  (wrapping `(Vec T)` checks in `vector?` so nested `(Vec T)` inside
  compound recognizers rejects concrete lists too, with `rewrite.clj`'s
  `kind-rule` recognizing `(Vec T)`-typed variables as vectors), and
  `rewrite.clj`'s `recognizer-rule` require vector-ness (`vector-arg?` /
  `vector?`) for `(Vec T)` matches on concrete lists, symbolic tails
  `[:sq sym]`, and sublist call forms (`rest`, `filter`, etc.), so
  `(Vec T)`-typed lemmas cannot instantiate on non-vector sequences while
  `(List T)` behavior is preserved. For `[:elems v]` (produced by vector-specialized
  2-arg `into`, `vec`, `concat`, and `cons`), `returns/check.clj` accepts any
  `core/readable-type?` (sequences, maps, sets, strings, and data values,
  matching `term.clj`'s `seq` evaluation), and `rewrite.clj`'s `nth-rule`
  guards `:elems` with `sequential-term?` so `(nth (into [] m) 0)` and
  `(nth (vec m) 0)` never unsoundly rewrite to `(nth m 0)` on maps or sets.
  The remaining body-inspection predicates
  (`reduced-free?`, `seq-only-param?`, `float-free?`, and `boolean-app?`)
  inspect bodies only for structural properties invariant to list-vs-vector
  `conj` ordering (never introducing `reduced`, floats/NaNs, or booleans, and
  preserving sequence element membership). `prove.clj`, `returns/types.clj`,
  `returns/infer.clj`, `returns/check.clj`, `returns/core.clj`, `returns.clj`,
  `rewrite.clj`, `rewrite/known.clj`, `scheme.clj`, `symbolic.clj`,
  `symbolic/evaluate.clj`, and `translate.clj` are repinned for this (#313).

  That recursive fns end: a recursive fn's own calls are taken to return
  while its body is read, which says that it returns only if it ends. So it
  must be shown to, by the static descent rule (`writ.check/ends?`: descent,
  or a measure read off its guards), run by `writ.prove.ends` on every
  recursive definition the prover reads, the spec's helpers, the
  dependencies' and each loop on its own too, for the static check of a spec
  reads only the target. `:ends` holds the types the rule leaned on, and a
  call at others is refused. The rule takes a collection to be finite, which
  the prover's values are. A definition with no `:ends` is refused, whatever
  a `:decreases` law, tested, assumed or proved, says of it, so no proof has
  one to cite; and so is a fn passed a fn that may call it back, whose calls
  the rule did not see.

  What it works out of a fn is kept (`writ.prove.returns.asking`) for one
  check of a spec, or one search or replay on its own, under all it is read
  from: every definition, type, contract, assumption and recognizer. Each
  question has its own fuel, so that what is known already changes no
  answer. A replay, a bundle's too, runs the same check on definitions
  translated again from the source, `:ends` with them; it reads no answer,
  and no `:ends`, from the trace or the bundle. A mistake in the check is
  then in both.

  `test/writ/prove_ends_test.clj` holds fns that loop, in each way the check
  could miss, `prove_ends_fuzz_test.clj` draws seeded recursive definitions
  and groups (direct integer, direct collection, 2- and 3-fn mutual recursion,
  `loop`/`recur`, and higher-order callbacks) and runs every accepted fn,
  lifted `$loop` helper, and call under a step budget across concrete sample
  inputs (failing if any accepted lifted `$loop` helper escapes execution),
  `prove_returns_test.clj`
  laws that are false where a hypothesis or a lemma throws, and
  `prove_returns_cache_test.clj` fns redefined under one cache.
  `prove_returns_fuzz_test.clj` draws terms from fixed seeds, runs
  those said to return, holds each value to its type, and fails unless each
  core fn in the table was accepted in some of them. The fuzz found the
  wrong entries of the first versions; it cannot show there are none left.
  Termination fuzzing (#313) also uncovered three bugs in the descent and
  `:ends` checks, fixed in `writ.book`, `writ.check.descent`, `writ.check`, and
  `writ.prove.ends` (all repinned): (1) `descent/at-least` now records a
  compact `[:at-least c bound]` fact instead of materializing `(range m)`
  tuples, preventing O(m) hangs/OOMs on large or BigInt literal bounds;
  (2) `descent/check-nat-preservation!` verifies by greatest fixpoint that any
  `Nat` parameter or loop binder relied on by a `zero?`-guarded descent stays
  nonnegative across every loop init and recursive call/recur (closing a
  soundness bug where a branch shrinking an earlier column passed a negative
  or unguarded `(dec n)` to a `Nat` column); and (3) `check/check-groups!`
  checks the same `Nat`-preservation fixpoint across mutually recursive calls
  while `prove.ends/group-counted` propagates counted parameters across
  in-group calls, preventing an unguarded passthrough caller from receiving
  `:ends [Any]` when its mutual callee relies on `Nat` (which previously let
  `goal-returns?` accept a looping `Int` call). Round 1 review hardening on
  `writ.check.descent` and `writ.check` further tightened four invariants:
  (a) `let` aliases are no longer pre-seeded into `:nat`/`:int` so `preserved-nats`,
  `preserved-ints`, and `group-good-domain` revalidate `let` bindings dynamically
  against the current fixpoint; (b) climbing edges are disabled in mutual-recursion
  matrices (`:no-climb? true`) and single-fn calls cannot mix climbing and
  decreasing (or mutate a climbing bound) on the same column; (c) all numeric
  descent (both decreasing and climbing) requires an integer domain (`Int`/`Nat`
  preserved across calls/loops or an explicit `integer?`/`int?`/`nat-int?`/
  `pos-int?`/`neg-int?` guard), rejecting large-double fixed points like `1.0e30`
  under `[Any]`; and (d) literal subtraction records a compact `[:num-range lo hi]`
  need and uses promoting arithmetic (`inc'`, `dec'`, `+'`) so huge subtractions
  and `Long/MAX_VALUE` bounds neither allocate `(range d)` nor overflow. Round 2
  hardening further ensures: (e) climbing bounds stay unchanged across every
  same-frame call at or after the climbing column (`check-climb-consistency!`);
  (f) `(count xs)` climbing bounds resolve `xs` recursively through `:binds`
  aliases (`resolve-alias-ref`) and reject non-ref expressions; (g) one-sided
  coercions in `if-origin` are marked `:exact? false :coerced? true` and branch
  predicate/bound/numeric facts require exact origins (`exact-origin?`) before
  propagating integer or bound facts; and (h) defn-level `recur` inside a mutual
  group is recorded as a self-edge in `*group-calls*` (`writ.check`) and
  `group-terminates?` verifies via `self-edge-ok?` that an `:equal` self-edge
  strictly decreases on another preserved diagonal parameter column. Round 3
  hardening further ensures: (i) both `passed-unchanged?` and unchanged
  earlier-column checks in `check-descent!` require exact origins
  (`unchanged-origin?`) so one-sided coercions or rebuilt values cannot pass as
  unchanged columns; (j) `walk-term` tracks frame-outer bindings (`outer`,
  strictly enclosing the recursive frame plus unshadowed top-level non-dynamic
  constant `def`s) and `passed-unchanged?` treats a bound ref outside `names`
  as stable only when `(contains? outer n)`, rejecting inner `loop`/`let`
  bounds recomputed inside the frame; (k) `test-facts*` requires binary arity
  `(= 2 (count (:args test)))` before deriving negative equality facts for `=`
  and `==`; and (l) `writ.book` tracks top-level non-dynamic constant `def`s
  (`:const-nats`, `:const-ints`, `:const-defs`, excluding `^:dynamic` vars) so
  constant integer bounds and loop inits such as `(def max-digits 11)` are
  recognized when unshadowed by local parameters or binders. Round 4 hardening
  further ensures: (m) `writ.check` (`walk-term` and `check-termination*`)
  tracks enclosing local binders (`:local-binders`, excluding top-level
  `:const-defs`) and filters shadowed enclosing locals (plus the named fn's
  own name) out of `:const-nats`, `:const-ints`, and `:const-defs` before
  calling `term-info` for each nested named `fn`, preventing a shadowed
  parameter or `let`/`fn` local from being mistaken for a top-level constant
  `def`; and (n) `writ.check.descent` (`place-proven?`, `lift-place-fact`)
  propagates `:nonnil` upward to parent `:nonempty` only across an explicit
  allowlist of projections whose non-nil return guarantees a non-empty parent
  (`next`, `nnext`, `nthnext`, `butlast`, `first`, `second`, `last`, `peek`,
  `ffirst`, `nth`, `get`, `pop`, `subvec`), never allowing `rest`, `drop`, or
  `nthrest` (which return `()` on `nil` or `[]`) to prove a parent non-empty
  or non-nil. Round 5 hardening further ensures: (o) `place-of` in
  `writ.check.descent` requires `(exact-origin? o)` so inexact branch merges
  such as `(if (nil? x) (rest x) x)` never derive `:nonnil` or `:nonempty`
  place facts on `x`; (p) `writ.check` (`check-termination*`) passes
  `(into (set shadow) flocals)` to `term-info` for nested named `fn`s so
  captured core names (`dec`, `rest`, `pos?`, etc.) are shadowed in `:bound`
  and never treated as `clojure.core` ops; and (q) `writ.check.descent` tracks
  `:finite-used` whenever `proven?` relies on `(:finite info)` (and propagates
  `:strict-finite` in mutual-recursion matrices), stops pre-seeding `let`
  aliases into `:finite`, and verifies finiteness preservation by greatest
  fixpoint (`preserved-deep-finites` / `deep-finite-expr?` for hereditarily
  finite values read by element/field projections, and `preserved-finites` /
  `finite-expr?` for shallow finite collections in both `check-nat-preservation!`
  and `check-group-nats!` via `group-good-domain`),
  rejecting any loop, recursive fn, or mutual group that rebinds a finite
  collection column to a potentially infinite expression such as `(range)`,
  `(repeat x)`, `(iterate ...)`, `(cycle ...)`, `(repeatedly ...)`, or an
  unknown call; in `deep-call-rules`, `keep` is kept shallow-only (in
  `finite-call-rules`, since its callback can return infinite collections) and
  unary `min`/`max` require a deep-finite operand (since 1-arg `min`/`max`
  return their argument unchanged in Clojure/Jolt rather than coercing to a
  number). Round 7b hardening further ensures: (r) `if-origin` in
  `writ.check.descent` computes `:nonnil-safe?` and `:nonempty-safe?` by
  requiring `lift-place-fact` to succeed on both branch suffixes from
  non-rebuilt, non-coerced zero-net origins, letting `nonnil-place-of` and
  `nonempty-place-of` soundly propagate `:nonnil`/`:nonempty` across tag-read
  merges like `(if (vector? g) (first g) g)` while keeping `exact-origin?`
  strictly for `:int`, `:nat`, `:pos`, `:nonzero`, `:eq`, `:at-least`,
  `:below`, unchanged columns, and climbing bounds (and still rejecting
  `rest`-merged `:nonnil` tests); (s) `deep-ref?`, `finite-expr?`, and
  `group-call-entry` in `writ.check.descent` (and overlap/cycle/fn-reuse
  checks in `writ.check`) never strip external namespaces with `qname-of`
  when matching local parameters or binders; and (t) `writ.check/normalize-names`
  (implemented in pinned `writ.check.names`) tracks lexical bindings (`defn`,
  `fn`, `let`, `loop`, `if-let`, `when-let`, `if-some`, `when-some`,
  `when-first`, `with-open`, `for`, `doseq`, `dotimes`, `letfn`, `catch`,
  `match`, `forall`, `exists`, with destructuring) so a same-namespace
  qualified symbol whose simple name is shadowed by an enclosing local stays
  qualified (`ns/x`, not `x`), while `writ.book`, `writ.defn`, `writ.check`
  (`names?`, `group-member?`, `check-names`, `check-local-cycles`), and
  `writ.types` (`sig-of`) recognize kept same-ns qualified globals and
  self-calls via `:ns-name`.
- **Solver verification:** `writ.solve`, `writ.solve.pre`, and
  `writ.solve.cert`. CDCL, simplex, case search, clause learning, and other
  certificate producers are untrusted; a bad producer must yield a rejected
  certificate, not an accepted false result. `writ.solve/check` also counts
  the search's budget (`:spent` sums the rounds' decisions and conflicts once,
  and `writ.solve.cdcl`'s components share one budget), and
  `writ.prove.symbolic` gives a goal's parts the same budget as the whole:
  how long a search may run, which decides only whether a certificate is
  found, never whether one is accepted. `writ.solve/check` keeps one
  search across its congruence rounds (`cdcl/session`, `solve!`): a round
  adds its pairs' clauses to the search the round before made, instead of
  starting over. Its lemmas were learned from fewer clauses, so each still
  follows by RUP from the clauses before it once the later pairs are there;
  the certificate lists every pair, and `writ.solve.cert` adds the same
  clauses and checks every lemma, as before.
- **Independent kernel:** `writ.kernel.*`, a port of Lean 4's kernel (by way
  of Ansatz, see NOTICE): terms, levels, reduction, inference, definitional
  equality, and the admission of declarations and inductive types, which
  generates every recursor itself and compares the exported ones against
  it. It requires nothing from `writ.prove` or `writ.solve`, and admits
  Lean's own exports (`test/writ/kernel/acceptance_test.clj`). Its Nat and
  string literal support evaluates `Nat.add`, `Nat.mod` and the rest by name,
  so `writ.kernel.primitive` reserves those names, as lean4lean does: Nat and
  Bool are admitted only with exactly their constructors, and each operation
  only as a safe definition whose defining equations the kernel checks
  definitionally. Any other declaration under a reserved name is refused.
  The decision procedures those equations go through (`Nat.decLe`,
  `Nat.decEq`) are recognized in two forms: Lean 4.35 and later, where
  `Decidable` carries `Bool.Reflects`, and, in an environment without
  `Bool.Reflects`, the older `isTrue` / `isFalse` form of Lean 4.33, through
  lean4lean's `Reflection.defn₁` / `defn₂` and the checks lean4lean ran on them
  at its v4.33 toolchain. Either way the kernel checks every piece; the older
  form only lets a 4.33 export's `Nat.div` and `Nat.mod` in.
  `writ.kernel.init-env` admits Lean's Init from its export.
  Substitution (`writ.kernel.expr/replace` and `instantiate-rev`) walks
  the first 32 composite nodes of a term without its cache and caches
  every node after by identity at its binder depth, where Lean's
  `replace_rec_fn` caches only nodes whose reference count says they are
  shared; structural equality keeps its walk's state in one array, and
  `get-app-args` fills an array from the end of the spine. The checker's
  caches (`writ.kernel.reduce`) spread a stored hash by quotients rather
  than shifts, the same values on hashes that are never negative, as
  Jolt's `bit-shift-right` goes through a bignum mask, and a recursor step
  tests its head against `Quot.lift` and `Quot.ind` by name equality, as
  Lean does, rather than building a set of the two each time. The cache only
  saves walking a shared node twice, so each function returns a term equal
  to the one it returned before; `writ.kernel.expr-test` compares
  substitution against an uncached walk on terms past the cache's start,
  and `writ.kernel.soundness-test` checks definitional equality on large
  beta-reduced terms that differ at one leaf.
  Expression and universe metavariables exist in its terms only for the
  untrusted meta layer (`writ.lean.*`); admission refuses any declaration
  that holds one.
- **What a kernel-checked law means:** the Clojure model and the law route
  that states its theorems: `writ.lean.clj-model` and `.colls` (the model's
  ops), `.throws` (the throw-mode result and `throws?`), `.boundary` (the
  codecs and the conformance statement), `.translate`, `.truthy` and `.callees`
  (the target's source as a model, a test asked by its truthiness, and which
  sources are read), `.state` (a fn that reads or updates a spec's declared
  vars rewritten to pass their values as a map, `(f args.. st)` giving
  `[value st']`, refusing what it cannot rewrite faithfully, and every var
  that is not a cell of its own: a validator, a watch, an alias of another
  var, a reference in its value), and `.laws` (a law
  as a Clojure function, its types' representations, the hypotheses, and the
  axioms a checked law may use). `.callees` models each arity of a fn as a
  callee of its own, a closed multimethod as `writ.multi`'s one defn only
  while its methods at run time are the ones its source defines, and a def
  of constant data as its literal only when the value loaded is the data
  its source gives (`constant-of`), or, for a def computed by code, when
  the value loaded is data and its source, evaluated again in its
  namespace, gives that value (`laws/find-constant`). A choice of literals
  `(Or l1 … lk)` is k-1 Bool parameters and the value `(if c1 l1 … lk)`,
  which is each literal for some choice and nothing else; a choice of other
  types the cases of each (`laws/cases`). A set of such a choice,
  `(Set (Or l1 … lk))` or `(Set Bool)` (through aliases), is k Bool
  parameters and `#{}` with each li `conj`'d where ci holds: each subset
  and no other set, in an order the model never claims. `disj` is
  `CljM.disj1`: the set without the elements `=` to x, nil for nil, no
  claim on anything else (Clojure throws). A law over a few Bool parameters
  alone is checked by `boundary/check-finite-conforms!`: the proof a
  `Bool.casesOn` on each and `Eq.refl` at each closed statement, which the
  kernel reduces, as `check-closed-conforms!` does the one of a closed law;
  if the kernel rejects it the script is tried. They are trusted for meaning, not for the
  kernel's soundness: a fault here cannot make the kernel accept a false
  theorem, but it can make a checked theorem say something other than the law
  (a wrong `some` in an op, a missed representation, a mistranslated form), and
  nothing checks that but the tests. The rest of `src/writ/lean/` is not
  pinned: the proof producers (`.proof`, `.recursion`, `.lists`, `.split` and the
  tactics) only make terms the kernel checks, `.reasons` only words why a law
  was not checked, and the elaborator's statements are held to the
  conformance statement of their model and codecs when a bundle is verified
  (`writ.bundle.kernel`).
- **Portable evidence:** `writ.bundle`, `writ.bundle.kernel`, `writ.canonical`,
  `writ.hash` and `writ.spec.generated`.
  Bundle decoding and content identity are checked, but matching the loaded
  spec and replaying remain the evidence. Retrieval, cache metadata, benchmarks, and content IDs by themselves
  are not trusted evidence.
  Verifying a bundle loads the code it is about. `writ.bundle/verify` first
  holds every source the bundle names by its sha256 (`:sources`: the spec,
  its target and proof namespace, the specs it uses, the nested specs its laws
  rely on, their targets, and the project namespaces each requires) to the one
  on the classpath, and refuses a bundle when one is changed or missing. Only
  then does it require the spec namespace and make every law a check of it
  runs, through the check's own code (`writ.spec.check/law-statements`, which
  shares its entry, static check and law generators with `check`): written
  laws, lemmas, examples and law families, the generated termination,
  `f:ensures`, `f:total` and `:keeps-requires` laws, graph obligations, and a
  behaviour spec's step, route, `#cases`, `#same`, `#loop`, pattern,
  nested-interface, join and data-chain laws. It recomputes the set of loaded
  sources from the loaded spec and requires the bundle's to be that set. The
  bundle's `:statuses` must name exactly those laws; each law it proves must
  be one of them, said to be proved, stating exactly what the spec gives; each
  law said to be proved must have a proof; its assumptions must be ones the
  spec makes, and its dependencies specs the spec uses. Each proof must replay
  with the prover arguments a check would give that law, made again from the
  loaded code (`writ.spec.prove/replay-args`): the target's definitions as the
  prover reads them, the signatures, types and flags such as `:total` and
  `:allow-vacuous`. A law's `:total-fns` are made again from its lemmas and
  name, and a law that takes a fn at its totality needs the fn's termination
  laws proved in the bundle. Only after all that are the contracts and laws
  replayed.

  Assumptions are checked again, not taken from the bundle. Each one the
  bundle says held is checked as `check` checks it
  (`writ.spec.obligations/assumption-results`, through `law-statements`): an
  assumed signature must name a fn that resolves and is not the target's; an
  assumption law must not reach the target, directly or through the spec's
  helpers, and its trials are run again with the assumed fns wrapped, seeded
  as the check's were (the bundle's `:assumption-trials` keeps each law's
  seed, the trial count and the size; verify never runs fewer trials, or
  smaller ones, than a check's defaults, so a bundle cannot shrink the test
  it is held to). A bundle claiming an assumption the
  check found failing is refused (`:assumption-failed`). Trials are not
  proof, so a verified bundle lists every assumption under `:trusted`, with
  what checked it again (`:resolved` for a signature, the trials' verdict
  for a law) and the laws whose proofs rest on it: an assumption is a
  trusted input of those proofs, never counted as verified.

  Nested specs come with their own evidence. A law over a behaviour graph
  that composes a nested spec relies on that spec's `:out` interface, which
  only the nested spec's own check establishes. The bundle carries that
  check's bundle under `:nested`, one per nested spec its laws rely on (the
  set `law-statements` gives, as `check` would check them, cycles left out);
  verify requires exactly that set, verifies each one recursively, and
  refuses the bundle when one is missing, extra or does not verify
  (`:nested-mismatch`, `:nested-rejected`), or when its statuses say its
  check failed, left vacuous, inconclusive or unproved some law
  (`:nested-failed`). A used spec's bundle (`:dependencies`) is held to the
  same statuses (`:dependency-failed`), as `check` fails a spec built on one
  that fails its own check. Neither may name kernel evidence, which no check
  of a spec built on writes.

  A proof's search guidance is not compared with a fresh check: the
  `:hint`, the `:fuel` and the lemmas a proof cites are what its search
  picked, and replay runs no search (`replay-only` tries no strategy, so a
  hint changes nothing, and fuel can only make a replay fail). A proof that
  replays is valid whichever guidance found it. What a cited lemma brings
  in is held instead: each must already be verified, earlier in the bundle,
  in a dependency, or as an assumption, stating exactly what it states
  there, and its assumptions are carried into the citing law's
  `:assumptions-used`. The fns a law takes at their totality are made again
  from its lemmas and name.

  What this means for trust: verify runs the spec's and the target's code
  (their namespaces' top-level forms), so verify a bundle only where you would
  run its check. In exchange, the bundle no longer says what it proves: the
  spec and code on the classpath do, through the same law-making code `check`
  uses, and the bundle's proofs are held to them. A fault in that law-making
  code would mislead `check` and verify alike; it is pinned (`writ.spec.*`)
  for that reason. Verification no longer works without the project: a bundle
  whose spec is not on the classpath is refused, not replayed.

`passes` on an edge into a join, and patterns over every order (writ-s87.23).
`behaviour_graph` no longer refuses a `passes` whose edge goes to a join.
`routing` reads, for a join member `passes` gives a fn, any form of that
member's one call as its item of what a driver hands the join, and makes a
`#passes` entry per member, outcome and path (`join-passes`), which
`behaviour_route` turns into the same law it makes for an edge between steps
(with the value as it is where the outcome has no fn); a step that starts the
join's steps in its own code is refused. `behaviour_join` builds a join with
its combination from what each member's edge for the outcome it gave passes,
not its first edge's. `temporal` reads a walked run on every order of its
branches by exploring (node, monitors) instead of the first 512 orders it
listed, an order past which a breaking one went unseen, and composes a law
past 512 merges, or over an `any` of more than 4 steps, with each (progress,
monitor) entry made once and bound in a `let` instead of walking; `recorded`
reads recorded runs the same way. Every law the 566 demo specs made before is
made the same (names, walked or composed, and props), so no claim changes but
the new ones; the changed files' hashes moved.

A conditional termination measure (writ-6yd.7). `measure` reads `:decreases
(cond test [m ...] ... :else [m ...])` as one measure of the arguments:
`elements` pads the clauses with 0 and makes each element an `if` over the
tests, and `term*` reads an `if` as the solver's `[:ite p t u]`, which the
certifying solver decides and its certificate covers, so the decrease proved
at each call is the same lexicographic obligation as for a vector, over the
measure each end's arguments select. `shape-error` refuses any other form,
from `spec`'s `ann` and from `validate!`; `termination` makes its proof-required
laws over the same elements. A failure's message names the clause at each end,
read in the solver's model; that is reporting, not evidence. No existing
measure contained an `if`, so no claim changes; the three files' hashes moved.

## Kernel-checked laws

`(writ.spec/check spec-ns {:kernel true})` takes each law writ proved or
tested to writ's kernel (`{:kernel {:attempt :proved}}`: the proved ones only)
and marks it `:kernel-checked` or `:not-checked` with a reason. A tested law the
kernel checks keeps writ's `:status`; the kernel's verdict is its `:kernel`
entry, and `:require` is judged on writ's status alone. What a
`:kernel-checked` law rests on, precisely:

- **Checked, and trusted:** `writ.kernel.*` (pinned above) admitted every
  declaration involved and checked the proof of each theorem, on top of Lean's
  Init as `writ.kernel.init-env` reads it from the export
  `resources/writ/kernel/init.ndjson.gz`, which the kernel admits too and
  the manifest pins by its bytes (`:bytes? true`). The
  theorems rest on no axiom beyond `propext`, `Quot.sound` and
  `Classical.choice`; a law whose theorems use any other (`sorryAx` included)
  is not marked checked.
- **What the theorem says:** for every input of the law's types, in every
  representation writ's generator draws (a list as a vector, a list, a lazy
  seq or nil, for instance; a record with any other keys, below), writ's model of Clojure, run on the law's
  translation, answers `some true`: the law's body runs without throwing and is
  truthy. It is a claim about the model, and a stronger one than a writ proof,
  which holds on the inputs where the law's terms return. A binder of fn type
  `(-> A … B)` is a Lean function `A → … → B`, every one of them, handed to the
  model through its codec `CljM.encFn_<A…B>` as a model function that decodes
  its arguments and encodes the result (no claim on an argument no decoder
  takes, or on another number of arguments); the codec's type is then
  `(A → … → B) → CljM.V → … → Option CljM.V`, which `writ.bundle.kernel` takes
  as a codec as well as one into `CljM.V`. writ's generator draws pure fns that
  answer the same arguments the same way, never throwing, so the theorem covers
  every fn it draws.
- **A component's `:requires`:** a law `f:keeps-requires` says `f` returns
  when writ has wrapped each fn of the components the spec builds on to throw
  where its `:requires` fails. The law route models that wrapping: each such
  fn's source is modelled as `(if (requires args) (f args) (throw …))`, at
  every call of it (the component's calls of its own fns too, which writ does
  not check, so the claim is the stronger one), and the law is the plain
  statement that `f` returns. The component fns' argument and result types and
  their `:ensures`, which writ's wrapping checks too, are not modelled: they
  are the component spec's to hold.
- **`throws?`:** writ's `(throws? e)` is true when evaluating `e` (realising
  every lazy seq in its value) throws anything but a writ error, false when it
  returns. The law route first models it as `(let [_ e] false)`: the model
  answers `some v` for `e` only when Jolt returns a value whose EDN is `v`, so
  where it answers, `throws?` is false. A law that this does not prove is tried
  in throw mode (`writ.lean.clj-model.throws`): the law is translated to a
  result `ret v | thr | nc` and its model is `R.toOpt` of it (`ret v` is `some
  v`, a throw and no claim are `none`), so the theorem's statement, and what
  `writ.bundle.kernel` checks, are unchanged. `thr` comes only from `throw`
  (of a model value, or an `ex-info` whose data cannot hold `:writ/error`), an
  arity a fn literal or defn lacks, `case` with no match, and the throw
  predicates of the ops (`thrNum1`, `thrNum2`, `thrCount` (also for `seq` and
  the ops that seq their argument), `thrNth`, `thrInvoke`, `thrInvoke3`), each
  true only where Jolt throws; `throws?` of `thr` is true. `mapv`, `filterv`,
  `reduce`, `some`, `every?` and `group-by` take a callback answering a
  result, and a throw in it is `thr` in the order Jolt calls it (no claim over
  a hash-ordered collection); the lazy `map`, `filter`, `remove` and `keep`
  give `thr` only where the whole seq is realised (the tail of `throws?`'s
  argument), since Jolt realises a vector in chunks of 32. A recursive group
  runs on `CljM.rfix<k>`: a throw in it is `thr`, out of fuel is no claim. That
  `thr` means Jolt throws is tested against Jolt (`writ.lean.clj-model-throws-test`),
  not proved, as the rest of the model. The model's `throws?` is about plain
  Clojure: a call that breaks a signature throws a writ error under writ, and
  the model counts it a throw; laws writ did not prove or test are not attempted.
- **Maps of unknown order:** Clojure's `=` on maps ignores order, while `keys`,
  `vals` and `seq` iterate in an order Clojure does not specify. The model's
  `CljM.V.vumap` is a map whose entries are distinct keys in some chain order
  the model does not claim; it comes from a map built from a seq of unknown
  order (`(into {} #{…})`, `zipmap` of a set). `get`, `assoc`, `dissoc`,
  `count`, `=`, `every?` and the like answer on it, since they read no order;
  `keys`, `vals` and `seq` of it are a tainted seq, on which `first`, `nth`,
  `vec` and the other order-observing ops answer `none`, so a law that reads the
  order is not checked. A law binder `(Map (Or l…) T)`, keys finitely many
  literals, is one case per choice of keys present, each built as `(into {}
  (hash-set [l v] …))`: the case's map is a `vumap`, so the theorem holds in
  every order. `zipmap` pairs keys and vals in their seq order: of two ordered
  seqs it is modelled, of a set and `(repeat x)` (`CljM.V.vrep`, the infinite
  lazy seq, read only by `take` and `zipmap`) every key gets x whatever the
  order, and a set with any other vals is `none`.
- **for, mapcat, zipmap of a seq and its image (writ-c7d.43, writ-c7d.56):**
  `for` is rewritten before expansion into the `map`, `filter` and `mapcat`
  calls of the same lazy seq (`writ.lean.clj-model.comprehension`): an element runs its
  modifiers in source order (`:let` binds, `:when` skips it), the innermost
  group yields the body, an outer group concatenates the inner group's seq for
  each element, as Jolt's `for` does (its innermost group with no modifiers
  expands to that `map` call). `:while` is refused. `(mapcat f c)` is Jolt's
  `(apply concat (map f c))` (`CljM.mapcat`), its order known when c's and
  every result's are. `(zipmap s (map f s))`, s one symbol, is
  `CljM.zipImage`: the seqs zipmap and map walk are of one value, so in one
  order, and each key meets its own image whatever that order is. Where Jolt's
  result depends on that order the model makes no claim: of an unordered s
  with two equal keys (`[1]` and `(1)`), which key the map keeps and which
  value comes last would be the order's choice, so it is `none`. The same held
  for `(zipmap s (repeat x))`, which claimed a map from an unordered s with
  equal keys; it is `none` now too (`CljM.zipKeys`). A def computed by code,
  `(def processes (set (range 1 (inc n))))`, was already read as its value
  (`laws/find-constant`). So bakery-wide's init (into/for and zipmap over
  `processes`) and mafia's (into/for over a vector) are modelled: their init
  laws and their certificates' `init:ready` laws are kernel-checked:
  bakery-wide:init in about 27,000 heartbeats and its certificate's
  init:ready in about 153,000, so bakery-wide's correctness is proved with
  every law of its certificate kernel-checked (980 s, 53 million heartbeats
  over all its laws, each within the 10,000,000 default); mafia's init:ready
  laws in under 300,000 each, its two certificates kernel-checked (36 s).
  `clj-model-comprehension-test` runs each form against Jolt over vectors,
  lists, lazy seqs and hash sets (empty, a singleton, 2 to 20 elements), and
  checks the no-claim cases; `clj-model-init-forms-test` has the kernel check
  true laws about these forms and refuse false ones.
- **Records are open:** writ reads a record type `{:k T …}` as open (README,
  Records): a map with keys the record does not name conforms to it, and so
  does one whose keys come in any order. A law's theorem covers every such
  value, not only the closed ones in key order that writ's generator once drew
  alone. A record case of a law is `(open* m r)` (`translate/open-head`), the
  model op `CljM.openRec` (`clj_model.clj`, `open-record-forms`): the named
  entries of the map `m` the case builds, then the entries of `r`, a parameter
  that is any `CljM.V` (codec `CljM.encV`, the identity), with every key of the
  record dropped from them (`CljM.dropAll`, a `CljM.dropK k` per key: the
  entries whose key is not `=` to k by the model's key test, which answers for
  every key when k is a keyword: a scalar's `=` with a record is false, as on
  Jolt, where it was once no claim and so dropped a key that is a record from
  the others, leaving such maps out), in a `CljM.V.vumap`, whose order the
  model does not claim. A map that conforms to the record holds each key the record
  names among those named entries or not at all (an `(Opt T)` key absent:
  writ's check of the type refuses `{:a "x"}` for `{:a (Opt Int)}`, and takes
  `{:a nil}` and `{}`), so its other entries hold none of the record's keys,
  and every open record is one for some `r` (a map of its other entries), so
  the theorem covers them all; `r` may also repeat a key the record does not
  name, or be no map at all (its entries are then none), values no map has,
  over which the law must hold too, a stronger claim. Inside a collection, and
  for a record of 9 or more keys, the value codec of `[:record fields]`
  (`boundary/record-codec`) is the same: the fields, then a last `CljM.V` part
  whose entries, the record's keys dropped, are the others, in a `vumap`. An
  `(Opt T)` field's entry is a match on its part whose two arms both end in the
  entries after it, named once by a `let` (`boundary/record-entry`), so the
  encoder is linear in its fields, not 2^n copies of its tail (writ-c7d.176);
  the let is zeta-reduced by the kernel, so the encoding is the one the match
  with its tail inlined denotes. So a
  law that reads or changes only a record's named keys (`get`, `assoc`,
  `dissoc`, `update`, destructuring), an `(Opt T)` key it lacks among them, is
  checked: the proof by reduction (`writ.lean.clj-model.split`, untrusted)
  steps a lookup, assoc or dissoc through the other entries by kernel-checked
  lemmas over the model's own ops (`writ.lean.clj-model.open`: a key dropped
  from a chain is absent from it, an absent key's lookup, assoc and dissoc on
  a chain and on a chain appended to another), which hold of every chain and
  so claim nothing the model does not. A keyword the record does not name
  may be among the other entries or not; a keyword compares with every key
  (`CljM.keq_kw`), so on a chain (`CljM.chainQ`, true of a `dropK` of one
  and kept by the ops below) its lookup, assoc and dissoc answer, with the
  total ops `CljM.findKw`, `CljM.assocKw` and `CljM.dissocKw`, and a lookup
  past another keyword's assoc, dissoc or drop is that of the chain under it;
  a lookup the other entries decide is cased, absent or some value the proof
  knows nothing of, the case's equation kept for the same lookup again. So
  `(assoc m :drawer x)` of an order is a map and `(:c (assoc m :c x))` is x,
  but `(nil? (:c m))` and `(= (dissoc (assoc m :c x) :c) (dissoc m :c))` (a
  NaN among the others is unequal to itself) are not checked. Only an op whose walk reaches the
  other entries is stepped so: one that finds its key among the named entries,
  or walks a map that holds open records only in its values, is left to
  reduction. A law that counts, compares or iterates
  the whole
  map is checked only if it holds whatever other entries the map has: the
  model's `=`, `count`, `keys` and the rest do not reduce past the unknown
  entries, and a proof stuck there is refused at once (`:open-record`) rather
  than handed to the default script. A count is the named entries' plus the
  others', so `(<= 2 (count m))` over `{:a Int :b Int}` is checked and `(= 2
  (count m))` is not. `(= m m)` of one local is true (`CljM.eqSelf`): it is one
  object, which Jolt's `=` finds equal to itself by identity whatever it holds,
  unless it is a number (a NaN is not); but `(= (assoc m :a x) (assoc m :a
  x))` is two maps, equal only if their other entries are, and a NaN among
  them is not, on Jolt, so it is not checked. A defrecord's `map->R` of such a
  map (a record-type's values, `CljM.mapToRec`) is a record of its fields, read
  from the map, and of the map's entries with the fields dropped; no op of the
  model reads the order of a record's entries (seq, keys and vals answer none
  on one, `=` compares them as a set), so a record's `assoc` answers whatever
  its size. A closed record is a refinement
  `(refine R (Closed {:k T …}))` (`writ.spec/refine`): its predicate is
  `(writ.spec/closed? x #{:k …})`, which writ's check of the type (`writ.spec.prop`)
  tests, so a map with other keys is no value of it. Only for such a refinement
  (`laws/closed-record`: the conjunct names exactly the record's keys) does
  the law route read the record closed, `(open* m nil)`, the named entries
  alone, still in a `vumap`; the conjunct is then true of every case and is
  left out, the rest of the predicate stays a hypothesis. The tester agrees:
  a law's draws (`writ.spec.laws`, `writ.spec.gen/*other-keys*`) now and then
  give a record one or two keys it does not name, about one record in
  five (one value in four gets any, and then three of its records in
  four, so a value of many records is as often drawn plain), at any depth of the value (`writ.spec.gen/with-other-keys`): a
  record's fields, the elements of a Vec, List, Set or Tuple, a Map's keys
  and values, an Opt's or an Or's value, a data value's fields, and a
  refinement's value, a record-type's included, and the records inside it,
  and the records a drawn fn returns. A law that searches or samples the
  runs from its values (`no-deadlock?`, `env-takes?`, `pattern-holds?`,
  `holds-from?`, `holds-on-runs?`) draws its other keys, in about one
  record in six, from a pool of five fixed by the law's seed and name
  (`writ.spec.gen/search-pool`): `:writ.spec/other` holding 0, holding a
  NaN, and three draws of any key holding any value, as above. Each
  distinct start costs a search of its own, up to its budget where the
  states never end, and the wide draws took a quint state's deadlock law
  from one search to a budget per trial; the pool keeps the distinct
  starts as few as the small integers it replaced did (writ-c7d.125:
  before, a NaN or a nested value never reached a search). A cache of
  searches by start with its other keys left out would lose soundness, a
  search's verdict may read them. The caches of searches by start
  (`behaviour-run/env-search`, `liveness/search` and `graph-of`) key the
  start by `state-search/exact-key`: a NaN the same as a NaN, so a start
  holding one is met again (by =, never; action-credits-unguarded's
  deadlock law went from 72 to 262 seconds before this), and a vector
  apart from a list or a seq, a record from a map, -0.0 from 0.0, which
  = takes for one value though a step may tell them apart, so a search
  was reused for a start it was not made from. Drawing none would lose
  action-concurrent-transitions' deadlock, which a fourth machine makes
  (its halt reads every machine). The
  key is most often `:writ.spec/other`, else a keyword, a string or an
  integer, never one the record names; its value is any value
  (`writ.spec.gen/any-value`), as the kernel's open record has any value
  among its others: a NaN often, the infinities, nil, booleans, the empty
  collections, scalars of every kind, small nested vectors, lists, sets,
  maps and records, and NaNs and infinities inside them; no fns, which
  `CljM.V` has none of (`clj-model-values-test` checks the codec takes
  every value drawn, and `writ.lean.clj-model/encode` now writes a NaN as
  `0.0 / 0.0` and an infinity as `1.0 / 0.0`, its negation for -Inf;
  `writ.lean.clj-model.literal/shared!` still refuses them, so a law's
  literal NaN is not taken to the kernel). Before, the value was a small integer, so a
  law false only where another key holds a NaN, `(= (dissoc (assoc o :k x)
  :k) (dissoc o :k))`, was tested where the kernel refused it
  (writ-c7d.102). A frame's law, the step's `changes` (`writ.spec.graph/frame-test`,
  `writ.spec.behaviour-vars/var-frame-test`), now compares with
  `writ.spec/same`, `=` with a NaN the same as itself, so a step that
  passes on such a NaN untouched keeps its frame, as the frame means. So do
  writ.family's laws (`writ.family`: a lens's get-put, put-get and put-put,
  a combiner's associative, identities and commutative, idempotent, and
  `inverse`'s round trips; `writ.spec/lawful`'s docstring says so), which
  compare the values two calls build, and an
  action property's view kept (`writ.spec.action-proof/same-form`, the
  search's `writ.spec.action/step-ok-fn` and `writ.spec.action-live/goal-fn`):
  with `=` a lens over an open record holding a NaN, or a law over a
  `Double!`, was false where its code is right, and a `⟨A⟩_v` step that left
  a NaN in the view as it was counted as a change, which could pass a false
  `□◇⟨A⟩_v` (writ-c7d.120, .123). The model has `same`: `CljM.sameV`
  (`writ.lean.clj-model`) is `CljM.sameF`, built by the same `eqF-form` as
  `CljM.eqF` (which is unchanged, so `=`'s proofs cost what they did; one
  `eqF` with more modes took signup's `fetch-profile:found:changes` past its
  budget), and differs from it only for a double (`CljM.sameDouble`: equal by `Float.beq`, or both NaN,
  NaN being the one double not `Float.beq` to itself), a map (compared
  with any map or record of as many entries, each found by its key, as
  `writ.prove.term/same` asks `map?` and not the class) and a record (read
  as such a map). A set compares as `=` does, its elements by the hashed
  mode, where a double is no claim, as `same` takes `=` of sets. The
  translator reads `writ.spec/same` (and `writ.spec.surface/same`,
  `writ.prove.term/same`) as `CljM.sameV` wherever a law calls it;
  `clj-model-same-test` checks it against Jolt's `same` on a grid of NaN,
  the infinities and zeros, alone and in vectors, lists, seqs, maps (value
  and key), sets, map entries and records, and that it claims a NaN the
  same as itself where `CljM.eq` claims nothing. Before, the kernel route
  rewrote an asserted `same` to `=` (`asserted-same`, removed), sound since
  `=` implies `same` but never checked over a value that may be a NaN, and
  refused a `same` it denied or tested. A Double binder's codec
  (`writ.lean.clj-model.boundary/float-codec`) now installs
  `CljM.encFloat` on first use, off the clock, so a session's first law
  over a Double alone no longer fails on an unknown `CljM.encFloat` (only
  a compound codec installed it before). It is not in the base session:
  there it made every law that fails to check about 9 seconds slower.
  `writ.prove.term/same` looked a map's key up with `contains?` and compared
  sets with `=`, and no lookup finds a NaN, so a copy of `{:name "a" ##NaN 1}`
  was not the same as itself, against its doc and the README, and the lens
  laws writ proved were false of it (writ-c7d.126). Now a key or element
  that no lookup finds is sought by `same` among the other's, so `same` is
  reflexive on every finite value (`prove_nan_test`).
  A `same` over an open record's other entries (writ-c7d.126): the translator
  reads `writ.spec/same` as `CljM.sameS`, which answers true at once where
  `CljM.sameId` holds and is `CljM.sameV` elsewhere. `CljM.sameId a b` is
  structural: a and b the same term, constructor for constructor, a double
  compared as `same` compares two (`Float.beq`, or both NaN), false on a seq
  of unknown order (two of them may be one encoding in two orders) and on an
  infinite seq. Its soundness is trusted, not proved: the encoding is a
  function of the value and `same` is reflexive on a finite one, so two values
  of one encoding are the same; `clj-model-same-test` checks on a grid (NaN
  keys, NaN in sets and vectors, the zeros as keys) that `sameId` is true only
  where Jolt's `same` is, and that `sameS` agrees with it where it answers.
  `CljM.sameId_self` (writ.lean.clj-model.open, kernel-checked by induction)
  proves `sameId a a` of every `CljM.plain a`, a value with no seq of unknown
  order and no infinite seq. A law that compares two records built from one,
  a lens's get-put or put-put or a `:changes` frame, needs the record's other
  entries plain, which the model cannot show of an arbitrary `r`: such a law,
  when its first attempt stops on the other entries, is tried again with
  `(plain-rest* r ks)` (`CljM.plainRest`, the other entries plain) as a
  hypothesis of its model, and its outcome says so (`:assumes`, in the kernel
  entry, the report's "checked assuming" line and the bundle's kernel
  evidence, where `writ.bundle.kernel/verify` returns it as
  `:kernel-assumes`). The claim is weaker than one over every open record: it
  says nothing of a record that holds `(repeat 1)` or a seq of unknown order
  under another key, which writ's generator never draws. A law checked under
  it is not given to a model check's certificate. The split
  (`writ.lean.clj-model.split`, untrusted) keeps `sameId` folded: one term on
  both sides (defeq) is rewritten by `CljM.sameId_self`, its plainness stepped
  through the containers by rfl lemmas (`CljM.plain_ventry` …) and through the
  ops on the other entries by lemmas that keep it (`CljM.plain_dropK`,
  `_appendE`, `_assocKw`, `_dissocKw`) down to the hypothesis; a keyword put
  in and taken out again, or put in twice, is the one op
  (`CljM.dissocKw_assocKw`, `CljM.assocKw_assocKw`); any other pair is one
  Bool split, whose false branch is the model's `same` as before. A search over a behaviour's states
  (`writ.spec.state-search`, `writ.spec.model-search/state-key`) tells
  states apart as code can, not by = (writ-c7d.128). = takes a vector
  for a list, a sorted map for a hash map, 1 for 1N and -0.0 for 0.0, and
  a step may tell each pair apart (`conj`, `sorted?`, `class`, `str`): a
  state reached second in the other form was taken for the first and
  never explored, so a search could say an invariant holds that a step
  from it breaks (`conj-end-spec`: `conj` onto a list puts 2 first). A
  search now meets states by = and then checks each one met again with
  `state-search/exact=`, which tells those pairs apart and takes a part
  both share as the same at once; a state = to one seen but told apart
  from it is keyed by its `exact-key` in a record no spec's value is. A
  state seen for the first time costs what it did; a state keyed by a
  walk of its own (an exact key for every state) took quint-values'
  search, whose state grows a vector and a set each step, past eight
  minutes from ten seconds. A search from a start holding a NaN still
  keys its states `nan-free`, a NaN the same as a NaN; a NaN a step makes
  from a start without one is not met again, and the search runs to its
  bound (open, not a verdict). `model-search/state-key` keys a number by
  its class and printed form, so -0.0 is not 0.0, and a list apart from
  another seq. Inside `model-search/explore` (`with-state-keys`) state-key
  keeps the key of each collection it has keyed, by identity: a step that
  changes one var shares the rest of the state with the state before, and
  keying each successor anew sorted every set in it again, 20 ms a state of
  quint's Tendermint (writ-c7d.146). The key returned is the one state-key
  computed for that very collection, so no two states are keyed alike that
  were not before. `model-search/graph-of` numbers the states by depth and
  then by printed key, as before, but sorts one depth at a time, so it
  holds one layer's printed keys and not every state's: at about 180000 states
  of quint's Tendermint the printed keys alone filled a 4 GB heap
  (writ-c7d.151). The order is the same, so every id is.
  The liveness graphs (`liveness/state-graph`, `model-graph`, and the
  lasso search over a model check's graph, `action-live-model`) take a
  state's value as its node, looked up by =: a graph where two states the
  search told apart are one value is not searched (the property is
  open), as the moves of one would stand for both; and each node is made
  once, so a node holding a NaN, = only to itself, is found again (before,
  a move's target was a new vector, and its moves were never found). A refinement's generator is built with the
  spec's types, apart from a law's draws, so the key is put in after the
  value is drawn, and only where the refinement's predicate still holds of
  it: with the key at the refinement's own record, else only deeper (a
  Closed record gets none of its own), else as drawn. Before, only a law's
  own record and the top of a refined one got it, so a record nested in a
  refinement's fields never did (writ-c7d.69). A type that can hold no
  record keeps its draws as they were. So a law that holds only of
  closed records fails there too.
  A refinement's generator (`writ.spec.fit/fitting`) also meets a
  conjunct on counts: `(= (count (:a x)) (count (:b x)))` cuts both
  vectors to the shorter, `(< (:i x) (count (:a x)))` takes `:i` modulo
  the count. It adds no field and the predicate still judges each value,
  so it only finds values a filter would starve on (a ring of any size,
  writ-c7d.36).
  A record's Keyword or String field is drawn now and then from the
  literals the code tests that key against (`writ.spec.fit/field-literals`,
  `field-strings`), a local `{:keys [k]}` binds read as the key `:k`; and
  a keyword the code uses only as syntax (a destructuring map's `:keys`
  or `:as`, a cond's `:else`) is no longer among the keywords a law
  draws (`code-seeds`). This only chooses which values are drawn.
- **Any is any value:** a law's binder of type `Any` or `Any!`, and an `Any`
  inside a collection or a record, is a parameter of `CljM.AnyV`, a
  `CljM.V` in a type of its own (`boundary/value-poly-forms`), encoded by
  `CljM.encAny`: `CljM.wfAny 0 v`, which keeps v but makes `vnil` of each
  part of it that is no value (a bare chain cell, a `vrep`, a collection
  whose items are no chain), so the model's ops answer on every encoding.
  It is the identity on the encoding of every Clojure value
  (`clj-model-values-test` checks writ's draws of Any and Any! and a grid
  of NaN, the infinities, -0.0, nil, records, maps of 9 or more entries
  and nested collections, NaN deep inside them). writ draws of `Any` any
  data value, `writ.spec.gen/any-value`: nil, booleans, numbers, chars,
  strings, keywords, symbols, vectors, lists, sets, maps and records at
  any depth, no NaN (`Any!`: NaN too). Before, it drew integers, strings,
  keywords and vectors of integers, and the codec was a union of those
  (writ-c7d.124). The kernel's `Any` takes in a NaN as well, a stronger
  claim, so a law over `Any` false only at a NaN is not checked: no
  hypothesis says a value holds none, since the model's `=` makes no
  claim of a set holding a double, so `(= x x)` is not true of every
  NaN-free value. Neither holds a fn: `CljM.V` has none, so no encoding
  could be one, and a fn's equality is its identity, which an encoding
  cannot carry; writ draws none, and its prover takes `fn?` to be false
  of a value of `Any`, so a law over `Any` says nothing of fns (README,
  Types). The proof by reduction cases a value of `Any` by constructor,
  and its parts again (`split/split-local`), where an open record's other
  entries, a bare `CljM.V`, are never cased. A type predicate of the
  model (`pred`) is false of a record where it was no claim, as on Jolt
  (`keyword?`, `vector?` and the rest of `(->R 1)` are false; `map?`,
  `coll?` and `record?` true), so a law that asks what kind an `Any`
  value is meets a record and is still checked.
- **Vectors of unknown length, ranges of symbolic size (writ-c7d.90):**
  `(range a b s)` is claimed up to 2147483647 elements, past them it is no
  claim. The bound was 100000; it is there for cost, not for meaning: the
  contract test draws `(range Long/MAX_VALUE)`, which would take the model as
  long as Jolt to build, and no Jolt vector holds 2^31 elements
  (`host/chez/collections.ss`), while `nth`, `assoc` and the other int-indexed
  ops throw past int range. So a law over a vector's indices, `(range (count
  v))`, is checked under `(<= (count v) 2147483647)`, stated in the law (or a
  refinement, as ewd840-n's Typed does), never assumed: without it the range of
  a longer vector is no claim and the law is not checked. `CljM.assocN` now
  cases the vector first, so `assoc` at index n of a vector of unknown length
  computes (`CljM.assocN_lchain`), and `assocN0` is gone. A choice of literals,
  `(Or :white :black)`, crosses as an enumeration whose constructors encode as
  the literals (`boundary/lits-codec`, `[:lits …]`), and `writ.spec/closed?`
  is modelled by its definition. New lemmas, each proved in the kernel, none an
  axiom (`writ.lean.clj-model.lists`): `every?`/`some` over a chain as
  `List.all`/`List.any` (`everyC_lchain`, `allL_split`, …), an index of a list
  (`CljM.idx`, `idx_map`, `idx_set`, `idx_some_lt`, `length_set`), `every?`
  and `some` as a statement of each index (`all_idx`, `any_idx`, `all_false`,
  `any_false`), and the k-th element of a range (`idx_rangeL`,
  `oall_rangeLP`, `oany_range0P` and the rest). `clj-model-values-test`
  checks assoc, range, the literal codec and `closed?` against Jolt; the
  kernel refuses an every? over one index too many and a step moving
  ewd840-n's token one past the last node.
- **Tactics added, untrusted:** `clj_model_pointwise` (an `every?` or `some`
  the simp set could not answer restated index by index, then split and
  closed as the default script does) and `clj_model_split_idx` (cases a closed
  lookup `CljM.idx xs k` of a list variable, and the value when it is a choice
  of literals) only make proof terms; the kernel checks them. `split_ifs` now
  finds an `if` inside a hypothesis's ∀ (a reverted hypothesis, as Mathlib's
  `findIfToSplit?` walks every subterm), which lets more laws split, and no
  longer splits a Bool an earlier split decided (`hc : b = true`): simp does
  not rewrite b inside `decide`'s argument, so `repeat split_ifs` split it
  again forever and a false law over a fn ran out of budget instead of
  failing its script. It is a tactic and untrusted as well. `clj_model_pointwise`
  runs only on a goal that states an `every?` or `some`.
- **Tactic added, untrusted: `clj_model_total`** (`writ.lean.clj-model.total`).
  The default script now tries it on each goal before splitting every `if`. It
  proves the model answers by walking the term once: a bind of a value
  reduces, a bind of an `if` goes into its branches, an `if` whose condition
  simp or omega decides takes that branch alone, and only an undecided
  condition, an `Option` read by index or an enumeration is split. It only
  makes proof terms, and the kernel checks them; where it fails the old split
  loop runs as before. Its lemmas (`ans_cond`, `ans_ite`, `ans_opt`,
  `ans_bind_allL`, `ans_bind_ite`, `truthy_and`, `bool_absurd`,
  `all_range0_of` and the rest) are kernel theorems, none an axiom, installed
  with the library; `clj_model_total_test` checks each is a theorem whose
  axioms are at most propext, Quot.sound and Classical.choice, and that a
  model which throws on a branch, reads past a vector's end or builds a range
  past 2^31-1 is refused. `simp-expr-in-goal` (`writ.lean.tactic.simp`,
  `writ.lean.core`) simps a term in a goal's context and returns the
  equation, for the tactic's own use. Of ewd840-n's 14 obligations, the
  `keep` obligations `finish` (about 58,000 heartbeats), `pass-token` (8.5
  million), `deactivate` (3.9 million) and `send-msg` (6.9 million) and
  `enabled::done` (under 1,000) are checked in the 10,000,000 default;
  `keep:initiate-probe` and `enabled:system` run past it, `rank:system:finish`
  fails its script at 5.5 million, and the six other `rank` and `fair`
  obligations grow past 10 GB of memory in the first simp, before any
  split, on main as on this change
  (writ-c7d.90's notes, writ-c7d.131). They are left not checked rather than
  the default raised.
- **Tactic changed, untrusted: `clj_model_total` steps `=` at a state's size**
  (writ-c7d.155, writ-c7d.169). Its lemmas moved to
  `writ.lean.clj-model.total-lemmas` and its pure term helpers to
  `writ.lean.clj-model.total-terms`. An `=` whose fuel is two states' sizes
  is argued at a local n plus a numeral below the fuel (`CljM.ans_fuel`) and
  stepped by per-shape lemmas proved by rfl (`CljM.eqF_umap0`,
  `eqF_sub_entry`, `eqF_mem_entry`, `eqF_vec0`, ...); a vector's `=` by
  `CljM.eqF_chain_refl`, `eqF_chain_set` and `eqF_chain_some`, which ask
  `CljM.eqTotV` of every element: no double, so no claim about a NaN, whose
  `=` the model leaves unanswered as Jolt's `(= ##NaN ##NaN)` is false. All
  are kernel theorems on the standard axioms. ewd840-n `enabled:system` is
  checked at about 6.0 million heartbeats.
- **Not proved, tested:** that the model is faithful to Jolt; that the
  translator (`writ.lean.clj-model.translate`, `.callees`) turns the target's
  source into the model correctly; and that `writ.lean.clj-model.laws` turns the
  law into the right Clojure function and covers its types' representations
  (an `=>` whose hypothesis is false holds, a refinement's predicate is a
  hypothesis). The model and translator are checked against Jolt by kernel
  evaluation (`writ.lean.clj-model-test`, `-contract-test`, `-colls-test` and
  the rest), on chosen and random values, and the law route by
  `writ.lean.clj-model-laws-test`; none of it is proved. Where the model makes
  no claim it answers `none`, and a law that would need such a case is not
  checked, but a wrong `some` in the model, or a wrong translation, would make a
  wrong law checked. The model's claims are about Jolt, not the JVM (Jolt's boxed
  arithmetic promotes past long range).
- **Untrusted:** the tactics and the model's proof script, the proof by
  reduction split at stuck decisions (`writ.lean.clj-model.split`), and the
  export writer `writ.lean.export`. They only produce terms; the kernel checks them.
- **The budget** (`:max-heartbeats` a law, default 10,000,000) is counted in
  heartbeats, as Lean's `maxHeartbeats`, and bounds every part of an attempt, so
  a law stops at the same point on any machine and its verdict does not depend
  on the hardware or the load. `writ.lean.config/with-limits` binds one count for
  the meta layer and hands it to the kernel (`writ.kernel.budget/*heartbeats*`),
  as Lean's elaborator hands its limit to `Kernel.addDecl`. The kernel spends a
  heartbeat (`check-system!`, Lean's `check_system`) at every step of whnf and
  definitional equality (`check-fuel!`) and every inference step; the meta layer
  does the same in its whnf steps, `is-def-eq`, simp's loop and omega's work
  (`config/check-system!`), and before each tactic and each whnf. Each
  traversal of a term, the kernel's or the meta layer's (instantiation,
  abstraction, lifting, universe instantiation and structural equality in
  `writ.kernel.expr`), also spends one heartbeat for every 64 nodes it walks
  (`writ.kernel.budget/charge!`), so a step over a large term costs in
  proportion to its size, as Lean's heartbeats count allocations. Past the last
  heartbeat the check throws (`{:kernel/error :heartbeats}` in the kernel)
  without a verdict, so nothing is admitted, and so does every heartbeat after,
  so a search that catches a failure and tries again stops too. A law past its
  budget is `:not-checked` with reason `:budget` (or `:open-record`, when an open
  record is what the script failed on), never checked. The default leaves the
  slowest laws the suite checks room to spare: signup's
  `fetch-profile:found:changes` about 2.57 million heartbeats, ewd840's
  `keep:system:send-msg` 1.86 million, `map-throws-` and
  `mapv-throws-on-a-negative` 1.56 million, quint lock's `request` and `enter`
  1.26 million; a spec's composition spends under 100,000. The law with the
  largest terms, account-spec's `account:open:withdraw:refused`, spends 6.16
  million: 4.79 million in steps and 1.38 million in its traversals. On a laptop
  a heartbeat is 8 to 25 µs whatever the size of the terms (writ-3b9: counted in
  steps alone, a check over large terms was stopped by the clock, not the count).
- **The safety stop** (`:timeout-ms` a law, default 10 minutes) is wall-clock
  time, for work the heartbeats do not count. On every 1024th heartbeat the
  kernel and the meta layer read the clock: past the deadline the check throws
  (`{:kernel/error :deadline}` in the kernel). A law stopped by it is
  `:not-checked` with reason `:timeout`, told apart from `:budget` because,
  unlike it, it depends on the machine.
- Work off the clock (`config/off-the-clock`) spends neither: the session's base
  (Init, the model, codecs and lemma library), the lemmas of the model's ops and
  of a spec's own, the codecs, a callee's model, the throw-mode library, and the
  equations realized for a definition or a matcher. Each is made once, the same
  whichever law needs it first, so a law's heartbeats do not depend on what ran
  before it in the session: mapv-throws-on-a-negative spends the same count in a
  cold session as in a warm one, where before it spent twice as many cold.
  A law's declarations commit to the session only when it is checked
  (`writ.lean.core/atomically`), so a stopped check leaves none, and a build
  another thread commits meanwhile is kept; a check of a spec's laws runs in a
  session of its own, started from the base and dropped after it. The base
  stays as built (writ-c7d.133): the lemmas of the model's ops are made once in
  a store of their own (`lemma-env`, `proof/*shared*`) and copied, checked again
  by the kernel, into a check's env for the ops it uses. Before, the store was
  the base, so each check started with every lemma any earlier check had made
  in its simp set: in a process that checked a few hundred specs, tollgate took
  383s instead of 11s, and a law's heartbeats depended on what ran before it. A law's
  `:heartbeats` are those it spent, `:ms` its wall time and `:charged-ms` the
  part of that charged to the safety stop, without work off the clock. A spec's
  composition (the systems of `writ.lean.reachable`, `.temporal`, `.action` and
  `.action-live`) is built and checked the same way
  (`writ.lean.reachable/budgeted!`): under the `:kernel` options' limits, as
  one build, its shared libraries off the clock, and past them `:not-checked`
  with reason `:budget` or `:timeout`, none of its declarations kept. Neither
  limit makes a check pass: they only ever stop one.
- The pinned changes that came with counting a traversal's size (writ-3b9): the
  heartbeat budget and the safety stop moved from `writ.kernel.reduce` to
  `writ.kernel.budget` (pinned), which `writ.kernel.expr` needs and
  `writ.kernel.reduce` cannot be required by; `check-system!` is unchanged and
  `charge!` is new. `writ.kernel.expr` counts every composite node a traversal
  or comparison visits, cached or not, and charges it when the walk ends; what
  the walk returns is unchanged. `writ.kernel.reduce` and `writ.kernel.tc` call
  the moved `check-system!`. `writ.lean.clj-model/closure-constants` takes a
  `leaf?` predicate, whose declarations it includes but does not walk through:
  `writ.lean.clj-model.proof/user-model-defs` (a producer) stops at the
  session's base, which no modelled function precedes, so it no longer walks
  Init's closure once per declaration (a third of a small law's time,
  uncounted). Without `leaf?` the closure is the one it was.
- writ-c7d.129 and writ-c7d.132 change no pinned code: `src/writ/lean/clj_model.clj`
  loses a comment on `CljM.assocN` that no longer holds (a structural
  definition matching another argument first now gets split equations, so the
  order of its matches is free). Definitions now carry `regular` reducibility
  hints (`writ.lean.core`, unpinned), as Lean gives them; hints only order the
  kernel's unfolding, so they change what a check costs, never what it admits.
- writ-c7d.147: a checker keeps one copy of equal terms in its caches. A long
  reduction rebuilds equal terms over and over, and the caches kept every copy
  (ewd840-spec's init:ready laws held 3+ GB live in one checker). Once a
  checker's caches have stored `writ.kernel.reduce/*share-after*` terms (65536),
  every key and value they hold is replaced by its node in the checker's table
  of shared nodes (`writ.kernel.expr/share`, pinned), and from then on what its
  whnf-core, whnf, unfold, infer and definitional-equality caches store goes
  through the table, and what whnf, whnf-core, unfolding and infer return is
  that copy. A table node is equal to the term it stands for in every field,
  binder names and info, metadata, let non-dependence and projection index
  included (the equality the caches already key on), so every lookup finds
  what it found before, with the same answer; the table compares a node's
  children by identity only because they are table nodes already, and a lookup
  may use a key's table node (`known`) because it is equal to the key. `Expr`
  gains a mutable `shared` field that only speeds this up (a node's table node
  last time, or a table's token on a table node) and is trusted only when it
  names this table; it decides nothing. Only the identity of terms changes,
  which the heartbeat count sees where an identity test cuts a step or
  comparison short: on ewd840-spec's laws the counts move by under 2%, and a
  check whose caches stay below `*share-after*` is unchanged. The caches are not
  bounded. `writ.kernel.share-test` checks that the table keeps apart terms
  that differ in any field, that a sharing checker answers as one without a
  table does, true and false, and that sharing starts with what the caches hold.
  With it, `writ.lean.core/collect-axioms` (outside the pinned base, but what
  a law's axiom check reads) keeps each declaration's axioms instead of walking
  Init's closure for every theorem. A declaration object can sit in
  environments that resolve the names it mentions differently (lemmas are
  copied into each check's environment), so an entry keeps the declaration
  each name resolved to and answers only in an environment that resolves every
  one of them to the same object, each of those an entry that answers there
  too; otherwise the closure is walked again. `writ.lean.collect-axioms-test`
  checks the answers against a full walk, and that one declaration in two
  environments, where a name it uses is a theorem in one and an axiom in the
  other, gets each environment's axioms in either order.
- writ-c7d.157: the proof cache's `writ-version` (`writ.spec.prove`, pinned)
  was a hand list of 46 sources read once per process, so a cached verdict,
  a `:kernel-checked` status among them, outlived an edit in a running REPL
  and any upgrade that changed a file the list left out (the kernel,
  `src/writ/lean/`, the behaviour and action modules and more). It is now
  read on each check from every `.clj`, `.cljc` and data file under `writ/`
  on each classpath root writ is loaded from (found from
  `writ/spec/prove.clj` and `writ/kernel/init.ndjson.gz`), so the Lean Init
  data the kernel and the meta layer read is in it too. Each file counts by
  its name, length, CRC32 and Adler32; the version is the sha256 of that
  list. A file's checksums are kept by its path, size and mtime, so a check
  that changed nothing only stats the files (about 10 ms; 110 ms cold). An
  edit that keeps a file's size and its millisecond mtime is not seen. From
  a jar the jar file is one entry; from any other resource the version reads
  the data files and every loaded writ namespace's source whole. A check
  reads the version once, at its start, and keys what it loads and saves by
  it. The checksums are a key, not a seal: a bundle's sources are still held
  by sha256.
  The meta layer's Init data (`resources/writ/lean/init-attrs.ndjson.gz`,
  `init-instances.tsv.gz`, `init-matchers.ndjson.gz`) is pinned now beside
  the kernel's: the version names them, and a change to them is a change to
  what a cached kernel verdict was reached with, though the kernel still
  checks whatever the meta layer makes of them.
  With it, every print that becomes a key, a name or a file goes through
  `writ.hash/pr-full`, which ignores `*print-length*` and `*print-level*`.
  A REPL usually sets them, and a truncated print made two values one: the
  proof cache's law keys (so a proof found with one lemma list could be
  taken for another), the version itself, a bundle's content id and
  canonical text (`writ.canonical`), the names of the data types, codecs and
  literals the Clojure model declares (`writ.lean.clj-model.boundary`,
  `.literal`, whose sha256 names a declaration), obligation names
  (`writ.spec.model-states`), and the bundle, record, kernel evidence,
  trials cache and recorded traces written to disk (`writ.spec.check`,
  `.trials`, `.recorded`, `writ.run`). Outside a REPL nothing prints
  differently.
- writ-c7d.160: `writ.kernel.tc/def-eq-args?`, the arguments check lazy delta
  makes before it unfolds two applications of the same definition, compares
  them first to last; Lean's is_def_eq_args goes last to first. Each pair must
  be definitionally equal either way, and it stops at the first that is not,
  so what it answers is unchanged; only the order of the work is. On a model's
  `Option.bind m k` against a bind of another `m` (simp leaves such a gap where
  a rfl lemma or a reduction turned `bind (some x) k` into `k x`), the m's
  differ at once, while comparing the continuations first walked them all the
  way down, misaligned, and again after each unfolding: exponential in the
  depth. quint-lock's request:vars spent 9M of its 10M heartbeats and 3.9 GB in
  that one check; it now takes 330k. `writ.kernel.tc-test` checks a chain of
  binds of depth 16 in under 2000 heartbeats, and that the same shape not equal
  is refused.
- writ-c7d.158, .104, .134, .135, .79, .57: model gaps, each checked against
  Jolt on a grid. `CljM.quot` (`writ.lean.clj-model`) is `Int.tdiv`: quot
  rounds toward zero, and Jolt promotes `(quot Long/MIN_VALUE -1)` to a
  BigInt, as the model's `Int` is; a zero divisor (Jolt throws) and a double
  operand (Jolt gives a double) are no claim, as for `mod` and `rem`
  (`clj-model-test`). With it bin-search's progress certificate is the
  kernel's, not the composition alone. A set literal with computed elements,
  `#{b (inc b)}`, is `CljM.setLit` (`.colls`, the translator): Jolt throws
  Duplicate key when two elements are equal by `=`, so it claims only
  distinct ones (`dedupO false`), in an order it does not state.
  `(contains? (set xs) k)` is `CljM.memSet`: k equal by `CljM.keq` to one of
  xs's elements (`memC`), true whatever their order or duplicates, false only
  when it equals none; `(set xs)` itself claims nothing when two of its
  elements cannot be told apart (two doubles), and `contains?` of it then
  claimed nothing either. An open record of 9+ keys whose fields have at most
  `max-cases` cases together is read as a smaller one is (`.laws`,
  `record-cases`): its named entries, then a parameter of its own for the
  others, in a `vumap` whose order is not claimed (a hash map's is not known
  either), so the plain-rest premise applies to it; a larger or closed one
  keeps the value codec. The proof producers (`.open`, `.split`, unpinned):
  find's entry chain `CljM.findEC` gets the lemmas find has (its step at an
  entry, an absent key, `findEC_kw` for a keyword the record does not name),
  and split closes a branch where a String parameter equals two different
  literals, or one and not, by `decide`.
- writ-c7d.164: a check's own declarations no longer stay in the process.
  `writ.lean.core/collect-axioms` kept each declaration it walked, and what
  it names, in process-wide caches until 200,000 entries, so every check's
  models and theorems, proof terms and all, stayed live: a process checking
  spec after spec with the kernel kept 250 MB of them after four action
  specs, and 8 MB more each time it checked action-conditional-spec again.
  `check-laws` (`.laws`, pinned) now binds `*declaration-scope*`: only
  base-env's and lemma-env's declarations, which every check shares, go to the
  process caches, and the check's own go with it. What collect-axioms answers
  is unchanged (`collect-axioms-test`); `check-memory-test` holds a check to
  leaving none of its declarations behind.
- writ-c7d.167: a model search's store keeps each state once. `state-search`
  (pinned) gives a state seen again the key it was stored under, not a fresh
  copy, and with `:keyed-moves?` keeps a state's moves as positions and that
  key, with no `:succs`; `:stored` is called on each state as it is stored.
  `model-search` (pinned) stages the keys of each state's successors and keeps
  only the stored states', reads ids off the moves' keys instead of keying
  every move's state again, and builds `:path` and `:chain` over id vectors,
  so the graph explore returns holds none of the search's store.
  `graph-of` orders a layer by `printed-compare`, the order of the keys'
  printed forms (`keys-sort-as-their-printed-forms` checks it against
  `sort-by pr-str`), printing only the leaves where two keys differ. States,
  ids, edges, moves, runs and chains are byte for byte what they were
  (`model-search-store-test`, twelve searches). Tendermint n4_f1's first
  5000 states within rounds 0 and 1 kept 11.2 KB a state after explore, 3.9
  KB now, and 11.5 KB a state at the search's end, 6.6 KB now. `vars/refs-of`
  (pinned) loads the target first: resolved before it was loaded, a spec's
  vars were none, and a model search ran the steps with no vars set and read
  none back, so a spec namespace that did not require its target got wrong
  states on its first search. `model-check` takes `:timeout-ms`, passed to the
  search as `:max-heartbeats` is (`writ.spec`, `model-check`, pinned).

A bundle written with `:kernel` names its kernel evidence, a file beside it
(`<bundle>.kernel.edn`: the checked theorems and every declaration beyond Init
they use as a lean4export export, and per law its theorems, models and codecs),
by the sha256 of the file's bytes and the laws it checks, in its `:kernel`; the
bundle's id covers that reference. `writ.bundle/verify` refuses a file whose
sha256 is not the one named, or whose laws are not the ones named, and then has
`writ.bundle.kernel` (pinned) admit it again with `writ.kernel` on top of Init,
refuse any axiom, quotient, unsafe or partial declaration in it, and hold each
theorem's statement to the conformance statement of its model and codecs, and
each model check certificate it records to its statements (above). When
the file is missing, no law is reported kernel-checked (`:kernel-unverified`
says why); the rest of the bundle still replays. It does not re-run the
translator: that the model definitions carried are the law and the code is
re-established only by checking the spec again from its sources.

A check with `{:synthesize true}` first runs `writ.spec.synthesis`, listed
under `:outside` as a producer: it searches for a strengthening of each
invariant that is not inductive (`writ.spec.updr`, UPDR over the enumerated
states) and a rank for each temporal property without one
(`writ.spec.rank-search`), and puts what it finds in the spec the check runs,
as if the spec gave it. Nothing it finds is a verdict: the strengthening is an
ordinary `:by` (now also a map of positions to predicates, read by the pinned
`behaviour-induction/by-preds`), the rank an ordinary `:rank`, and both are
proved by the same obligations and kernel route as written ones. A search
that misses a strengthening or a rank costs only a verdict that stays
`:not-inductive` or `:tested`. The pinned changes that came with it: `writ.spec`
reads a `:by` map, `writ.spec.liveness-forms` takes `:within` and `:invariant`
without `:rank` (the region of a rank the search finds), and
`writ.spec.check`, `writ.spec.behaviour-induction` and
`writ.spec.liveness-rank` report `:synthesized`. The rank search runs past
an entry position as the proof does, and finds SF1's `:enable-rank` too;
`writ.spec.liveness-rank/synthesis-text` names it in the rank to paste.

Pinning a namespace means any change there gets an explicit trust review, even
when the changed function is an untrusted search helper sharing the file.

A set of closed records (writ-c7d.168, the message sets of quint's Tendermint) is a
type a law takes: `writ.lean.clj-model.laws/keyed` accepts a closed record whose
fields are all required and each a key type, and `boundary`'s record codec gives it
the conjunction of its fields' equalities, as a tuple's. The hashed mode of
`CljM.eqF` (mode 3, `CljM.keq`, what `contains?`, `conj` and a set's dedup use)
compares two maps as `=` does when both are `CljM.hsafe` (no double, record or
unmodelled value anywhere inside them) and is no claim otherwise; before, it made
no claim on any map. Jolt's hash of a map agrees with `=` on such maps, and the
contract rows `:contains/map-in-set`, `:contains/value-in-set` and
`:conj/map-into-set` check the model against Jolt. `lists.clj` and `maps.clj`
add lemmas (`CljM.memL_split`, `CljM.sfindL_split`,
`CljM.sfind_lchain`, `CljM.memC_lchain`, `CljM.allTruthy_lchain`) the kernel
checks like the others; they add no trust.

`=` on the encodings of a set's elements answers (writ-c7d.171): when a set's codec
is defined, `boundary` has `writ.lean.clj-model.keyed` prove, for each choice of
literals in the element, that its encoding has size 1 and is `CljM.hsafe`, that
`CljM.eqF` (modes 0 and 3) and `CljM.eq` of it against one of its literals or
another encoding of it are `some` of the constructors' equality, and that every
value is one of the literals; for a closed record with an `:eq`, that `CljM.keq` of
two encodings is `some` of that `:eq`. With a few lemmas over lists and `if`s, simp
reduces `conj` and `contains?` on a set of such records to a disjunction of field
equalities. Each is a kernel theorem proved by `cases` or simp, and joins
`clj_model` only in the session that defined the codec. `keyed` is outside the
trusted base as a proof producer is; `boundary`'s change is the call that installs
them, so its hash moved. No claim of the model changes.

A closed record may be keyed by strings or integers (writ-c7d.173, quint's maps over
process names, `(Closed {"p1" T ...})`). `boundary`'s record codec encoded each key as
`CljM.V.vkw` of its printed name past the first char, right for a keyword and wrong
for anything else: `"p1"` and `"q1"` were both `:1`, so a law over a set of such
records was about other maps than writ draws. `boundary/record-key` now encodes a
key as `writ.lean.clj-model/encode` encodes the literal (`vkw`, `vstr`, `vlong`), and
throws on any other key; `laws` refuses a record of other keys as
`:unsupported-type`. `translate`'s `open*` form, which a law builds for a record
binder, takes string and integer keys besides keywords, each its `literal`; a closed
record's other entries are `vnil`, so its value is the map of its entries. Jolt's `=`
and `hash` on string-keyed maps agree in every build order and tell `{"a" 1}` from
`{:a 1}`; the tests in `clj-model-string-records-test` check that a string key and the
keyword of its name are two keys, that a set's record keeps its keys apart, and that
false laws of each shape are refused. `laws/law-fn` also reads a law whose body names
none of its binders as closed: a proof of the body holds at every value of them (an init
step's input, read as an open record, beside a constant Init). `boundary.clj`, `laws.clj` and
`translate.clj` are repinned for these.

A proof namespace's lemmas are kernel-checked as laws are, and the laws after them
cite the ones the kernel checked (writ-x9d.4). `writ.lean.clj-model.laws` (pinned)
takes the lemmas first and tries the ones not checked again while another is
admitted, and hands `writ.lean.clj-model.lemmas` only a lemma the kernel checked,
not under an assumption or in throw mode, and that writ did not refute: a lemma
that failed or was only tested is never cited. `lemmas` is outside the trusted base
as a proof producer: it lifts a fn a lemma speaks of to its declared types (the
boundary's conformance, then `F.eq`, the fn's model at encoded arguments is `some`
of the encoding of `F`, from the decoder's inversion `CljM.dec_inv_*`), has the
lemma's theorem as a hypothesis of a law's proof, and splits the decisions it
leaves. Every theorem it makes is checked by the kernel, the law's conformance
statement is the one it always was, and the law's export carries the lemma's and
the lift's theorems for `writ.bundle.kernel` to admit again. A lemma counts toward
no law in the kernel summary. `laws`' hash moved for this.

A conformance proof installs only the lemmas its script applies: `boundary`'s
`conformance-script` tells `proof/prepare!` (outside the trusted base) whether the model
is recursive, and the open-record lemmas wait for the session's library
(`proof/install-library!`). The statement and its kernel check are unchanged;
`boundary`'s hash moved for the call.

A check's kernel outcome is cached and replayed (writ-x9d.5). `writ.spec.kernel-cache`
(pinned) keeps the last outcome of a spec and target in the proof cache's directory,
`kernel--<spec>--<target>.edn` with the export in it, under the sha256 of what the
outcome depends on: the laws as the kernel reads them (props, statuses, lemmas, and
writ's proofs, which seed the kernel's scripts), the spec's types, the kernel's options,
budget and timeout, a model check's certificates, writ-version (every file of writ: the
model, the translator, the kernel and Init), the trusted base's pins, the Jolt version,
and the defmodel sources; and with the sha256 of the source file of each namespace the
models were read from and of the namespaces those require. A replay is taken only when the
key and every source hash match and the kernel checks it again: each law and lemma it says
is kernel-checked has its theorems in its evidence, in the order the check makes them;
each certificate it says is checked is the evidence's, as the check states it from its
obligations now; and `writ.bundle.kernel/verify` admits the export on top of Init and holds
each theorem and certificate to its statement, as a bundle's verify does. Anything else is
refused and the check runs the kernel as if there were no entry. A not-checked verdict
claims nothing and is taken as stored. A replay rests on what a bundle's verify rests on:
that the export's models are the translation of the laws and the code, which the key stands
for. `laws` now exports the checked lemmas' theorems too (a lemma no law cites was not in
the export) and returns the export, the lemmas and the namespaces it read (`writ.lean.clj-model.sources/read-namespaces`);
`certificate-evidence` is public for the cache to state a certificate's evidence as the check
does. `laws`', `sources`' and `check`'s hashes moved for this.

writ's own proof of a law seeds the kernel's script (writ-x9d.3). When the
default script fails on a law writ proved by generalising a fold's accumulator,
`writ.lean.clj-model.laws` (pinned) tries the scripts `writ.lean.clj-model.hints`
reads from writ's proof summary: the fold argued by its invariant
(`CljM.foldL_inv_long` over a long accumulator, else `CljM.foldL_inv`), each a
kernel theorem proved by induction, the invariant being the law's own
continuation. The summary is only a hint: whatever script it picks, the kernel
checks the proof against the same conformance statement, so a wrong hint costs
time and no verdict. `hints` is outside the trusted base; `laws`' hash moved
again for the call. `laws/split-or-script!` also consults
`writ.lean.clj-model.proof/dispatch-policy` so deep non-recursive closed models
prefer the script (`clj_model_total`) before a bounded `split` fallback; both
routes produce proof terms checked by the kernel against the same conformance
statement (`laws`' hash moved for this dispatch change).

A shell law over fakes (writ-3pl.3) is taken to the kernel by
`writ.spec.fakes`, through the same `check-laws`. It binds
`writ.lean.clj-model.state/*fakes*`, so `state` reads each faked fn from its
fake's source in place of its own: in finding which fns touch the state, in
the state-passing sources it gives, and, for a faked fn that leaves the state
alone, as that fn's source. A kernel-checked shell law therefore says what the
shell does with its fakes in place, which is how the check runs it; that the
fakes are what they stand for is the spec's claim, not the kernel's. The fakes'
sources go into the model's variant name, so a model of a shell fn made with
fakes is never reused without them. A store (`writ.spec/store`, registered by
`surface`) is an atom of the spec's, passed as state like any declared var.
`state`, `fakes`, `writ.spec` (`fake` keeps its fn form, `store`), `surface`
and `report` (the shell law's kernel line) moved hashes for this.

One source reader, variadic policy, and explicit source registry live in
`writ.source` (writ-x9d.7, pinned). `writ.book/read-forms`,
`writ.lean.clj-model.sources/find-source`, and
`writ.lean.clj-model.boundary/model-source` now read through `writ.source`
(with `find-source` and `model-source` routing through `writ.source/var-defn`
so a var without resolvable `:file` metadata, such as a same-name REPL
redefinition, is refused rather than modelled from its classpath file; one
defined at another line than its last top-level definition in that file, by a
`when` or `do` at the top level, after an `in-ns`, or by a file edited since it
was loaded, is an `:error` naming both lines rather than modelled from code that
does not run; a multimethod with a method another namespace replaced is refused;
the prover does not unfold such a fn of a library either
(`writ.spec.fit/lib-pairs`); a `defmodel` source stands only while the var holds
the fn it defined; and
`find-source` passing `{:classpath-only? true}` so non-classpath disk-loaded
files untracked by `kernel-cache` are refused rather than stale-cached)
with `*read-eval*` false and `:read-cond :allow`, returning `{::unreadable
detail}` rather than silently truncating an unreadable file; `writ.book`,
`writ.lower`, `writ.check`, `writ.lean.clj-model.callees`, `sources`, and
`boundary` share one variadic policy (`parse-params`, `defn-arities`: fixed
or well-formed single-arity variadic defns, fixed arities only in multi-arity
defns via `writ.arity` and in multimethods via `writ.multi`, while `index-forms`
retains well-formed multi-arity defns that also include a variadic clause such
as `clojure.set/union` for fixed-arity callee resolution); the kernel route
reads arities, closed multimethods, and defrecord constructors through #59's
readers (`writ.arity`, `writ.multi`, `writ.record`); and `callees` and
`kernel-cache` share `writ.source/registry` for `defmodel` sources. `book`,
`lower`, `check`, `surface`, `static`, `kernel-cache`, `sources`, `callees`,
`boundary`, and `laws` moved hashes for this.

One type-representation table lives in `writ.type-rep` (writ-x9d.8, pinned).
Per-type runtime representations, test.check generators, runtime conformer
predicates, Clojure conformer/shape forms, and kernel codec / value
descriptors are consolidated in `writ.type-rep/base-types` and
`writ.type-rep/compound-types`. `writ.spec.gen`, `writ.spec.prop`,
`writ.spec.interface`, `writ.lean.clj-model.boundary`, and
`writ.lean.clj-model.laws` (`cases`, `value-desc`, `conform-form`) derive from
it, removing the duplicate scalar tables and `laws.clj`'s duplicates of
`writ.spec.prop` (`plain`, `subst`, `refinement`, `data-decl`). `prop`,
`gen`, `interface`, `boundary`, and `laws` moved hashes for this.

One evidence, law-kind, requirement, and reason model lives in `writ.evidence`
(writ-x9d.9, pinned). Each checked law carries a per-law `:evidence` set (a
subset of `#{:test :writ-proof :kernel}`) and an explicit `:kind` from
`writ.evidence/law-kinds` instead of ad-hoc flag inference (removing
`writ.lean.clj-model.laws/keeps-requires?`'s inference over `:guard-law`);
`:require :kernel` is supported at the spec, law, and `check` levels (running
the kernel unless `:kernel false` is set, failing cleanly when kernel evidence
is absent, and pinning `:kernel :required` in proof bundles); and one shared
reason vocabulary (`writ.evidence/reasons`) spans the prover (`:reason-code`), the
kernel route, and spec outcomes (`:unproved-reason`). `bundle`, `family`,
`prove`, `spec`, `termination`, `lean/clj_model/laws`, `spec/action_model`,
`spec/action_proof`, `spec/behaviour`, `spec/behaviour_induction`,
`spec/behaviour_plan`, `spec/behaviour_vars`, `spec/check`, `spec/fakes`,
`spec/fit`, `spec/graph`, `spec/instrument`, `spec/kernel_cache`, `spec/liveness`,
`spec/liveness_rank`, `spec/model_check`, `spec/obligations`, `spec/plan`,
`spec/prove`, `spec/report`, `spec/surface`, and `spec/trials` moved hashes for
this, and `writ.lean.clj-model.reasons` is gone. A law the kernel checked only
under an assumption (its outcome's `:assumes`) has no `:kernel` evidence, meets
neither `:require :kernel` nor a totality requirement (its reason is
`:assumed`), and does not make an
invariant's, model check's or temporal property's obligation proved
(`writ.evidence/kernel-checked?`, `kernel-status`). A spec built on one that asks
for `:kernel` itself runs the kernel on that one too, but under `:kernel false`,
where both fail. A behaviour spec's vars start from the values its target's source
gives them as `writ.source` reads it, in the target's namespace.

Effects-as-values cores driven by `writ.spec.values/drive` (and its alias
`writ.spec/drive`) and recursive callees taking higher-order function arguments
are modelled in the kernel route (writ-3pl.5.1.20 / #218).
`writ.lean.clj-model.sources/writ-modelled` models both `writ.spec.values/drive`
and `writ.spec/drive` by `writ.spec.values/drive`'s exact definition (`:Done`,
`max-steps` 1000 with explicit loop fuel `1001`, 3-element `:Do`, and
malformed-step `:error`), consulted by `sources/find-source`, `callees/source-of`,
and `boundary/model-source` without mutating `writ.source/registry` (keeping
`kernel-cache` keys identical between cold and warm runs). Its malformed-step
error message calls the internal `translate/pr-str-head` (`CljM.prStr` in
`writ.lean.clj-model.colls`), which matches Jolt's `pr-str` on nil, booleans,
longs and BigInts (`N` suffix), strings (Jolt's 7 backslash escapes), keywords,
symbols, vectors, lists, and ordered seqs, and makes no claim (`none`) on any
other value while keeping `clojure.core/pr-str` refused as `:side-effect` in
user code. Recursive callees taking higher-order function arguments (self-
recursive via `recur` or by name, multi-arity, or mutually recursive, including
swapping invariant function arguments) are specialized into finite `CljM.fix<k>`
groups over their value parameters via `writ.lean.clj-model.hof` (pinned) and
`writ.lean.clj-model.translate`; `recur` passes filtered value atoms directly
without double-packing variadic rest parameters, runtime arity selection checks
the complete declaration before group membership (so non-group arities dispatch
outside the group instead of mis-dispatching to a variadic arity or fabricating
throws), sourced recursive members resolve by Var identity rather than bare
lexical names, and recursive calls that change or shadow a function argument, or
pass a function into a variadic rest, are refused.
`writ.lean.clj-model.recursion` and `writ.lean.clj-model.split` (both outside
the trusted base as proof producers) include `F`'s free variables in a recursive
group's context, try pure `weight(x_i) - 1` measures for mutual recursion, and
close negated reflexive equalities `¬(a = a)` by `Eq.refl`. `colls`, `sources`,
`callees`, `boundary`, `translate`, and the new `hof` are pinned for this.

Closing type-blocked and form-blocked kernel-checked laws (writ-3pl.5.1.17):
- **Recursive `data` structural induction (`writ.lean.clj-model.data-ind`):**
  listed under `:outside` as an untrusted proof producer. When a law model
  recurses over a recursive `data` codec, `writ.lean.clj-model.laws` now calls
  `data-ind/prove!` instead of refusing unconditionally; every fuel-independence,
  unfolding, return-shape, equality-reflexivity, and law theorem `data-ind`
  produces is checked by `writ.kernel` on Lean's standard axioms only, and any
  failure refuses cleanly with `:script-failed`.
- **Refinements with `:build` (`fit.clj`, `laws.clj`, `built.clj`):** at
  runtime `writ.spec.prop/conforms?` checks `(and (conforms? Base v tenv) (pred
  v))`, and `fit.clj`'s `built-refine-gen` enforces both `(conforms? Base %
  tenv)` and `pred` on built candidates so a builder returning a value outside
  `Base` can never reach trials. `refinement-drawn!` accepts non-`record-built?`
  `:build` refinements (quantifying soundly over *all* values of `Base`
  satisfying `pred`, never restricting to a non-surjective builder's image) only
  when `Base` passes the positive allowlist of `writ.lean.clj-model.built`
  (`writ.type-rep`'s `:build-base?` scalars `Nat`/`Int`/`Bool`/`String`,
  round-trippable literal types, non-record
  refinements over allowed bases, record maps whose values are allowed, and
  `Opt`/`Or` of allowed types—excluding `Vec`/`Tuple`/`&`/`List`,
  `Keyword`/`Symbol`, `Set`, `Map`/`Index`, `Double`/`Float`, `data`, `Any`,
  `Fn`/`->`, `defrecord`, and any unknown type); and when `Base` contains a
  map/record, `built/refusal` also verifies that the builder
  resolves in `spec-ns` and translates cleanly with its transitive callees and
  inlined `def` constants with zero `CljM.V.vrec` / `CljM.mapToRec` / host
  interop / unmodelled forms, refusing conservatively as `:unsupported-type`
  otherwise.
- **Additional core ops, literals, and source extraction (`clj_model.clj`,
  `colls.clj`, `core_ops.clj`, `literal.clj`, `translate.clj`, `sources.clj`):**
  - `nat-int?`, `pos-int?`, `neg-int?` (`CljM.natIntQ`/`posIntQ`/`negIntQ`) check
    64-bit signed long bounds (`0..Long/MAX_VALUE`, `1..Long/MAX_VALUE`,
    `Long/MIN_VALUE..-1`), returning `false` on BigInts as Jolt does.
  - `abs` (`CljM.abs`) is exact on integers (matching Jolt's BigInt promotion of
    `(abs Long/MIN_VALUE)`) and makes no claim on doubles (matching
    `quot`/`rem`/`mod`, so `CljMR.abs_def` is kernel-proved cleanly).
  - `==` (`CljM.numEq`) compares two integers or two doubles (no claim on mixed
    int/double or non-numbers); `compare` (`CljM.compare`) compares same-kind
    ints, bools, chars, or `nil` (no claim on strings/keywords/doubles or
    incompatible pairs); `seqable?`, `peek`, `pop`, `butlast`, `merge-with`
    (1/2/3 args), computed-key map literals (`CljM.mapLit`), non-finite double
    (`##NaN`/`##Inf`/`##-Inf`) and BigInt literals match Jolt's runtime semantics.
  - `clojure.string/trim` (`CljM.trim`) trims ASCII whitespace (`9..13, 28..32`)
    when `CljM.asciiL` holds and makes no claim (`noneV`) on non-ASCII strings,
    because Jolt trims Unicode whitespace such as `\u2000`.
  - `m/round-trippable-sym?` and `m/round-trippable-kw?` are enforced everywhere
    a symbol or keyword enters `CljM.V.vsym` / `CljM.V.vkw` (`clj_model.clj`,
    `literal.clj`, `translate.clj`, `sources.clj`), ensuring `(str x)` is
    injective (accepting `'/` and `'clojure.core//` while refusing colliding
    names such as `(symbol nil "foo/bar")` or `(keyword nil "foo/bar")` with
    `:unsupported-form`).
  - `m/valid-char?` is enforced everywhere a character enters `CljM.V.vchar`
    (`clj_model.clj`, `translate.clj`, `sources.clj`, and `literal.clj` via
    `encode`), rejecting UTF-16 surrogates (`0xD800..0xDFFF`) and out-of-range
    code points that Lean's `Char.ofNat` would otherwise collapse to `0`.
  - `translate/literal` encodes `MapEntry` constants as `CljM.V.vment` (checked
    before `record?`/`vector?`) and distinguishes lists (`CljM.V.vlist`) from
    non-list seqs (`CljM.V.vlseq true`), matching `clj_model/encode` and
    `literal/value-expr`.
  - A map literal with a NaN key is refused. Jolt 0.8.37 keeps the value there when
    it compiles source, but `eval` of a form built as data, which is how writ runs a
    law, makes it nil, so the code and a tested law would disagree.
  - A sorted map or set has no model: it keeps its comparator's order and throws
    on a key that does not compare, which `vmap` and `vset` do not say, so
    `encode`, `literal`, `value-expr` and `find-constant` refuse one (a law about
    `(first (assoc sorted :a 1))` was read in insertion order). A hash map of 2
    to 8 entries, as `hash-map` makes, is a `vumap`, its order not claimed.
  - `writ.source` indexes `(refine Name ...)` forms (and keeps the later of two
    definitions of one name, as loading does), from which `sources.clj` and
    `boundary.clj` read the generated `Name?` predicate; `sources.clj`
    recognizes `writ.spec/indexed?`, skips reading `clojure.core` and
    `clojure.string` sources (while still reading `clojure.set` and other
    namespaces), and allows round-trippable keywords/symbols, valid Unicode
    scalar chars, and `MapEntry` values (excluding `defrecord`s) in
    `data-value?`.
- **Assumed pure host members (`laws.clj`, `boundary.clj`, `translate.clj`):**
  a static host member (`Math/sqrt`, `Math/abs`) explicitly declared via
  `assume` in the spec with scalar signature (`Double`/`Int`/`Nat`/`Bool`/`String`)
  is universally quantified as an uninterpreted total function parameter of that
  type and recorded explicitly in `:assumes` as `"total pure host
  signature(s): ..."`. For `Double`/`Float` parameters and returns, `boundary.clj`
  encodes values with `CljM.Num` (`nint Int | nflt Float`, covering both
  `CljM.V.vlong` and `CljM.V.vdouble` to match runtime `number?` conformance,
  refusing false claims like `(not (integer? (Math/round x)))`). Shared helpers
  `hosts/resolve-member` and `hosts/referenced-keys` run normal
  Clojure var and namespace-alias resolution before host resolution and match
  strictly by `[fully-qualified-class-name member-name]`. Unassumed host interop
  continues to be refused with `:unsupported-form` (`:interop`), and no unproved
  mathematical facts about assumed host functions are fabricated.
- **`Any`'s `Int` domain (BigInt soundness):** `Any` (`CljM.AnyV`) intentionally
  keeps unbounded `Int` inside `CljM.V.vlong` rather than narrowing to 64-bit
  longs, because Jolt's `(conforms? 'Any 9223372036854775808N {})` is `true`
  and boxed arithmetic promotes to BigInts (`writ.lean.clj-model-values-test`
  tests BigInts in `Any`). Narrowing `Any` to longs would be unsound and would
  falsely prove `(forall [x Any] (=> (integer? x) (int? x)))`.
- **`distinct` in throw mode (`translate.clj`):** it is lazy, so its throw on a
  scalar comes when its seq is realised: `thr` only where the result is, else no
  claim. `(throws? (let [x (distinct 5)] 1))` was kernel-checked, and is false.
- **Kernel cache (`kernel_cache.clj`):** the key takes the signatures the spec
  assumes, which a law's host calls are now read by.
`fit.clj`, `clj_model.clj`, `boundary.clj`, `colls.clj`, `core_ops.clj`,
`laws.clj`, `literal.clj`, `source.clj`, `sources.clj`, `translate.clj` and
`type_rep.clj` are repinned for these changes, and `built.clj` is new. The
translator's destructuring and its reading of host members moved out of
`translate.clj` unchanged, to `destructure.clj` and `hosts.clj`, pinned.

## Below Writ

Writ also trusts jolt, its Clojure reader and runtime semantics, integer and
collection behavior, and the platform on which jolt runs. Tests, generators,
runtime instrumentation, and sampled counterexamples provide separate evidence;
they never become a proof link merely by increasing coverage.

A proof also rests on the assumptions named by its `:assumptions-used` closure.
Those assumptions are explicit external trust, not silently upgraded facts:
bundle verification checks them again but reports them under `:trusted`.
Closed evaluation and witnessed values are runtime evidence and are labelled
separately in proof bundles.

## Changing the trusted base

Review the semantic effect of the change, run the proof and solver certificate
tests, and update the affected hashes in `docs/trusted-base.edn` in the same
change. A new namespace a trusted file requires is either pinned or
listed under `:outside` with its reason; the test says which it is missing. Do not update a hash merely to make the suite pass: the updated manifest
is the record that the trusted change was intentional.

The kernel (`src/writ/kernel/`) is left out of CI's complexity limits. Its
functions follow the structure of Lean 4's kernel and Ansatz's port of it, so
each can be read side by side with the code it was ported from; splitting them
to meet the limits would cost that, and every such change would be a trusted
change.

The meta layer ported from Ansatz (`src/writ/lean/`: the elaborator, tactics,
simp and the rest) is left out too, for the first of those reasons: it keeps
Ansatz's and Lean's structure so the two can be compared. It is not trusted;
the kernel checks what it produces. The Clojure model
(`src/writ/lean/clj_model.clj` and `src/writ/lean/clj_model/`) is writ's own
and stays under the limits. CI lists the excluded `src/writ/lean/` files and
directories one by one, so a new file there is measured unless it is added to
that list.
