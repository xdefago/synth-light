# A two-colour impossibility proof for regular lights

> **Read [`HAND_PROOF.md`](HAND_PROOF.md) first.** It is the finished write-up:
> both refutations re-verified event by event from the problem statement, the
> block verified symbolically over the whole parameter interval, the
> Flight–Clean Lemma, the classification of the initial configurations, and what
> all this means for `fast_check`'s `MISS` abstraction. Where this file and
> `HAND_PROOF.md` disagree, `HAND_PROOF.md` is the corrected version; the
> corrections are flagged inline below.

**Status: closed.** The reduction takes 1,679,616 algorithms down to the 34
apart-rule-sets that L1–L4 do not cover, and `flight_livelock.py` now exhibits
one explicit fair gather-free execution that defeats **all 34 of them at once**,
for every filling of their free rules. No two-colour algorithm solves rendezvous
of two robots in ASYNC.

The last gap was posed as "does a *permanently unclean* schedule combined with
in-flight observation yield a livelock?". The answer is **no** — the Flight–Clean
Lemma below shows those two ingredients are mutually exclusive — and the question
was the wrong one. The livelock lives in the **clean** configurations, where
Lemma B was supposed to rule it out, and it needs neither regular lights nor
non-rigid motion: its only unusual ingredient is a Look that catches the other
robot in flight and sees it at an **interior** point of its path.

(The 34-survivor reduction rests on L1–L4, which are not re-verified here; what
is verified here is that the counter-example is legal and gather-free, and that
it defeats all 34 survivors.)

## The claim

> **Conjecture.** No two-colour algorithm — even one that can see whether the
> robots are co-located — solves rendezvous of two robots in ASYNC with regular
> lights, non-rigid motion and arbitrary initial colours.

The exhaustive search (`fast_check full 2 --light regular search --all`)
certifies none of the 1,679,616 such algorithms. That is *not* a proof: the
verification model is a conservative abstraction, so each of its counter-examples
may be spurious. What follows is an attempt to replace it with adversary
strategies that are realisable in the Euclidean plane.

## Setting

Two robots on a line (all three moves target points on the segment between them,
so the configuration never leaves it). Non-rigid motion with parameter `delta`: a
robot commanded to `t` from `p` ends anywhere at distance `>= min(delta, |t-p|)`
along the way, the adversary choosing; in particular it is *forced to arrive*
when `|t-p| <= delta`. An algorithm is a map

    (my colour, other's colour, co-located?) -> (new colour, move)

with colours in `{0,1}` and moves in `{Stay, ToHalf, ToOther}`. Regular lights:
a Look taken while the other robot is writing its light returns either the old or
the new colour, the adversary choosing, independently per Look.

Two facts used throughout:

* **Gathering is absorbing and only ToOther achieves it.** From a common point
  every move target is that same point, so the robots can never separate once
  both are there with no pending move. Conversely a lone moving robot lands on
  the other only via ToOther: ToHalf targets the midpoint, which differs from the
  other's position whenever they are apart.
* **ToHalf alone never gathers.** Sequentially halving a positive distance keeps
  it positive for ever.

## The lemmas

Each is a family of schedules, described so that its realisability can be checked
by hand. `D[c][x]` is the rule applied by a robot of colour `c` seeing colour `x`
while apart; the co-located rules are never reached by any of these strategies,
so they are unconstrained.

| | strategy | defeats |
|---|---|---|
| **L1** | **Symmetric synchronous.** Both robots at colour `c`, distance `<= delta`, activated in lockstep. They stay symmetric: Stay moves nothing, ToOther makes them swap (each destination is within `delta`, so each is reached), and only ToHalf gathers them. Adversary wins iff the orbit of `c` under `g(c) = D[c][c]`'s colour never meets a ToHalf. | 864 / 1296 |
| **L2** | **Centralised, no ToOther.** Robots alternate complete atomic cycles, so every Look is truthful. Wins iff the colour dynamics has a cycle that activates both robots and never calls ToOther. | 960 / 1296 |
| **L3** | **Total blindness** *(regular lights)*. With two colours a light being written from `c` to `1-c` may be read either way — it carries **no information at all**. So the adversary can put every Look of each robot inside the other's write window, provided each write flips the colour, and then chooses both observations freely. Wins if it can always pick a flipping observation that is not a ToOther. | 400 / 1296 |
| **L4** | **Permanent disagreement.** If both off-diagonal rules retain the colour, start the robots at opposite colours: all Looks are truthful, colours never change, and each robot repeats one fixed move. If both move, schedule each robot's Move after the other has moved, so every ToOther aims where the target no longer is. | 40 / 1296 |

Together: **1296 - 34 = 1262 of the 1296 rule-sets**, i.e. 1,635,552 of the
1,679,616 algorithms.

## What survives, and why it is the interesting part

The 34 survivors have one shape, and its mirror under renaming the colours:

    (h,h) -> ToHalf,  flip to o          "agreement on h attempts the meeting"
    (o,o) -> ToOther, flip to h          "agreement on o swaps the robots"

with the two off-diagonal rules free. That is the Viglietta shape, and it is
exactly what one would design by hand.

The load-bearing observation is this. Of the 1,679,616 algorithms, **162** (324
with both colour namings) are certified under ASYNC with *atomic* lights — those
are the genuinely hard cases, the ones no argument that ignores regular lights can
possibly defeat. They use just **two** distinct rule-sets, and **both are
defeated by L3**. So the specifically regular-light part of the conjecture is
done: two-colour blindness is what kills them.

The 34 that remain are all rejected by the model under atomic lights already, so
what they need is an ordinary ASYNC argument, not a regular-light one.

## L5: explicit periodic livelocks in pure ASYNC

Once the robots are within `delta` every commanded destination — the other's
recorded position, or a midpoint — lies inside the segment they span, which never
grows. So arrival is forced, the non-rigid freedom is gone, positions are exact
rationals, and the adversary's only remaining choice is the schedule. That is the
regime a livelock must survive, since repeated moves drive the distance below
`delta` whatever the adversary does.

Every rule is affine in the positions, so **a configuration that repeats up to
translation and scaling is an infinite execution**: the continuation is the affine
image of what came before. `cycle_search.py` looks for such a cycle by iterative
deepening, requiring that it activate both robots.

Two points make these livelocks legitimate:

* Two robots at the same point are *not* gathered if one still carries a
  destination fixed while they were apart — it moves away again. Rendezvous needs
  them together with nothing pending. The livelocks use such transient meetings.
* No robot is ever allowed to Look while co-located, so the co-located rules are
  never consulted and each livelock holds for **all 1296** ways of filling them.

This settles **32 of the 34**, with cycles of period 12 to 18. For example, on
`(0,0)->ToHalf/1, (0,1)->Stay/0, (1,0)->ToOther/0, (1,1)->ToOther/0`, from both
robots white at positions 0 and 1, three events lead into a 12-event cycle that
closes exactly under rescaling by 1/4: the robots converge geometrically and
never once stand together with nothing pending.

## The last rule-set

Rows 11 and 20 of the residue resist L5, and they are each other's colour swap,
so there is **one** rule-set left for the periodic-livelock search. Writing `W` for the meeting colour and `B` for
the other:

| my colour | other's | action |
|---|---|---|
| `W` | `W` | ToHalf, become `B` |
| `W` | `B` | ToOther, keep `W` |
| `B` | `W` | Stay, keep `B` |
| `B` | `B` | ToOther, become `W` |

For this one the search *exhausted* its state space rather than timing out: in
the forced-arrival regime, with no Look while co-located, no periodic livelock
exists. So if it fails, it fails for a reason outside that regime — partial moves
with the distance above `delta`, or a Look taken while co-located, or regular
lights.

That matters, because the model's own counter-example for it is built
**entirely out of `MISS` moves and starts from `FAR`** — that is, from exactly the
partial-move abstraction whose realisability is in question. So this last
rule-set is where the conjecture could still go either way: if its counter-examples
are all spurious it is a two-colour algorithm for regular lights, and refutes the
conjecture instead of confirming it.

## The last rule-set, attacked from both sides

Both directions were tried on it. Neither closed, but the evidence now leans one
way.

### Towards correctness

Below `delta` the regime is closed — every destination lies inside the segment
the robots span, which never grows — so arrival is forced and the only choice
left is the schedule. There the reachable state space is small enough to
**exhaust**:

| model | states | fair gather-free cycles |
|---|---|---|
| atomic lights (`forced_regime.py`) | 209 | **0** |
| regular lights, write window (`forced_regular.py`) | 436 | **0** |

An infinite execution in a finite state space must repeat a state, so no infinite
gather-free execution exists there.

**Correction (see `HAND_PROOF.md` §9 and §13).** What that argument establishes
is narrower than it was first stated to be, in two independent ways. Both models
above make a move **atomic**, so neither can see the in-flight Look the
counter-example turns on — and the counter-example, run with `delta >= 1` from
span `1`, lives entirely inside the span `<= delta` regime. And both searches are
seeded only at **clean idle** configurations, so they say nothing about a
sub-`delta` state entered from above `delta` carrying pending destinations. The
correct statement is: *from a clean idle start, in a model without in-flight
observation and with rigid motion, the algorithm gathers.* Re-run in the full
flight model (in-flight observation included, the flight sampled at 7 points),
the clean idle mixed start gives 25 states and the clean idle `(W,W)` start 1683
states with no fair cycle, while the clean idle `(B,B)` start runs away — as it
must, since the counter-example lives there.

### The livelock, found

`flight_livelock.py` exhibits it. Earlier searches missed it only because it is
long: its exact cycle in the model's own normal form is **40 events**, while
`flight_search.py` reached 16 and `above_delta.py` reached 20.

Write `W` for the meeting colour, `K` for the other. Start both robots `K`, at
`0` and `1`. One period is 20 events; `A` is the left robot, `B` the right one.

| # | event | effect |
|---|---|---|
| 1 | `A.Look` | sees `B` at `1`, colour `K` → `(K,K)`: ToOther `1`, become `W` |
| 2 | `B.Look` | `A` has not begun writing, so its light truthfully still reads `K` → ToOther `0`, become `W` |
| 3–6 | `A.BW A.EW B.BW B.EW` | both publish `W` |
| 7–8 | `A.BM A.EM` | `A` lands on `1`, **where `B` is standing** — but `B` still carries the destination `0`, so this is not a rendezvous |
| 9 | `B.BM` | `B` takes off from `1` towards `0` |
| 10 | `A.Look` | **catches `B` in flight at `1/2`**, colour `W` → `(W,W)`: ToHalf `3/4`, become `K` |
| 11 | `B.EM` | `B` lands on `0` |
| 12 | `B.Look` | `A` has not begun writing, so its light truthfully still reads `W`; `A` is at `1` → ToHalf `1/2`, become `K` |
| 13–20 | writes and moves | `A` → `3/4`, `B` → `1/2`, both `K`, both idle |

The configuration is again two `K` robots standing still, with the gap divided
by 4 and the two robots' roles exchanged, so the period repeats for ever. Both
robots complete two full cycles per period, so the execution is fair, and no
state of it is ever a rendezvous.

What the adversary buys with the in-flight Look is that the two robots compute
**different** midpoints: `A` halves towards where `B` *is now*, `B` halves
towards where `A` *is now*, and those two snapshots are taken at different
times. Both endpoints of the flight are useless to it:

* seeing `B` at the far end (`0`, already landed) makes both robots compute the
  *same* midpoint `1/2`, and they gather there;
* seeing `B` at the near end (`1`, not yet moved) makes them co-located, so `A`
  stays and the configuration turns clean mixed, which gathers by Lemma A.

So this is also an explicit refutation of the natural reduction "an interior
observation is no better for the adversary than an endpoint one". Every
interior point works; the period multiplies the gap by `x/2 ∈ (0, 1/2)`, where
`x` is the fraction of the way to the far end at which `B` is caught.

### Why it is stronger than needed

Auditing the 20 events:

* **no regular-light ambiguity is used.** Both stale reads (events 2 and 12)
  happen *before* the other robot's `BeginWrite`, so they are the other robot's
  true published colour. The livelock therefore holds for **atomic** lights too.
* **no move is stopped short.** Every commanded move is completed, so the
  livelock holds for **rigid** motion, and for **every `delta > 0`**.
* **no Look is ever co-located**, so the four co-located rules are never
  consulted.
* **every Look reads the looker's own colour**, so only the two *diagonal*
  apart rules are consulted.

The last two points are what make it decisive: all 34 survivors of L1–L4 carry
the diagonal `(h,h) -> ToHalf/flip`, `(o,o) -> ToOther/flip` (checked), and the
livelock uses nothing else. `flight_livelock_check.py` replays it against all
36 × 1296 = 46,656 fillings of the remaining rules, and against each of the 34
survivors in its own colour naming: none gathers.

### The structural lemma behind it

The search for the livelock was guided by a fact that is worth recording on its
own, and that sharpens Fact 2 from "not at the same Look" to a global statement.

> **Flight–Clean Lemma.** If a Look catches the other robot *in flight*, then at
> that instant the configuration is **clean**: neither robot has a pending
> colour flip.
>
> *Proof.* The looking robot is at its `Look` event, so its previous cycle's
> `EndWrite` is already past and it has fixed no new colour yet: no pending
> flip. The observed robot is between `BeginMove` and `EndMove`, and `EndWrite`
> precedes `BeginMove`, so its write is complete: no pending flip either. ∎

Contrapositive: **in a permanently unclean execution no Look ever sees a robot
in flight**, because at every Look the looker is flip-free, so the other robot
must be the dirty one, hence between its `Look` and its `EndWrite`, hence
standing still at the position it held at its own `Look`. The total-blindness
schedule of L3 therefore cannot use the flight continuum at all.

That closed off the "permanently unclean + in flight" combination the proof
attempt was worried about — and pointed at the opposite regime. The livelock
above lives in the *clean* configurations: the in-flight Look at event 10 is
taken exactly when both robots' colours are settled, which is precisely where
Lemma B was supposed to apply. **Lemma B is what fails.**

Its sketch tacitly assumes that a clean `(W,W)` has both robots *idle*, so that
the only robot that can be in flight is one that has already committed to ToHalf
and has therefore already published `K`. That is false. A clean `(W,W)` can
carry a pending move left over from the previous phase: here both robots are
mid-`ToOther`, the swap they committed to while they were both `K`. So the robot
caught in flight is **still `W`** — its colour is settled, its position is not —
and the observer reads `W`, applies `(W,W)`, and halves towards a point that the
other robot has already left. The two ToHalf destinations differ, and the gather
Lemma B was counting on does not happen.

## The hand proof, so far

Write `W` and `B` for the two colours. The candidate is

    (W,W) -> ToHalf,  become B        (W,B) -> ToOther, keep W
    (B,W) -> Stay,    keep B          (B,B) -> ToOther, become W

with the co-located rules *stay and keep*.  Two structural facts drive everything.

**Fact 1 (it obeys the retain rule).** A robot changes colour exactly when it
observes its *own* colour. So `W` flips only on seeing `W`, and `B` only on
seeing `B`.

**Fact 2 (the adversary cannot lie about colour and position at once).** A
robot's light is ambiguous only between its BeginWrite and EndWrite, and it is in
flight only *after* its write has completed — the write precedes the move. So an
observer either catches it mid-write, when it is still standing at the position
it occupied at its own Look and its colour is a free choice for the adversary, or
catches it in flight, when its position is a free choice but its colour is
already published. Never both. This is why adding in-flight observation to the
searches did not produce a livelock.

Call a configuration **clean** when neither robot has a pending colour flip.

**Lemma A (clean mixed gathers).** *Machine-checked*: `lemma_check.py`
exhausts the reachable space below `delta` from clean mixed configurations — 50
states, no fair gather-free cycle — with regular lights and with Looks able to
catch a robot in flight. In a clean configuration with one robot `W`
and the other `B`, the robots gather. *Proof.* Neither can ever flip: `W` flips
only on seeing `W`, but the other robot is `B` and can only flip on seeing `B`,
which needs the first to be mid-flip. The two conditions are circular, so with
neither mid-flip the colours are frozen. Hence for ever after, the `B` robot
applies `(B,W) -> Stay` and is inert, and the `W` robot applies `(W,B) ->
ToOther`. Once the `B` robot's one pending move has completed it never moves
again, so the `W` robot's target is its true, fixed position; each charge closes
the gap by at least `delta`, and once the gap is at most `delta` arrival is
forced. They gather. ∎

**Lemma B (clean agreement gathers or goes mixed) — FALSE.** The argument below
is the one the livelock breaks; it is kept here because the exact place where it
breaks is the whole content of the counter-example. It is sound only when the
clean `(W,W)` has both robots idle; it is unsound as soon as one of them still
carries a `ToOther` committed while both were `B`. From a clean `(W,W)`, both
robots see `W` and commit to ToHalf. Whatever the adversary does with the second
robot's Look it loses ground: before or during the first robot's write it reads
`W` and computes the *same* midpoint — the first has not moved yet, the write
precedes the move — so both arrive there and gather; while the first is in flight
or after it lands, Fact 2 says the colour is already `B`, so the second reads `B`,
applies `(W,B)`, keeps `W`, and the configuration becomes clean mixed, which
gathers by Lemma A. The same argument runs from a clean `(B,B)` through
`(B,B) -> ToOther`, which either swaps the robots into a clean `(W,W)` or lands
in a clean mixed configuration. ∎

### Where the gap turned out to be

Lemmas A and B assume the configuration becomes clean. The suspicion was that
the adversary's escape was to keep it permanently *unclean* — the total-blindness
schedule of L3, in which every Look of each robot falls inside the other's write
window, so both robots flip for ever and a clean configuration never occurs.

The Flight–Clean Lemma above says that the *combination* was misdirected: a
permanently unclean execution cannot use in-flight observation at all, so
nothing new comes from putting the two together. That is all it says. Both
regimes turn out to contain an escape of their own — the clean one via Lemma B,
which is false (the first counter-example), and the permanently unclean one via
a single partial move (the second). It is Lemma B, not the uncleanliness, that
was the error in the *argument*; the uncleanliness was a perfectly good escape
route in its own right. Kept below for the record:

Within the `delta` regime that schedule is covered by the exhaustion above — the
436-state search includes it and finds no fair cycle. What is not covered is the
same schedule combined with in-flight observation, where the observed position
ranges over a continuum. Fact 2 restricts that adversary sharply, since a Look
that exploits the flight cannot also exploit the colour, but turning the
restriction into a proof is the step that remains.

## Wrong turns worth recording

The plausible argument "in the blindness schedule every Move is stale, so no
ToOther can land" is **false**: two robots computing the same midpoint from the
same snapshot both move onto it. Simulating the continuous model caught it.
Staleness alone proves nothing; the geometry has to be pinned down.

The plausible reduction "the adversary does no better catching a flying robot at
an interior point of its path than at one of the two endpoints" is **false**,
and spectacularly so: in the livelock of `flight_livelock.py` *both* endpoints
hand the gather to the algorithm — the far one because the two robots then
compute the same midpoint, the near one because they are co-located — while
*every* interior point sustains the livelock. Any argument of that shape has to
fail, because the reachable set really is a continuum and the bad set inside it
is exactly its two endpoints.

The bounded searches deserve a word too, and the reason they came back empty is
not the same for both.

* `flight_search.py` samples the flight at seven points, one of which (`1/2`) is
  on the livelock, and does iterative deepening only to length 16–20 — but the
  cycle, modulo the scale quotient, is 40 events long. That one is a depth
  limit, and it is the explanation given here originally.
* `above_delta.py` is worse, and the original explanation of it was **wrong**.
  Its search space contains the second refutation (`blind_counterexample.py`,
  Theorem 2 of `HAND_PROOF.md`) outright: regular lights, no in-flight
  observation, a first landing at exactly `pos + delta`, span `4*delta`, a
  `(W,W)` start, all inside its own sweep. It missed it because it looks only
  for a state that repeats *exactly up to translation*, on the stated ground
  that "`delta` fixes the scale, so a livelock needs a cycle that repeats
  exactly". That ground is false: Theorem 2's execution never repeats any state
  — its gap decays like `2^{-k/2}` — so no depth would have found it.
  `why_searches_missed.py` replays Theorem 2 through `regular_model.py`, the
  model `above_delta.py` itself explores, and confirms every transition is
  offered.

A bounded search reporting "nothing" says nothing — and a search that can only
see exactly-repeating cycles says nothing even when it is unbounded.

## Files

* `two_colour_lemmas.py` — the four lemmas and the coverage count.
* `blind_schedule.py` — the total-blindness schedule simulated in the continuous
  model, with the residue extraction.
* `blind_search.py` — the adversary search inside that schedule.
* `async_search.py` — the exact continuous model, and the residue extraction.
* `cycle_search.py` — L5: iterative-deepening search for periodic livelocks.
* `hard4.py` — the rule-sets that resisted, run on their own.
* `regular_model.py`, `flight_model.py` — the continuous model with a write
  window, and with movement that takes time.
* `forced_regime.py`, `forced_regular.py` — exhaustion below `delta`.
* `above_delta.py`, `flight_search.py` — livelock searches above `delta`.
* `lemma_check.py` — machine check of Lemma A.
* **`flight_livelock.py`** — the counter-example: a self-contained exact
  simulator of the five-event model written straight from the statement, plus
  the explicit 20-event period. Every event is audited (phase order, the
  observed point lies on the other robot's current path, the observed colour is
  readable, the non-rigid bound) and rendezvous is tested after every single
  event.
* **`flight_livelock_check.py`** — the same execution replayed through
  `flight_model.py`, the repository's own model, plus the brute force over the
  46,656 fillings of the rules it never consults and over the 34 survivors.
* **`symbolic_livelock_hunt.py`** — an *independent* derivation of the same
  livelock, reached from the symbolic-case-analysis side (see "The cycle,
  symbolically" below). It agrees event for event with `flight_livelock.py`, and
  it carries the observed in-flight point as a free parameter, which turns the
  single execution into the one-parameter family of them.
* **`blind_counterexample.py`**, **`blind_crosscheck.py`** — a *second,
  independent* refutation that uses **no in-flight observation at all**: regular
  lights plus a single partial move, from two white robots at span `4*delta`.
* **`audit_independent.py`** — a second, separately written model (choices given
  as an explicit list of adversary decisions, legality re-derived from the
  statement) that re-verifies both executions, under the *strict* rendezvous
  predicate and under three different widths of the light's ambiguity window.
* **`band_witness.py`** — Theorem 3: a 15-event prefix taking a clean idle
  `(W,W)` configuration of span `> delta` to a clean idle `(B,B)` one, after
  which the first counter-example takes over. This closes the band
  `delta < span <= 2*delta` that `HAND_PROOF.md` first left open, so the only
  unsettled initial configuration is now `(W,W)` with span `<= delta`.
* `band_search.py` — the clean idle `(W,W)` state space at and above `delta`
  (2993 states at span `= delta`, no fair cycle).
* **`noflight_check.py`** — the colour swap of the last rule-set (`1112` in the
  paper's numbering, the same algorithm since initial colours are arbitrary),
  with rigid moves and no in-flight observation, in a model checker written
  from the paper's definitions (regular lights, co-located Looks allowed, all
  four colour pairs, configurations up to translation and scaling). If
  co-located robots stay and keep their colours, it **solves** rendezvous: the
  exploration closes after 735 configurations with no fair gather-free cycle
  (843 if a Look may also see a moving robot at its landing point). The other
  15 co-location colour rules fail. So the partial move of
  `blind_counterexample.py` cannot be avoided. Paper, Section 6.
* **`noflight_partial.py`**, **`noflight_verify.py`**, `noflight_lasso.txt` — a
  second refutation without in-flight observation, periodic this time: one
  partial move, of a third of the initial distance, then a 40-event loop of
  rigid moves that shrinks the configuration by 4, never Looking at
  co-location. The search writes it as a list of adversary choices, and a
  separate verifier, which imports nothing from the search, replays it.
* **`noflight_grid.py`** — the 484 tables of case 4 with the two mixed entries
  drawn from a grid of fractions (paper, Section 6): all but `1112` fall to a
  rigid adversary that reads no robot in flight. Theorem 2 of `HAND_PROOF.md`
  reads only the robots' own colours, so it refutes every algorithm of case 4,
  `1112` included; `lean/RegularLights/NoFlight.lean` proves this.
* **`exact_cegis.cpp`**, **`exact_verify.py`** — exact distances (paper, Section 9,
  paragraph "Exact distances"). Two-colour tables on a lattice: an entry at each integer
  distance and one value on each open interval between two integers, rigid moves of whole
  lengths, regular lights, Looks in flight anywhere on the path. The search (C++, with z3
  on the `PATH`) lets z3 propose a table, refutes it by explicit-state exploration, and
  turns the entries the refutation reads into a constraint. It finds tables that solve
  rendezvous from the initial distances 2 / 2, 4 / 2, 4, 6, also when every read at a
  non-integer distance stays and keeps the colour; none when a read of the reader's own
  colour at a non-integer distance is an *escape* (a win for the adversary) for both
  colours. Option `simple` adds the conditions that every algorithm of the open case
  meets (Corollary 24(2), (3) and Lemma 23: no endless simple run inside the table).
  With it no table survives for `N = 2`, but some do for `N = 4, 6`; with `W` escaping
  everywhere none does, nor, for `N = 6`, with a plateau of `B` on `(0, 2)`, `(2, 4)` or
  `(1, 2)` and escapes of `W` there (the model of the open case). `exact_verify.py`, written from
  the paper's definitions with exact fractions and no code in common, re-checks every
  table found, and with its own option `simple` tests Lemma 23 on it.
* **`octave_cegis.cpp`**, **`octave_verify.py`**, **`octave_endless_verify.py`** —
  infinitely many bands (paper, Section 9, paragraph "Infinitely many bands"). Tables that
  repeat at every scale: period `P` octaves, `M` breakpoints per octave, moves measured in
  the unit `u = 2^floor(log2 x)` (steps by `c u`, moves to `c u` short of the other robot,
  moves to the midpoint), so that a band of steps takes one length per octave. States are
  kept up to translation, mirror and scaling by `2^P`, so a cycle is a fair execution at
  every scale. The search (C++, with z3 on the `PATH`) proposes tables that break the three
  cases of Theorem 32 and refutes each by the closing runs of its snares (Theorem 32(3)(b)),
  a cycle, the proof of Theorem 32(3) with `K = ℚ` (`RegularLights.no_rendezvous_of_rational`),
  an endless run, or a deeper exploration; a table still unresolved is counted, so
  `NO SURVIVOR` is a refutation only with `0 unresolved`. `P = 1` and `(P, M) = (2, 1)`
  have no table at all; `(3, 1)` has no survivor (210,312 tables, 4.6 hours).
  `octave_verify.py` replays the cycle certificates (every `cert=`-th cycle) and
  `octave_endless_verify.py` the endless runs, with exact fractions and no code in common.
* **`exact_units_cegis.cpp`**, **`straddle_check.py`**, **`hub_check.py`** — a unit for each
  robot (experiments of 2026-12-22 and 23, not in the paper). The definition of fixed units
  lets the two units differ, and with a ratio outside the countable field `K` of
  Theorem 32(3) no distance is exact for both robots. `hub_check.py` replays the round
  lemma, proved in `lean/RegularLights/Rounds.lean` (with a common unit, the adversary of
  Theorem 32(2)): with any units, from both robots idle
  with one colour the adversary lets a robot complete a cycle and comes back to such a
  state, except at a locked meeting (both flip and head for one point where neither stands,
  and each of them, at that point, reaches the place that the other one left and flips at
  every shorter reading). It draws 4,000 tables entry by entry from a hostile designer, who
  may declare such a zone of flips: no run gathers, 2,213 moves are reads in flight, 118
  runs stop at a locked meeting. `straddle_check.py` shows why the proof of Theorem 32(3) does not carry over to
  two units as it stands: a table fragment where one robot moves by two thirds and the
  other by one third, and where each of the two colours reaches at the reading of one
  robot. From both robots idle with the plateau colour, every schedule that reads own
  colours ends gathered or with two idle robots of different colours (five unit ratios, 4 to
  37 read points per flight); with one unit Corollary 24(3) forbids such a fragment.
  `exact_units_cegis.cpp` is `exact_cegis.cpp` with a unit for each robot (`units=a,b`): in
  box 4, with `simple` and `FILL=1`, it finds a table with equal units and none with units
  5:4. The round lemma explains this: a lattice robot reaches only at an exact reading, so
  with units 5:4 a locked meeting needs a distance that the robot of unit 4 reads as 5 or
  more, outside the box.
* `atomic_search.py` — the still-open question: atomic lights, atomic moves,
  non-rigid motion. Mixed starts close with no cycle; same-colour starts run
  past the cap.
* `why_searches_missed.py` — Theorem 2 replayed inside `above_delta.py`'s own
  model, showing it was in the haystack all along.
* **`HAND_PROOF.md`**, **`hand_proof_check.py`** — the final write-up and its
  verification harness: both refutations verified event by event from the
  problem statement, the symbolic verification of the block over the whole
  interval `s in (0,1)`, the Flight–Clean Lemma, and the classification of the
  initial configurations. **Read `HAND_PROOF.md` first**; where it and the text
  below disagree, `HAND_PROOF.md` is the corrected version.

```bash
python3 two_colour_lemmas.py      # coverage of L1-L3, and the residue
python3 -c "import two_colour_lemmas as t; t.main2()"   # with L4
python3 blind_search.py           # the further 8
python3 cycle_search.py           # L5: periodic livelocks, 32 of 34
python3 flight_livelock.py        # the counter-example for the last 34
python3 flight_livelock_check.py  # replayed in flight_model.py, and generalised
python3 symbolic_livelock_hunt.py # the independent derivation, and the family
python3 blind_counterexample.py   # the second refutation (no in-flight look)
python3 noflight_check.py         # rigid moves, no in-flight look: it solves (~3 min)
python3 noflight_partial.py       # a periodic refutation with one partial move
python3 noflight_verify.py        # its independent replay
python3 noflight_grid.py          # case 4: only 1112 needs the partial move (~5 min)
python3 hand_proof_check.py       # everything in HAND_PROOF.md, ~9 s
c++ -O2 -std=c++17 -o exact_cegis exact_cegis.cpp
./exact_cegis 6 step=2 out=t6.txt         # exact distances: a table for starts 2, 4, 6 (~20 s)
python3 exact_verify.py t6.txt 6 2,4,6    # its independent check
python3 exact_verify.py t6.txt 6 2,4,6 simple   # but it has an endless simple run
./exact_cegis 6 step=2 esc=0,0 esc=1,1   # escapes for both colours: no table
FD=1 ./exact_cegis 4 step=2 esc=0,0 simple       # W escapes, Lemma 23 imposed: no table
c++ -O2 -std=c++17 -o octave_cegis octave_cegis.cpp
./octave_cegis 2 1 burst=3                       # infinitely many bands: no table at all
./octave_cegis 3 1 burst=3 cert=25 out=s31.txt   # no survivor (4.6 hours)
python3 octave_verify.py s31.txt.certs           # replays every 25th cycle
python3 octave_endless_verify.py s31.txt.endless # replays every endless run
python3 hub_check.py              # the round lemma against 4,000 random tables (~2 min)
python3 straddle_check.py         # two units: a lock with unequal shares (a few seconds)
c++ -O2 -std=c++17 -o exact_units_cegis exact_units_cegis.cpp
FILL=1 FD=1 ./exact_units_cegis 4 step=2 simple units=5,4   # units 5:4: no table (~10 min)
```

## The cycle, symbolically

The counter-example is not isolated: it is one member of a one-parameter family,
and keeping the observed in-flight point symbolic is what exhibits the family.

Write the recurring configuration as

    A idle, colour W, at x ;   B in flight, colour W, from y0 to y1

One period — 20 events, two complete cycles for each robot — sends it to

    x' = v ,      y0' = (y1 + x)/2 ,      y1' = (x + u)/2

where `u` is the point of B's *current* flight that A observes, and `v` the point
of B's *next* flight that A observes. Both are free: any point of the respective
segment is a legal observation. Normalising by the affine map that sends
`x -> 0` and `y0 -> 1`, and writing `m` for the image of `y1`, the period sends

    (0, 1, m)   ->   (v, m/2, u/2)

so it closes up to the affine map `z -> alpha z + beta` with `alpha = m/2 - v`
and `beta = v` exactly when

    u = m^2 - 2 m v + 2 v .

For every `m > 1` and every `u` strictly inside `[1, m]`, the matching

    v = (m^2 - u) / (2(m-1))          lies strictly inside [m/2, m]
    alpha = m/2 - v = (u - m) / (2(m-1))   lies strictly inside (-1/2, 0)

— `v` in exactly the segment it has to lie in, and `alpha` non-zero. So there is
a livelock for **every** `m > 1` and every interior `u`: a two-parameter family,
of which `flight_livelock.py` shows one member. Every member is
orientation-reversing and contracts by a factor `|alpha| < 1/2` per period, so
the robots converge geometrically to a point they never both stand on.

(The file that ran this family, `counterexample.py`, was lost to a concurrent
edit; the family is reproduced by `symbolic_livelock_hunt.py`, and
`hand_proof_check.py` verifies the same one-parameter family symbolically over
the whole interval `s in (0,1)` rather than at sampled values of it.)

Two degeneracies mark the boundary of the family and explain why nothing weaker
than an *interior* observation works. `u` at the far end of the flight makes the
two robots compute the same midpoint, and they gather; `u` at the near end makes
the observation co-located. Both endpoints lose; only the interior survives.

Why the earlier searches missed it, concretely: `flight_model.py` already samples
the flight at `0, 1/4, 1/3, 1/2, 2/3, 3/4, 1`, and the two fractions this
schedule needs — `1/2` and `3/4` — are both in that set. The miss was purely one
of **depth**: the first repetition of a normalised state happens at event 49 of
the run, and `flight_search.py` does iterative deepening only to 20.

## Independent re-derivation: the invariance lemma

`symbolic_livelock_hunt.py` re-attacks the last rule-set from scratch — its
five-event model is transcribed from the problem statement and it imports
nothing from the rest of `proof/` — and reaches the same refutation by a
shorter route. The result is stated as an *invariant shape* rather than as a
closing cycle, which removes the need for any cycle-closure equation.

> **Invariance Lemma.** Let `S(x, y)` be the configuration in which both robots
> are idle (no pending colour, no pending move), both of colour `B`, at distinct
> positions `x` (robot `A`) and `y` (robot `B`). For every `s` strictly between
> `0` and `1`, writing `u = y + s(x - y)`, there is a legal 20-event block —
> two complete Look–Compute–Move cycles per robot — that starts in `S(x, y)`,
> contains **no rendezvous at any point**, and ends in
>
>     S( (y+u)/2 , (x+y)/2 )
>
> which is again of the form `S`, since `(y+u)/2 - (x+y)/2 = (u-x)/2 != 0`.

Iterating it with **any** sequence `s_1, s_2, ...` in `(0,1)` — the parameters
need not repeat, so nothing has to close — gives an infinite fair gather-free
execution. Initial colours are arbitrary, so `S(0, 1)` is a legal start.

Normalising `x = 0`, `y = 1`, the block is the affine map `z -> alpha z + beta`
with `alpha = -(1-s)/2 ∈ (-1/2, 0)` and `beta = (1+s)/2`. At `s = 1/2` this is
`z -> -z/4 + 3/4`, the 20-event period already recorded above; the two
derivations agree event for event.

What the file adds:

* **A fully symbolic run.** Positions are affine forms `a + b·s` and every
  comparison the simulator makes is *universally quantified over `s ∈ (0,1)`*,
  raising `Undecidable` if the answer depends on `s`. So the block is verified
  for the whole open interval at once, not sampled. This is the proof, not a
  witness for it.
* **An audit, machine-enforced.** Every Look is issued without naming a colour,
  and the simulator refuses that unless the reading is unambiguous — all four
  pass, so **no regular-light ambiguity is used**. Every BeginMove is issued
  without naming a landing point, so **every move is completed**. Hence the
  livelock holds for **atomic lights**, **rigid motion**, and **every
  `delta > 0`**. No Look is ever co-located, and every Look reads the looker's
  own colour, so only the two diagonal apart-rules are consulted.
* **Both degeneracies, explicitly.** `s = 1` (far end) makes the two robots
  compute the same midpoint and they gather at `1/2`; `s = 0` (near end) reads
  co-located, so `A` stays `W` while `B` flips, leaving a clean mixed
  configuration that gathers by Lemma A. Only the open interior survives.
* **A non-rigid variant** in which `A` stops short of `B` so that the two robots
  never occupy the same point at all, removing any reliance on the
  transient-meeting convention (for as long as the gap exceeds `delta`).
* **Minimality.** An exhaustive DFS over legal schedules from `S(0,1)`, with
  in-flight observations drawn from a five-point grid and all moves complete,
  finds **no** gather-free return to `S` in 19 events or fewer, and finds one at
  20. That is the concrete reason the depth-14-to-16 sampled searches came back
  empty.
* **A cross-check** replaying the whole execution through `flight_model.py`,
  the repository's own independently written model, driving *its* `successors()`
  and testing *its* `gathered()` after all 100 events. The two implementations
  agree digit for digit. Incidentally, that replay finds exactly **one**
  successor at every event except the in-flight Look, which is a second,
  independent confirmation that neither light ambiguity nor non-rigid slack is
  being used.

```bash
python3 proof/symbolic_livelock_hunt.py            # parts 2-6, a few seconds
python3 proof/symbolic_livelock_hunt.py -v         # ... with the event trace
python3 proof/symbolic_livelock_hunt.py --search   # ... plus part 7, ~1.5 min
```
