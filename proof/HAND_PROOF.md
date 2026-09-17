# The last two-colour rule-set does not solve rendezvous

**Verdict: the algorithm is WRONG.** There are two independent, explicit, fair,
gather-free infinite ASYNC executions. The first needs neither regular lights nor
non-rigid motion — it holds under **atomic lights and rigid motion, for every
`delta > 0`** — and its only unusual ingredient is one Look per period that
catches the other robot *in flight*, at a strictly interior point of its path.
The second needs no in-flight observation at all, only regular lights and **one**
partial move. Between them they close the question from both sides: whichever of
the two disputable modelling conventions a referee rejects, the other refutation
still stands.

The gap the previous write-up identified as the last obstacle —
*"a permanently unclean schedule combined with in-flight observation"* — is
**empty**, and that is a theorem (§4.4). But closing it does not save the
algorithm: each of the two regimes it separates fails on its own, for a different
reason. The genuine error in the old argument is **Lemma B**, which is false
(§6).

Everything below is verified by `proof/hand_proof_check.py`, a self-contained
exact-arithmetic harness whose model, algorithm, legality conditions and
rendezvous predicate are transcribed from the problem statement. It imports
nothing from the rest of `proof/` except in three places that are meant to be
dependent: the residue of L1–L4 (from `two_colour_lemmas.py`), and the two
exercises of the repository's own, independently written `flight_model.py` — the
replay of both executions through it, and the exhaustions of §9 below. Run it
with `python3 proof/hand_proof_check.py`; it takes about 9 seconds and prints
`ALL CHECKS PASSED`.

---

## 1. The model

Two robots on a line; positions are exact rationals. Each robot repeats a cycle
of five scheduler events, in this order:

```
    Look   <   BeginWrite   <   EndWrite   <   BeginMove   <   EndMove
```

and `EndMove` of one cycle precedes `Look` of the next. An execution is a total
order (an interleaving) of the two robots' events, chosen by the adversary,
subject to fairness: each robot completes infinitely many cycles.

* At **Look** the robot observes the other robot's colour, the other robot's
  current position, and whether the two are co-located; from that observation it
  fixes *both* a new colour and a destination.
* Between **BeginWrite** and **EndWrite** its light is in transition. *Regular
  lights*: a Look taken in that window returns either the old or the new colour,
  the adversary choosing, independently per Look. With two colours a flipping
  write therefore publishes no information at all. Outside that window the light
  reads truthfully.
* At **EndWrite** the new colour becomes visible. **The colour is published
  before the robot starts to move.**
* Between **BeginMove** and **EndMove** the robot is **in flight**. A Look taken
  then sees it at an intermediate point of its path, the adversary choosing which
  one. (That choice is not a lie: it is the choice of *when*, within the flight,
  the Look happens.)
* **Non-rigid motion**: a robot commanded from `p` to `t` ends at some `q` in the
  segment `[p,t]` with `|q-p| >= min(delta, |t-p|)`. In particular it is *forced*
  to arrive whenever `|t-p| <= delta`. Rigid motion is the special case `q = t`.
* **Rendezvous** is achieved when both robots are at the same point with no
  pending move. It is absorbing. Robots passing through each other, or
  co-located while one still carries a destination fixed earlier, does **not**
  count.

Two readings are fixed here, both taken straight from the statement, and both
are discussed again in §12 because they are the only places where a referee
could disagree:

* **(R1)** A robot in flight *is* at the intermediate point the Look reports; so
  the co-location bit of that Look is computed against that point, not against
  the robot's take-off position.
* **(R2)** The rendezvous predicate is the one quoted above. The harness uses a
  version of it that is *generous to the algorithm* — a pending destination equal
  to the common point counts as no pending move — and still finds no rendezvous.

The landing point `q` is committed at `BeginMove` in the harness, so an in-flight
Look may report any point of `[p,q]`. That is a *subset* of the freedom a reader
who commits `q` only at `EndMove` would grant (`[p,t]`), so the executions below
are legal under either reading.

## 2. The algorithm

Colours `W` and `B`. Apart:

| my colour | other's | move | new colour |
|---|---|---|---|
| `W` | `W` | ToHalf (midpoint of the two observed positions) | `B` |
| `W` | `B` | ToOther (the other's observed position) | `W` |
| `B` | `W` | Stay | `B` |
| `B` | `B` | ToOther | `W` |

Co-located (any colours): Stay, keep the colour. This is the last rule-set left
standing after the reduction L1–L4 (`proof/two_colour_lemmas.py`), and it is the
Viglietta shape: *agreement on `W` attempts the meeting, agreement on `B` swaps
the robots.*

## 3. Status of every claim in this document

| claim | status |
|---|---|
| Flight–Clean Lemma, and "permanently unclean + in flight" is empty (§4.4) | **proved**; also machine-checked over all phase/colour combinations |
| Lemma A: clean mixed configurations gather (§5) | **proved**; machine-checked in two restricted models (50 and 25 states) |
| Lemma B (§6) | **FALSE**, with an explicit counter-model |
| **Theorem 1**: the `(B,B)` start fails, for every span, every `delta > 0`, under atomic lights and rigid motion (§7) | **proved** (symbolically over all `s in (0,1)`, plus affine equivariance); replayed in two independent implementations |
| Theorem 1 defeats all 34 survivors of L1–L4 (§7.6) | **machine-checked** (34/34, and 46,656 fillings of the rules it never consults) |
| **Theorem 2**: the `(W,W)` start with span `> 2*delta` fails, with regular lights and one partial move (§8) | **proved** (closed form for the recurrence); replayed in two independent implementations |
| `(W,W)` with span `<= delta` gathers (§9) | **machine-checked in a sampled model** (1683 states, 0 fair cycles) — *not* proved: the flight is sampled at 7 points, not exhausted over its continuum |
| `(W,W)` with `delta < span <= 2*delta` | **open** (§10) |
| "No two-colour algorithm solves rendezvous" (§13) | follows from Theorem 1 **plus** L1–L4, which are *not* re-verified here |

## 4. Preliminaries

Throughout, a robot is **dirty** (has a pending colour flip) from the Look at
which it decides to change colour until the EndWrite that publishes it. A
configuration is **clean** when neither robot is dirty. "Idle" is a *different*
property: a robot is idle between its EndMove and its next Look, i.e. when it
owes no destination. Conflating the two is exactly the mistake in Lemma B.

### 4.1 Fact 1 (the retain rule)

A robot changes colour exactly when it observes its **own** colour: `W` flips
only on seeing `W`, `B` only on seeing `B`. (Read off the table.) Consequently a
robot is dirty only after a Look that read its own colour.

### 4.2 The hull invariant

Every destination lies between the looker's position and the observed point, and
the observed point lies on the other robot's current path. So the smallest
interval containing both positions and both pending destinations never grows. The
harness asserts this after **every** event of every execution it runs.

### 4.3 Fact 2 (no lie about colour and position at once)

A robot's light is ambiguous only between BeginWrite and EndWrite; it is in
flight only after EndWrite. Since `EndWrite < BeginMove`, the two windows are
disjoint: at any one Look the adversary may choose the other robot's colour (it
is then mid-write, hence standing where it stood at its own Look), or choose
where along its path it is seen (its colour is then already published) — never
both.

### 4.4 The Flight–Clean Lemma, and the emptiness of the posed gap

> **Lemma (Flight–Clean).** If a Look catches the other robot in flight, then the
> configuration immediately before that Look is clean: neither robot is dirty.

*Proof.* Let the Look be `L_r^k`. Immediately before it, robot `r` lies in the
interval `(EM_r^{k-1}, L_r^k)`; every dirty interval of `r` has the form
`(L_r^i, EW_r^i)`, and for `i <= k-1` we have `EW_r^i <= EW_r^{k-1} < BM_r^{k-1}
< EM_r^{k-1}`, while for `i >= k` we have `L_r^i >= L_r^k`. So `r` is not dirty.
The observed robot is in `(BM^j, EM^j)`; for `i <= j`, `EW^i <= EW^j < BM^j`, and
for `i > j`, `L^i >= L^{j+1} > EM^j`. So it is not dirty either. ∎

> **Corollary.** In a permanently unclean execution no Look ever catches a robot
> in flight.

*Proof.* At every Look the looker is not dirty (first half of the proof above),
so if the configuration is unclean the *other* robot is the dirty one, hence lies
between its Look and its EndWrite, hence before its BeginMove: it is standing
still at the position it held at its own Look. ∎

This answers the question posed as *the remaining gap* — **no**, those two
ingredients are mutually exclusive, and the combination the earlier attempt
worried about does not exist. Note the corollary says the dirty robot is between
its *Look* and its *EndWrite*, not necessarily inside its write window: in the
sub-interval `(Look, BeginWrite)` its light still reads truthfully. Only
*stationarity* is used, and stationarity does hold on the whole interval.

Machine check: over the 196 consistent (phase, colour, next-colour) combinations
of the two robots, the number in which a Look catches the other in flight while
either robot is dirty is **0** (`hand_proof_check.py` §7).

The corollary splits the problem in two, and the rest of this document shows that
**both halves fail**:

* the **clean** regime, where in-flight observation is available — Theorem 1;
* the **permanently unclean** regime, where it is not — Theorem 2.

## 5. Lemma A is true

> **Lemma A.** From a clean configuration in which one robot is `W` and the other
> is `B`, the robots gather.

*Proof.* First, the colours freeze. Suppose some Look reads the looker's own
colour, and take the earliest such Look, at time `t*`. Before `t*` no robot is
dirty (by Fact 1 a robot becomes dirty only at a Look that read its own colour,
and the configuration was clean to start with), so every light is unambiguous and
truthful throughout `[start, t*]`. Hence at `t*` the looker reads the other
robot's true colour, which is the opposite of its own — contradiction. So no Look
ever reads its own colour, no robot ever flips, and the colours are frozen at
`W` and `B` for ever.

Now the `B` robot applies `(B,W) -> Stay` at every Look, so once it has completed
the single move it may already have had pending it never moves again; let `beta`
be its final position, and let `T` be the time of that EndMove (finite, by
fairness). Before `T` some of the `W` robot's Looks may catch the `B` robot in
flight and aim at a stale point, but there are only finitely many of them and by
the hull invariant they cost nothing. From `T` on, every Look of the `W` robot
sees `beta` exactly — a robot that is not in flight is seen exactly, and a `Stay`
"move" has `land = pos`. The `W` robot applies
`(W,B) -> ToOther beta`, so each of its cycles closes the gap by at least
`min(delta, gap)`; after finitely many cycles `gap <= delta` and the next arrival
is forced, landing it exactly on `beta`. At that EndMove both robots are at
`beta` with nothing pending. ∎

*Machine checks.* `proof/lemma_check.py`: 50 reachable normalised states from
clean mixed configurations below `delta`, **0** fair gather-free cycles, with
regular lights and with in-flight observation. `hand_proof_check.py` §10: 25
normalised states from the clean idle mixed start under rigid motion in the full
flight model, **0** fair cycles.

## 6. Lemma B is false

Lemma B claimed: *from a clean configuration with both robots the same colour,
they gather or reach a clean mixed configuration.* Its sketch for `(W,W)` runs:
both commit to ToHalf; if the second robot Looks before or during the first's
write it reads `W` and computes **the same midpoint** — "the first has not moved,
the write precedes the move" — so both arrive there and gather.

The step is unsound, and the reason is a conflation of *clean* with *idle*.
"Clean" constrains only the colours. A clean `(W,W)` configuration may perfectly
well carry a pending move — indeed at a clean `(W,W)` reached from `(B,B)` by the
swap `(B,B) -> ToOther`, **both** robots carry one. The second robot's midpoint
is computed against the first robot's position, which is fixed; but the *first*
robot's midpoint was computed against the *second's* observed position, and the
second may have been **in flight** at that moment. Its colour was settled (its
EndWrite precedes its BeginMove, so it flies displaying the new colour) while its
position was not. So the observer legitimately reads `(W,W)` **and** a stale
interior position, the two midpoints differ, and no gather happens. Fact 2 does
not protect Lemma B: the adversary does not touch the light at all, it
desynchronises the two snapshots through the *position*.

Theorem 1 is that failure, iterated. Concretely, the block of §7 starts at a
clean **idle** `(B,B)` configuration and returns to one, twenty events later,
without ever gathering and **without ever passing through a clean mixed
configuration** (`clean_mixed_instants = 0` in the audit). So Lemma B is false
even as a statement about clean *idle* same-colour configurations, which is the
strongest form anyone could have hoped for.

## 7. Theorem 1 — the `(B,B)` start fails

Write `S(x,y)` for the configuration in which both robots are **idle** (next
event `Look`, nothing pending) and of colour `B`, robot `r1` at `x` and robot
`r2` at `y`, with `x != y`.

> **Invariance Lemma.** For every `x != y` and every `s` strictly between `0` and
> `1`, writing `u = y + s(x-y)` for the corresponding interior point of the
> segment `[y,x]`, there is a legal 20-event block — two complete cycles for each
> robot — that starts in `S(x,y)`, contains no rendezvous at any instant, uses no
> regular-light ambiguity, stops no move short, never Looks while co-located, and
> ends in
>
>     S( x' , y' )      with   x' = (y+u)/2 ,   y' = (x+y)/2 .
>
> The exit is again of the form `S`, because `x' - y' = (u-x)/2 != 0`.

### 7.1 The block, event by event

Normalise `x = 0`, `y = 1` (§7.3 removes the normalisation); then `u = 1-s`.

| # | event | why it is legal | effect |
|---|---|---|---|
| 1 | `r1.Look` | `r2` idle at `1`, light unambiguous `B` | `(B,B) -> ToOther 1`, decide `W` |
| 2 | `r2.Look` | `r1` has Looked but not begun writing, so its light still reads `B` **truthfully** | `(B,B) -> ToOther 0`, decide `W` |
| 3–4 | `r1.BW`, `r1.EW` | — | `r1` publishes `W` |
| 5–6 | `r2.BW`, `r2.EW` | — | `r2` publishes `W`; the configuration is now **clean `(W,W)` with two pending ToOther** |
| 7–8 | `r1.BM`, `r1.EM` | full move, legal for every `delta` | `r1` lands on `1`, where `r2` stands — but `r2` still owes `0`, so this is not a rendezvous |
| 9 | `r2.BM` | full move | `r2` takes off from `1` towards `0` |
| 10 | `r1.Look` | `r2` is in flight, so the Look may report any point of its path: it reports `u = 1-s`, an interior point. `r2` is past its EndWrite, so its light unambiguously reads `W`. `r1` is at `1 != u`, so the Look is not co-located | `(W,W) -> ToHalf (1+u)/2 = 1-s/2`, decide `B` |
| 11 | `r2.EM` | — | `r2` lands at `0` |
| 12 | `r2.Look` | `r1` has Looked but not begun writing, so its light still reads `W` truthfully; `r1` stands at `1` | `(W,W) -> ToHalf (0+1)/2 = 1/2`, decide `B` |
| 13–16 | the four write events | — | both publish `B` |
| 17–18 | `r1.BM`, `r1.EM` | full move | `r1` lands at `1-s/2` |
| 19–20 | `r2.BM`, `r2.EM` | full move | `r2` lands at `1/2` |

Exit: `r1` at `1-s/2`, `r2` at `1/2`, both `B`, both idle — that is
`S(1-s/2, 1/2)`, and `(1-s/2) - 1/2 = (1-s)/2 > 0` for `s in (0,1)`.

**The trick, in one line.** Events 10 and 12 are both honest `(W,W) -> ToHalf`
computations, but they are taken at different times: `r1` halves towards where
`r2` *is now* (`1-s`), `r2` halves towards where `r1` *is now* (`1`). The two
midpoints differ, and the meeting Lemma B counted on does not happen.

### 7.2 The whole block verified symbolically

`hand_proof_check.py` §4 re-runs exactly these twenty events with the positions
carried as affine forms `a + b*s` over rationals, and with **every comparison the
simulator makes universally quantified over the open interval `s in (0,1)`** — a
comparison whose answer depends on `s` raises `Undecidable` rather than silently
taking a branch. All twenty events are discharged for the whole interval at once.
The output is

```
r1 -> 1 - 1/2*s     r2 -> 1/2     gap = -1/2 + 1/2*s  (sign -1 throughout (0,1))
audit: ambiguous_reads 0, short_moves 0, colocated_looks 0,
       interior in-flight reads 1, own_colour_reads 4, clean_mixed_instants 0
```

so the block is the affine map `z -> alpha z + beta` with

```
alpha = -(1-s)/2  in (-1/2, 0)          beta = 1 - s/2
```

certified non-zero, orientation-reversing and contracting for every `s in (0,1)`.
This is a proof over the continuum, not a sample of it.

### 7.3 Removing the normalisation: affine equivariance

> **Equivariance Lemma.** Let `phi(z) = c + lambda z` with `lambda != 0`. If `E`
> is a legal execution in which **every move is completed**, then the execution
> obtained by applying `phi` to all positions — same schedule, same colour
> readings, same flight fractions — is legal, and it gathers iff `E` does.

*Proof.* The three moves are equivariant: `Stay` gives `phi(p)`; `ToHalf` gives
`phi((p+q)/2) = (phi(p)+phi(q))/2`; `ToOther` gives `phi(q)`. An observation at
flight fraction `t` gives `phi(p) + t(phi(q)-phi(p)) = phi(p + t(q-p))`.
Co-location tests and the rendezvous predicate are preserved because `phi` is
injective. Colours and phases do not involve positions. Finally the non-rigid
constraint: for a completed move `|q-p| = |t-p| >= min(delta,|t-p|)` holds for
every `delta > 0`, at every scale. ∎

The last sentence is why it matters that the block completes every move: `delta`
does **not** scale, so an execution containing a partial move is *not* affine
equivariant. The block contains none.

Hence the Invariance Lemma for general `x != y` follows from §7.2 by applying
`phi(z) = x + z(y-x)`. (`hand_proof_check.py` §3 also checks this empirically:
for three maps `phi` the entire 60-event trace of the image run is the exact
`phi`-image of the original, field by field.)

### 7.4 The infinite execution

Choose any sequence `s_1, s_2, ... in (0,1)` — they need not repeat, so nothing
has to close — and concatenate the blocks. By the Invariance Lemma each block
starts in a configuration of the form `S`, so the next one applies; by induction
the execution is infinite. Each robot completes exactly two full cycles per
block, so **the schedule is fair**. The gap is multiplied by `-(1-s_k)/2` at each
block, so it stays non-zero for ever while tending to `0`: the robots converge
without ever gathering, which the statement is explicit is *not* success.

With the constant choice `s = 1/2` the whole configuration reproduces itself
under `z -> -z/4 + 3/4`, i.e. the execution is periodic up to a similarity of
ratio `-1/4`; the robots converge to `3/5` from the start `S(0,1)` (in general to
`(1+s)/(3-s)`). Checked exactly for 12 blocks at six values of `delta` from
`10^-6` to `10^6` and for rigid motion, for four other starting pairs `(x,y)`,
and for 40 blocks with `s` varying from block to block.

### 7.5 No rendezvous, in continuous time

At event boundaries the audit lists every instant at which the two recorded
positions coincide: events 8, 9, 10 of each block, all at the point `y`, and at
each of them `r2` owes the destination `x != y` — exactly the case the statement
excludes ("co-located while one still carries a destination fixed earlier").

Between event boundaries a robot may be in flight, so one must also ask whether a
flight passes through the other robot. The two robots are **never in flight
simultaneously** in this block, so the question is well posed, and the symbolic
audit answers it for all `s in (0,1)` at once: of the four flights, the first
(`r1: 0 -> 1`) touches the other robot only at its **end** — that is event 8 —
the second (`r2: 1 -> 0`) only at its **start** — event 9 — and the last two do
not meet the other robot at all (`0 not in [1-s/2, 1]` and `1-s/2 not in [0,1/2]`
for `s in (0,1)`). So the set of instants at which the two robots occupy the same
point is exactly the closed interval from `r1`'s EndMove to `r2`'s departure from
`y`, and throughout it `r2` carries the destination `x`. The execution therefore
never gathers, under the stated predicate and under the generous version of it.

### 7.6 What the block does not need, and how far it reaches

Audited, per block: **0** Looks needing the regular-light ambiguity (so it
refutes the algorithm under **atomic** lights); **0** moves stopped short (so it
refutes it under **rigid** motion, and for **every `delta > 0`**, at every scale);
**0** Looks taken while co-located (so the four co-located rules are never
consulted); **4 of 4** Looks read the looker's own colour, so only the two
*diagonal* apart-rules are consulted:

```
(W,W) -> ToHalf, flip        (B,B) -> ToOther, flip
```

Consequently the block defeats *every* algorithm carrying that diagonal,
whatever its other four rules. Machine-checked two ways:

* all `36 x 1296 = 46,656` fillings of the two off-diagonal and four co-located
  rules: **0** failures;
* each of the **34** apart-rule sets that survive L1–L4 (recomputed from
  `two_colour_lemmas.main2()`): all 34 carry that diagonal up to colour renaming,
  and all 34 are defeated by three blocks of `B(1/2)` in their own naming. The
  rule-set under test is itself one of the 34.

### 7.7 Both endpoints of the flight lose — only the interior works

* `s = 1` (far end: `r2` already at `0`): both robots compute the same midpoint
  `1/2`, and the harness raises **`rendezvous after event 20`**.
* `s = 0` (near end: `r2` not yet moved): the Look is co-located, `r1` Stays and
  keeps `W` while `r2` flips to `B`; the block derails into the clean mixed
  configuration `W@1, B@1/2`, from which the harness gathers in five further
  events (Lemma A).

The two endpoint readings are precisely the two readings an *atomic-move* model
offers, and both hand the gather to the algorithm. This kills any argument of the
shape *"an interior observation is no better for the adversary than an endpoint
one"*: here the bad set inside the continuum is exactly its two endpoints.

## 8. Theorem 2 — the `(W,W)` start with span `> 2*delta` fails

This second refutation uses **no in-flight observation whatsoever**. It lives in
the permanently unclean regime that the Corollary of §4.4 separates off, and it
shows that regime is not safe either.

> **Theorem 2.** For every `delta > 0` and every span `> 2*delta`, from the
> configuration in which both robots are `W` and idle at `0` and at `span`, there
> is a legal, fair, gather-free infinite execution in which every Look falls
> inside the other robot's flipping write window and exactly **one** move is
> stopped short.

### 8.1 The schedule

*Start-up*, seven events: `r1.Look` (truthful, `r2` idle) `-> (W,W) ToHalf 2`,
flip to `B`; `r1.BW`; `r2.Look` — `r1` is mid-write `W -> B`, so its light may be
read either way and the adversary shows `W`; `r1` is stationary at `0` because
the write precedes the move, so `r2` computes `(W,W) -> ToHalf 2` as well and
flips to `B`; `r2.BW`; `r1.EW`; then `r1.BM/EM` commanded `0 -> 2` with
`|2-0| = 2 > delta`, and it **stops short at `1`** (`|1-0| = 1 >= min(1,2)`).
This single partial move is the whole of the escape.

*Then repeat for ever*, ten events:

```
r1.Look (r2 mid-write: shown r1's OWN colour, so r1 flips),  r1.BW,
r2.EW,  r2.BM,  r2.EM,
r2.Look (r1 mid-write: shown r2's OWN colour, so r2 flips),  r2.BW,
r1.EW,  r1.BM,  r1.EM
```

Every Look of `r1` lies strictly inside `(r2.BW, r2.EW)` and vice versa; each
robot's own five events keep their order; both robots complete one full cycle per
unit, so the schedule is fair. Because each robot is always shown its own colour,
both flip every cycle and run `B, W, B, W, ...` in lockstep: a `W` robot does
ToHalf, a `B` robot does ToOther, and `Stay` is never used.

### 8.2 Why it never degenerates

Let `p_k, q_k` be the two positions as the turn structure produces them, and set
`a_k = q_k - p_k`, `b_k = q_{k-1} - p_k`. Writing the two rules out:

```
(B,B):   p' = q_{k-1},        q' = p_k           =>  a' = -b,        b' = a - b
(W,W):   p' = (p_k+q_{k-1})/2, q' = (q_k+p_k)/2  =>  a' = (a-b)/2,   b' = a - b/2
```

One period — a `(B,B)` unit followed by a `(W,W)` unit — is therefore the single
linear map

```
M(a,b) = -(1/2) (a, a+b),        so      M^n(a,b) = (-1/2)^n (a, n a + b),
```

i.e. `-1/2` times a **non-diagonalisable** unipotent. Numbering the ten-event
units from `0`, the start-up leaves `(a_0, b_0) = (span/2 - L, span - L)` where
`L` is the point the partial move stopped at, so `L in [delta, span/2)`; with
`delta = 1`, `span = 4`, `L = 1` that is `(1,3)`, and then

```
unit 2n  :  (a,b) = (-1/2)^n (a_0, n a_0 + b_0)
unit 2n+1:  (a,b) = (-1/2)^n (-(n a_0 + b_0), (1-n) a_0 - b_0)
```

**Non-degeneracy, in general.** `a_0 = span/2 - L > 0` because the move really was
stopped short, and `b_0 = span - L > a_0 > 0`, so `b_0/a_0 > 1`. A component
vanishes only if `n a_0 + b_0 = 0`, i.e. `b_0/a_0 = -n <= 0`, or if
`(1-n) a_0 - b_0 = 0`, i.e. `b_0/a_0 = 1-n <= 1`. Neither is possible. So no
component is ever `0`, **no Look is ever co-located**, and the schedule continues
for ever — for every `delta > 0`, every span `> 2*delta` and every legal landing
point `L`. (With `(1,3)` this is `(-1/2)^n (1, n+3)` and
`(-1/2)^n (-(n+3), -(n+2))`; checked component by component for 200 units, and
the whole execution re-run for nine other `(delta, span, L)`.) The gap decays
like `2^{-k/2}`: in the displayed case the robots converge to `20/9` and never
meet.

The partial move is essential. With a complete first move the two robots both
reach the midpoint, `a_0 = 0`, and the next Look is co-located: it consults a
co-located rule, which does not flip the colour, so the write that follows is not
a flip and the Look after it has no ambiguity left to exploit — the blind
schedule cannot be continued at all. The harness runs that control and it dies
exactly there.

### 8.3 Audit

Over 200 units (2007 events, 201 and 200 complete cycles): **0** in-flight
observations, **1** partial move, **401** Looks using the regular-light
ambiguity, **0** co-located Looks, **0** instants with equal recorded positions,
and exactly **1** instant at which both robots are simultaneously idle — the
initial configuration. From then on at least one robot always owes a move, so no
rendezvous can occur at any instant. In continuous time the two trajectories do
cross (100 of the 401 flights pass through the other robot's standing position),
but always with the crossing robot mid-move, owing a destination it has not
reached — the "passing through each other" clause. Robustness: nine other choices
of `(delta, span, first landing point)` all survive 80 units, including
`span = 2.01*delta` (just past the threshold), a landing point just short of the
midpoint, and `span = 233*delta`.

`clean_agreement_instants = 1`, `clean_mixed_instants = 0`: the execution is
permanently unclean after the start, which is exactly why — by the Corollary of
§4.4 — it can use no in-flight observation, and it does not.

## 9. The positive counterpart

The two refutations do **not** say the algorithm always fails. From a clean idle
initial configuration:

| initial configuration | verdict |
|---|---|
| mixed `(W,B)` | **gathers** — Lemma A (proved); 50-state and 25-state exhaustions |
| `(B,B)`, any span, any `delta > 0` | **fails** — Theorem 1 (rigid motion and atomic lights suffice) |
| `(W,W)`, span `> 2*delta` | **fails** — Theorem 2 |
| `(W,W)`, span `<= delta` | **gathers** — machine-checked, see below |
| `(W,W)`, `delta < span <= 2*delta` | **open** |

The fourth row: exhausting the **full** flight model — regular lights *and*
in-flight observation — from the clean idle `(W,W)` start under rigid motion
(which is exactly the regime span `<= delta`, since the hull never grows) gives
**1683** reachable states modulo translation and scaling and **0** fair
gather-free cycles, so every infinite execution there gathers. The same
exhaustion from the mixed start gives 25 states and 0 cycles; from the `(B,B)`
start it runs past 150,000 states, as it must, since Theorem 1 puts a fair cycle
in it.

Two honest caveats about that row. It is *not* a proof: `flight_model.py` samples
each flight at 7 fractions rather than exhausting its continuum, and sampling is
sound for **finding** a livelock, never for excluding one. And the natural hand
argument for it is **wrong** — one is tempted to say "both robots read `W`, both
compute the same midpoint, both are forced to arrive, so they gather", but the
first robot to land can Look again before the second has moved, read `(B,B)`, and
commit a fresh ToOther. That is Lemma B's error once more, and it is why this row
is only machine-checked.

## 10. What remains open

1. `(W,W)` with `delta < span <= 2*delta`: is there a livelock? Theorem 2 needs
   the first ToHalf, of length span/2, to be stoppable, i.e. span `> 2*delta`.
2. Turning the `(W,W)`, span `<= delta` row into a theorem, i.e. replacing the
   7-point flight sample by a symbolic treatment of the continuum. The symbolic
   machinery of §7.2 (affine forms with universally quantified comparisons) is
   the right tool; the obstacle is that the reachable set then carries one free
   parameter per in-flight Look.
3. Whether non-rigid motion **alone** — atomic lights, atomic moves — suffices to
   break the algorithm. Theorem 2 uses regular lights as well; the exhaustions of
   `forced_regime.py` (209 states, atomic lights) and `forced_regular.py` (436
   states, regular lights) rule out the rigid-motion, atomic-move case from clean
   idle starts, so a third refutation would have to use partial moves and
   truthful lights only.

None of these affects the verdict: the algorithm is already refuted.

## 11. What this means for `fast_check`'s `MISS` abstraction

`fast_check` rejects this rule-set under **both** light models:

```
$ ./target/release/fast_check full 2 --light regular verify --witness \
      "00d_01d_10d_11d_00s_01s_10s_11s__H1_O0_S1_O0_S0_S0_S1_S1"
FSYNC: PASS   SSYNC: PASS   ASYNC Regular: fail
$ ./target/release/fast_check full 2 --light atomic  verify "…"
ASYNC Atomic: fail
```

and its witness lasso is built **entirely out of `MISS` moves and starts from
`FAR`**. In the checker (`src/bin/fast_check.rs`, `end_move`), positions are
abstracted to `SAME/NEAR/FAR`, a robot completing a move rewrites the *other*
robot's pending move to `MISS` — the abstract residue of a move whose target has
been invalidated — and a `MISS` move always lands at `NEAR`, never at `SAME`.
Two over-approximations are baked in: a stale move is *forbidden* to gather (in
reality it can: two robots computing the same midpoint from the same snapshot
both reach it), and a move from `FAR` *never* completes (which is a partial
move). Both are exactly the places where a counter-example could have been
spurious, and the whole point of this exercise was to decide whether they were.

**They were not.** Theorem 2 realises exactly the shape of that lasso — not
necessarily its interleaving event for event, but its mechanism: it starts at
span `4*delta` (`FAR`), spends exactly one partial move, and from then on every
commanded move is stale in precisely the `MISS` sense, for ever.
Theorem 1 shows more than the checker claimed: the same abstract phenomenon is
realisable with **no** partial move and **no** light ambiguity at all, through a
mechanism the abstraction does not even model — a Look catching a robot in
flight. So for this rule-set the verdict `fail` is correct, and correct twice
over.

What is *not* established is the general claim that every `MISS` trace is
realisable; that remains false in general (the "wrong turn" recorded in the old
README — two robots computing the same midpoint do gather — is exactly a trace
the abstraction would have allowed to miss). The useful conclusion is narrower
and still worth having: on the one rule-set where the whole conjecture hung on
the abstraction, the abstraction told the truth.

## 12. The two modelling conventions, stated plainly

Theorem 1 rests on **(R1)**: a Look catching a robot between its BeginMove and
its EndMove may report a strictly interior point of its path, and the co-location
bit is computed against that point. The statement says so in as many words ("A
Look observes the other robot's CURRENT POSITION … the Look sees it at some
intermediate point of its path"), and it is the physically honest reading: the
robot really is there at that instant. Under the contrary reading — a flying
robot counts as still at its take-off point until EndMove — event 10 would be a
co-located Look, the block would derail into a clean mixed configuration, and
Theorem 1 would collapse. Theorem 2 is untouched by this, since it never observes
a robot in flight.

Both theorems rest on **(R2)**, the statement's own definition of rendezvous, and
in particular on its explicit exclusion of transient coincidences. Theorem 1 uses
the clause "co-located while one still carries a destination fixed earlier";
Theorem 2 uses "robots passing through each other". Under the contrary reading —
*any* coincidence of positions counts as success — Theorem 1 would end at its
event 8 and Theorem 2 at its first crossing. That reading cannot be the intended
one (it would make a robot that walks past another one "gather" with it, and it
would make gathering non-absorbing), but it should be recorded as the hinge it is.

Nothing else is disputable: no step of either execution uses adversary freedom
the statement does not grant, and both were replayed through an independently
written model (§9 of the harness, driving `proof/flight_model.py`, which was
written before this document and not by its author): 60 and 2007 events
respectively, **0** transitions that model does not offer, **0** states it calls
gathered. Incidentally that replay reports exactly **one** successor at 57 of
Theorem 1's 60 events — the three exceptions being the in-flight Looks — which is
an independent confirmation that no light ambiguity and no non-rigid slack is
used anywhere in it.

## 13. Consequence for the conjecture

The conjecture was: *no two-colour algorithm — even one that can see whether the
robots are co-located — solves rendezvous of two robots in ASYNC with regular
lights, non-rigid motion and arbitrary initial colours.*

L1–L4 cover `1262` of the `1296` apart-rule sets, i.e. `1,635,552` of the
`1,679,616` algorithms. Theorem 1 defeats all `34` survivors, in both colour
namings and for all `1296` fillings of their co-located rules (§7.6), so it
supplies the last `44,064`. **The conjecture therefore holds — conditionally on
L1–L4, which are hand arguments that this document does not re-verify.** What is
verified here is the final step, and it is verified under model assumptions
strictly weaker than the conjecture's: Theorem 1 needs neither regular lights nor
non-rigid motion.

Two corrections to the record while we are here:

* The old claim *"the algorithm provably gathers from every configuration whose
  span is at most `delta`"* is **false as stated**, in two independent ways. The
  436-state and 209-state exhaustions that support it are exhaustions of a model
  in which **moves are atomic**, so they cannot see the in-flight Look that
  Theorem 1 turns on; and they are seeded only at **clean idle** configurations,
  so they say nothing about a sub-`delta` state entered from above `delta`
  carrying pending destinations. Theorem 1 with `delta >= 1` runs entirely inside
  span `<= delta` and never gathers. The correct statement of those exhaustions is
  the one in §9: *from a clean idle start, in a model without in-flight
  observation and with rigid motion, the algorithm gathers.*
* Lemma B is false, Lemma A is true, and the "remaining gap" was empty. The
  useful residue of the old attempt is the Flight–Clean Lemma (§4.4), which is a
  real theorem — it just closes a door the adversary was never going to use.

## 14. Reproduction

```bash
cd /Users/tixeuil/src/spin/synth-light

python3 proof/hand_proof_check.py        # everything in this document, ~9 s
python3 proof/hand_proof_check.py -v     # ... with the full event traces

# the prior, independently written artefacts, all still passing
python3 proof/flight_livelock.py         # Theorem 1's block, 20 events, s = 1/2
python3 proof/flight_livelock_check.py   # ... replayed in flight_model, and the
                                         #     46,656 fillings and the 34 survivors
python3 proof/symbolic_livelock_hunt.py  # ... derived again, symbolically in s
python3 proof/verify_counterexample.py   # a longer, independently found variant
python3 proof/blind_counterexample.py    # Theorem 2, from scratch
python3 proof/blind_crosscheck.py        # ... replayed in flight_model
python3 proof/lemma_check.py             # Lemma A: 50 states, 0 fair cycles
python3 proof/forced_regime.py           # 209 states, 0 fair cycles (atomic lights)
python3 proof/forced_regular.py          # 436 states, 0 fair cycles (regular lights)
```

`proof/hand_proof_check.py` is organised as: §1 the model, with every adversary
choice validated rather than granted; §2 seven negative controls, each of which
the checker must reject (it does), plus a positive control that must gather (it
does); §3 Theorem 1 concretely, §3b the 46,656 fillings, §3c the 34 survivors;
§4 Theorem 1 symbolically over `s in (0,1)`; §5 the two degeneracies; §6
Theorem 2 and its closed form; §7 the Flight–Clean Lemma; §8 the continuous-time
coincidence audit; §9 the cross-check through `flight_model.py`; §10 the
exhaustions of §9 of this document.

## 15. What this document does not establish

1. **L1–L4 are not re-verified.** `two_colour_lemmas.py` was re-run and does
   report 34 survivors, and all 34 do carry the diagonal Theorem 1 attacks, but
   the lemmas' own correctness — that each family of schedules really is
   realisable — is taken on trust. The unconditional statement proved here is
   about the 34 survivors, not about all 1,679,616 algorithms.
2. **The `(W,W)`, span `<= delta` row of §9 is machine-checked in a sampled
   model, not proved**, and the `delta < span <= 2*delta` band is untouched.
3. The infinite executions are established by the Invariance Lemma plus an
   induction (Theorem 1) and by a closed-form recurrence (Theorem 2). Both
   inductions are one line, but they are hand inductions; what is machine-checked
   is the one-block step, the closed form, and finitely many iterations (60 to
   2007 events).
4. Theorem 1 needs a same-colour `(B,B)` start and Theorem 2 a same-colour
   `(W,W)` start with a large span. The problem allows arbitrary initial colours,
   so the refutation stands, but the algorithm is **not** refuted from a clean
   idle mixed start — from there it provably gathers.
5. No claim is made about two dimensions, about more than two robots, or about
   more than two colours.
