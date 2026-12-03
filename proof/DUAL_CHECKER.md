# The dual checker

`src/bin/lasso_check.rs` — the under-approximating, **sound-NO** companion to
`src/bin/fast_check.rs`.

Every number in this file was produced by running the code on this machine;
the commands are in §10. Nothing is quoted from a previous document.

---

## 1. The asymmetry, and what each side licenses

The repository's existing checker over-approximates the adversary:

```
fast_check says PASS  =>  the algorithm provably solves rendezvous     (sound YES)
fast_check says fail  =>  nothing follows; the counter-example may be spurious
```

`lasso_check` is its dual. Everything it explores is a *legal execution of the
exact continuous model*, so:

```
lasso_check says LIVELOCK  =>  the algorithm provably does NOT solve rendezvous  (sound NO)
lasso_check says UNKNOWN   =>  nothing follows.  NOT "it works".
```

Running both sorts every algorithm into three classes:

```
YES        fast_check certifies it
NO         lasso_check exhibits a real fair gather-free infinite execution
UNDECIDED  neither checker spoke
```

**Both silences are empty.** `fast_check`'s silence is not a no; `lasso_check`'s
silence is not a yes. An UNDECIDED count is therefore a property of *both*
checkers *and* of the budgets and abstraction knobs used, and must never be
quoted without them. YES and NO must be disjoint: an algorithm in both means one
of the two checkers is unsound, which is a finding to report, not to tune away.

The project's cardinal rule — only positive results are theorems — still holds,
with the sides named explicitly. A YES is a theorem about that algorithm. A NO
is also a theorem, because it is an *existence* statement: here is an execution,
replayable event by event. It is the two silences that prove nothing.

**Which binary.** `src/bin/` also holds three earlier prototypes of the same
idea — `dual_check.rs`, `lasso_dual.rs` and `lasso_deep.rs` (the last a copy of
`lasso_check` with the flight sampling and the coordinate cap made settable, for
probing those two abstractions). Nothing in this document was run with any of
them. **`lasso_check` is the dual checker**; it is the one that emits replayable
certificates, and the one every number below comes from.

---

## 2. The model it searches

An exact transcription of `proof/flight_model.py`, i.e. of Section 2 of
`paper/two-colour-impossibility.tex`, generalised from two colours to `n` and
with the light consistency made selectable.

* Positions are exact rationals. The search stores six integer coordinates
  (`pos, dest, land` of both robots) normalised to minimum 0 and gcd 1; the
  implicit denominator is the maximum. `scripts/audit_normalisation.py`
  checks that this integer pipeline never drifts from the exact rational state
  (§6.5).
* Five events per robot cycle — `Look`, `BeginWrite`, `EndWrite`, `BeginMove`,
  `EndMove` — with `phase` naming the **next** event.
* **Regular lights**: a Look inside the other robot's write window, with a flip
  pending, may read either the old or the new colour, the adversary choosing.
  **Atomic**: always the truthful colour. **Safe**: any colour of the palette,
  during a pending flip.
* **In flight**: a Look taken while the other robot is between `BeginMove` and
  `EndMove` may find it at one of seven sampled fractions of the segment it is
  traversing: `0, 1/4, 1/3, 1/2, 2/3, 3/4, 1`.
* **Rigid motion**: `BeginMove` commits and the commanded move completes.
* `gathered` is deliberately **generous to the algorithm**: the robots must be
  at the same point *and* neither may owe a move to anywhere else. Transient
  co-location with a pending move elsewhere is not a win for the algorithm, and
  is not counted as one.

There is no `SAME`/`NEAR`/`FAR` abstraction of position and no `MISS`. Those are
over-approximations: they add transitions that no real execution performs, which
is exactly what `fast_check` needs and exactly what would destroy a NO.

---

## 3. Why a LIVELOCK is sound

The three lemmas of §3 of `paper/two-colour-impossibility.tex`, and nothing else.

### L1 — affine equivariance

Under rigid motion the whole transition relation commutes with
`z -> alpha*z + beta`, `alpha != 0`, and `gathered` is preserved in both
directions. So the search may work on the **quotient** by the affine group: two
configurations with the same normalised key are affine images of one another.

This is what makes the search finite enough to be useful, and it is why the
certificates must be rigid: L1 fails for non-rigid motion with a fixed `delta`,
because the constraint `|land - pos| >= min(delta, ·)` is not scale-invariant.

### L2 — loop iteration

A cycle in the quotient graph is a finite legal execution from `c` to `phi(c)`
with `phi` affine and non-degenerate. If no configuration along it is gathered
and each robot completes at least one full cycle, concatenating the images under
`phi^m` gives a **fair, gather-free infinite execution**. That is a refutation
of rendezvous.

The search's fairness test is exactly L2's hypothesis: a strongly connected
component of the explored graph carrying an `EndMove` edge of robot 0 *and* an
`EndMove` edge of robot 1. Gathered successors are dropped at generation time,
so no state in the graph is gathered.

### L3 — apart-independence

An execution in which every Look observes the other robot away from the looker's
own position never consults the co-located rules, so it is an execution of every
algorithm agreeing on the apart rules. With `--no-colocated` the search is
restricted to those executions, and one hit then refutes a whole family. Without
it, the algorithm's own co-located rules fire; the hit is still sound but
refutes that one algorithm only.

### What may be restricted, and why it stays sound

Each of these **removes adversary moves**, so it can only lose NOs, never invent
one:

* rigid motion (a subset of the non-rigid schedules);
* sampling the flight segment at finitely many points — each sampled point is a
  position the robot really occupies;
* the state budget, and the coordinate cap;
* `--flight-keep`, restricting which sampled fractions a Look may use;
* `--no-colocated`;
* `--skip-dfs` / `--skip-bfs`, which remove searching, not transitions.

### What must never appear

The `MISS` abstraction of `fast_check`, any `SAME`/`NEAR`/`FAR` abstraction of
position, any transition not realisable in the exact model, and any treatment of
transient co-location as a loss for the adversary without checking the pending
moves.

---

## 4. The three stages, cheapest first

### Stage 1 — exact FSYNC (`fsync_livelock`)

A fully synchronous round is the legal asynchronous event sequence

```
a.Look  b.Look  a.BW a.EW  b.BW b.EW  a.BM b.BM  a.EM b.EM
```

Both Looks precede both BeginWrites, so no Look is inside a write window and no
Look catches a robot in flight: the observations are truthful and unique,
**whatever the light consistency**. At a round boundary both robots are idle
with no pending move, so equal positions would *be* a rendezvous; hence every
round starts with the robots apart and the co-located rules are never consulted.
Put the robots at 0 and 1 — the surviving pair of positions is again two
distinct points, i.e. 0 and 1 up to an affine map (L1). The exact FSYNC dynamics
is therefore a deterministic map on colour pairs, and a colour pair that never
gathers is a genuine livelock.

Cost: `n^2` states, no search. This settles the overwhelming majority of every
space measured here.

### Stage 2 — exact SSYNC (`ssync_livelock`)

Same argument, with single-robot rounds added. A livelock now needs a fair cycle:
an SCC of the `n^2`-state colour graph containing an activation of each robot.

Because stages 1 and 2 never consult the co-located rules, their verdicts are
automatically independent of them (Lemma L3 for free).

### Stage 3 — exact ASYNC lasso search

The bounded search of the full model, in two passes per budget: a depth-first
pass that stops at the first lasso, and a breadth-first pass that materialises
the graph to the budget and runs Tarjan on it. The two see very different parts
of the graph once truncation is in play. Budgets escalate.

`decide` returns `Stage::None` — "a bigger budget cannot help" — only when the
graph was **exhausted**: `!truncated && !capped`. Both conditions are needed.
`COORD_CAP` silently discards successors whose normalised maximum exceeds `2^50`,
and a dropped successor leaves a hole that no budget closes; without the `capped`
bit an UNKNOWN would wrongly read as "the model was exhausted". Every report
carries the marker:

```
exh    exhausted            the UNKNOWN is budget-independent
trunc  budget ran out       the UNKNOWN means only "cut off"
cap    COORD_CAP bit        a successor was dropped; the graph has a hole
tcap   both
```

This distinction has teeth. At three colours, of the 407 algorithms that survive
the first two ASYNC budget passes, the 7 that `fast_check` certifies report
`exh` and the other 400 report `trunc` (§7.2). The `exh`/`trunc` split falls
exactly on the YES boundary.

---

## 5. The two knobs, and why UNDECIDED is not a fixed object

`YES` and `NO` are fixed sets: a certificate stays a certificate. **UNDECIDED is
not.** It is whatever survives the settings, and it shrinks as they are pushed.
Two knobs move it.

### The state budget

At three colours, class L, regular lights, driving the survivors of each stage
into the next:

| pass | in | refuted | left |
|---|---|---|---|
| ASYNC budgets `1500,20000` over the whole space | 64 580 166 | 64 562 549 | 17 617 |
| ASYNC budgets `20000,400000` | 17 617 | 17 210 | **407** |

Those 407 are the 7 certified algorithms plus 400 that no budget I could afford
had reached. **All 400 reported `trunc`**: not one had ever had its reachable
graph finished. So "undecided" there meant "the checker was cut off", not "the
checker looked and found nothing" — in sharp contrast to the 7 certified ones,
which exhaust their whole affine-quotient graph in 2 007 to 7 657 states.

### The flight sampling (`--flight-keep`)

`--flight-keep 0` restricts a Look to catching the other robot at the position it
is *leaving from*, never strictly inside a flight. That is a subset of the seven
sampled fractions, so it only removes adversary moves and a NO stays sound. The
quotient graph collapses, so the same budget reaches vastly deeper into it.

This is what empties the three-colour residue. All 400 fall, at a budget
**eight times smaller** than the one that had failed to touch them:

```
400 in, 400 LIVELOCK, 0 left     --flight-keep 0, --budgets 50000     7.8 s for all 400
```

**The mask is not uniformly better, and that matters.** Run alone over the whole
two-colour regular space at the same budgets, `--flight-keep 0` leaves 162
algorithms undecided that the full seven-sample mask refutes — and all 162 fall
to the full mask (stage `Async`). Neither mask dominates the other. The empty
residue is the union of two incomparable searches, which is sound because the
restricted pass is applied *to the survivors* of the full-mask pass, so the
pipeline's NO set only ever grows.

| 2 colours, regular, whole space, budgets `20000,400000` | NO | UNDECIDED |
|---|---|---|
| full mask (seven flight samples) | 1 679 616 | **0** |
| `--flight-keep 0` | 1 679 454 | 162 |

---

## 6. Validation

### 6.1 The strongest test available: two colours, regular lights

Every one of the 1 679 616 two-colour algorithms has a real livelock
(`paper/two-colour-impossibility.tex`, Theorem 1, with 1296 committed
certificates in `proof/certificate.json`). `fast_check` certifies none. So the
dual checker must answer NO to all of them and the undecided set must be empty.

```
algorithms considered  : 1679616
NO from exact FSYNC    : 1306368
NO from exact SSYNC    :  347328
NO from exact ASYNC dfs:   25920
NO from exact ASYNC bfs:       0
NO total               : 1679616
UNDECIDED by this tool :       0        wall 1.47 s, 8 threads
```

Repeated with `--no-colocated`, i.e. at full Lemma-L3 strength, where every hit
refutes all 1296 fillings of the co-located rules: identical stage counts,
**UNDECIDED 0** (10.07 s). This re-derives the paper's main theorem from the
Rust side, independently of `proof/`.

The 25 920 algorithms that the two exact sync filters do not settle are exactly
the 25 920 the ASYNC stage refutes — the stage counts partition the space with
no remainder.

### 6.2 The two disjointness tests that could have failed

**2 colours, atomic.** `fast_check` certifies 324 algorithms (162 up to colour
renaming). `lasso_check`'s UNKNOWN set over the whole space is
**byte-identical** to `fast_check`'s SOLUTION set: 324 of 324, 0 certified
algorithms refuted, 0 undecided. Two independently written checkers, one
over- and one under-approximating, meeting exactly at the boundary.

**3 colours, class L, regular.** `fast_check` certifies 7 canonical algorithms
(42 with colour renaming). All 7 survive every stage of the dual checker, and
the final UNKNOWN set is exactly those 7. `comm` of the certified set against
every refuted set at every stage: 0.

Controls run at the same mask and budget that refuted the 400:

| control | verdict |
|---|---|
| the 7 certified 3-colour, and all 42 colour renamings | 42 UNKNOWN, all `exh` |
| the 324 certified 2-colour atomic | 324 UNKNOWN, all `exh` |
| Reg4 (Défago et al., 4 colours) and its 24 renamings | 24 UNKNOWN, all `exh`, under both masks |
| Regular3, this repository's published 3-colour algorithm | in the 42; UNKNOWN, `exh` at 1 939 states |

Not one certified algorithm was refuted anywhere, at any setting, at any palette
size. Every one of them has its **whole** reachable graph exhausted, which is
stronger than surviving a budget.

### 6.3 Certificates, replayed against two independent validators

`lasso_check ... list --certificate` emits, for each LIVELOCK, an explicit
closed walk: initial configuration, prefix, loop, with every Look's observed
colour and observed position given as exact rationals. Two validators replay
them, neither sharing code with the Rust side:

* `scripts/check_certificate_n.py` re-derives the model from Section 2 of the
  paper and imports nothing from `proof/` or from Rust. It validates an observed
  position against the **continuum** segment of Definition 2.4, not against the
  seven sampled points — so a certificate found at a sampled point is checked as
  a point of the real segment.
* `scripts/audit_replay_indep.py` replays against `proof/flight_model.py`, the
  committed spec, using its own `successors`/`colours_seen`/`places_seen`/
  `gathered`.

| certificate set | validated |
|---|---|
| `proof/certificate.json`, the 1296 committed two-colour ones (`proof/check_certificate.py`) | 1296 / 1296 |
| 400 three-colour regular, the hardest survivors | 400 / 400, twice (both validators) |
| 133 three-colour safe, the hardest survivors | 133 / 133 |
| 499 two-colour regular, sampled from the 25 920 ASYNC-stage NOs | 499 / 499 |
| 280 two-colour, sampled FSYNC- and SSYNC-stage NOs | 280 / 280 |
| 237 three-colour, sampled FSYNC- and SSYNC-stage NOs | 237 / 237 |

Certificate coverage was complete on every set: **0 "no lasso extracted"**.
Coverage is a property of the witness budget, which must be raised together with
the search budget; at the budgets used here it did not bite.

### 6.4 The sync filters, replayed in the exact model

`fsync_livelock` and `ssync_livelock` throw positions away and reason on an
`n^2`-state colour graph, justified by a hand argument. That argument is not
assumed: `scripts/audit_sync_filters.py` replays the corresponding synchronous
schedule in `proof/flight_model.py` with exact `Fraction`s and checks, after
*every* event including the transient co-locations between the two EndMoves of a
round, that (a) no configuration is gathered, (b) the execution returns to an
affine image with `alpha != 0`, (c) each robot performs at least one EndMove.

```
2 colours, sampled FSYNC verdicts : 145 CONFIRMED,  0 not confirmed
2 colours, sampled SSYNC verdicts : 135 CONFIRMED,  0 not confirmed
3 colours, sampled FSYNC verdicts : 200 CONFIRMED,  0 not confirmed
3 colours, sampled SSYNC verdicts :  37 CONFIRMED,  0 not confirmed
```

A second, independent corroboration falls straight out of the two checkers'
summaries at three colours, class L. `fast_check` reports how many algorithms
*pass* its FSYNC and SSYNC checks; `lasso_check` reports how many it *refutes*
at the same two stages. The two are exact complements:

```
                      considered  64 580 166
lasso_check  NO FSYNC  52 621 986      64 580 166 - 52 621 986 = 11 958 180
fast_check   pass FSYNC                                          11 958 180  ✓
lasso_check  NO SSYNC  11 283 233      11 958 180 - 11 283 233 =    674 947
fast_check   pass SSYNC                                             674 947  ✓
```

Both synchronous stages are exact on both sides, so they agree to the digit.

### 6.5 Port fidelity and the integer quotient

`scripts/lasso_crosscheck.py` re-runs `proof/flight_model.py` — imported
verbatim, not re-implemented — on the same algorithms and compares the number of
reachable quotient states and whether a fair gather-free SCC exists:

```
7 certified 3-colour algorithms   7/7 agree, state counts equal (2 007 .. 7 657)
12 certified 2-colour atomic      12/12 agree, 1 842 states each
25 random 2-colour atomic         25/25 agree
```

`scripts/audit_normalisation.py` runs the Rust integer arithmetic transcribed
literally, in lock-step with an exact `Fraction` model, and asserts after every
event that the integer vector is `alpha * exact_vector + beta` for some
`alpha > 0`:

```
3 colours: 200 executions, 80 000 events, every integer state an affine image, no zero-width hull
2 colours: 200 executions, 80 000 events, likewise
largest intermediate magnitude 6 804 336;  worst-case bound 24 * COORD_CAP leaves x341 i64 headroom
```

### 6.6 The colour-permutation quotient

At three colours the sweep enumerates one representative per colour-permutation
class. Refuting a representative refutes its orbit only if colour permutation is
an isomorphism of the model. Checked directly: 40 of the 400 were expanded to
their full orbits and all **240 are LIVELOCK**. Each of the 400 has orbit size
exactly 6, and the 7 certified have orbit size 6 as well (42 algorithms), all 42
confirmed PASS by `fast_check verify`.

### 6.7 Unit tests

`cargo test --release --bin lasso_check`: 5 passed, 0 failed — including
`certified_three_colour_algorithms_are_not_refuted`,
`known_solutions_are_not_refuted`, `sync_filters_ignore_colocated_rules` and
`transient_colocation_is_not_gathered`.

---

## 7. The classification

### 7.1 The table

ASYNC budgets `1500,20000` then `20000,400000`; third pass `--flight-keep 0` at
budget `50000`. Every figure below was run.

| setting | space | YES | NO | **UNDECIDED** | disjoint? |
|---|---|---|---|---|---|
| 2 col, distance-aware, **regular** | 1 679 616 (enumerated in full, `--all`) | 0 | 1 679 616 | **0** | yes (YES empty) |
| 2 col, distance-aware, **atomic** | 1 679 616 | **324** (162 canonical) | 1 679 292 | **0** | yes, verified byte-for-byte |
| 2 col, distance-aware, **safe** | 1 679 616 | 0 | 1 679 616 | **0** | yes (YES empty) |
| 3 col, class L, **regular** | 64 580 166 canonical (387 420 489) | **7** canonical (42) | 64 580 159 canonical (387 420 447) | **0** | yes, verified |
| 3 col, class L, **safe** | 64 580 166 canonical (387 420 489) | 0 | 64 580 166 canonical (387 420 489) | **0** | yes (YES empty) |

**The undecided set is empty at two colours and at three colours, in every light
model measured.** Stage-by-stage NO counts:

```
2 colours, regular    FSYNC 1 306 368   SSYNC 347 328   ASYNC 25 920   total 1 679 616
2 colours, atomic     FSYNC 1 306 368   SSYNC 347 328   ASYNC 25 596   total 1 679 292
2 colours, safe       FSYNC 1 306 368   SSYNC 347 328   ASYNC 25 920   total 1 679 616
3 colours L, regular  FSYNC 52 621 986  SSYNC 11 283 233  ASYNC 674 940   total 64 580 159
3 colours L, safe     FSYNC 52 621 986  SSYNC 11 283 233  ASYNC 674 947   total 64 580 166
```

The three-colour ASYNC figure is itself a sum over the passes: 657 330 at
budgets `1500,20000` (623 820 depth-first, 33 510 breadth-first), 17 210 more at
`20000,400000`, and the last 400 under `--flight-keep 0`. At safe lights: 674 814
at the small budgets and 133 more at the larger ones.

The FSYNC and SSYNC filters are light-independent, as the stage-1/2 argument
requires, and the counts confirm it: the same 52 621 986 and 11 283 233 at three
colours under regular and safe lights, and the same 1 306 368 and 347 328 at two
colours under all three.

### 7.2 The three-colour run, stage by stage

```
pass 0  fast_check -L full 3 --light regular search                     7 certified   (44 s wall)
pass 1  lasso_check --budgets 1500,20000     64 580 166 in  ->  17 617 left  (240 s wall)
pass 2  lasso_check --budgets 20000,400000       17 617 in  ->     407 left  (37 min, 4 ways)
        the 407 = the 7 certified (marker `exh`) + 400 others (marker `trunc`)
pass 3  lasso_check --budgets 50000 --flight-keep 0  407 in  ->       7 left  (7.8 s)
        400 LIVELOCK, 7 UNKNOWN with marker `exh`
YES  = 7    UNDECIDED = 0    soundness violations = 0
```

The 407 reproduced exactly, and the 400 are byte-identical to
`results/hardest-3col-regular-L-canonical-survivors-at-budget400000.txt`.

### 7.3 What this does and does not say about three colours

It says: **exactly 7 canonical algorithms (42 with colour renaming) in class L
with regular lights are certified, and every one of the other 64 580 159 is
refuted with a replayable certificate.** With **safe** lights none is certified
and all 64 580 166 are refuted — an impossibility over the whole 387 420 489
algorithm space, on the sound side of the asymmetry, unlike the negative results
the over-approximating checker produces.

It does not say that the 7 are the only algorithms that work in any wider sense:
the space is class L, three colours, and the model is the one of §2.

---

## 8. What the undecided set looks like

It is empty, so there is no set to describe. The honest substitute is the 400
that were hardest — the last to fall — kept in
`results/hardest-3col-regular-L-canonical-survivors-at-budget400000.txt`. They
are strongly structured, not random (`scripts/describe_undecided.py`):

* All 400 write all three colours; **none has a dead colour**.
* `(me=0,oth=0)` is `S1` (299) or `H1` (101) in all 400, and `(me=1,oth=1)` is
  `H2` (225) or `S2` (101) in 326 — they all implement a colour counter 0→1→2.
* Diagonals cluster on the working shapes: 101 have `S1 S2 H0`, the diagonal of
  6 of the 7 real solutions; 93 have `S1 H2 S0`, the diagonal of the seventh.
* Distance to the nearest of the 42 solutions, over all colour namings:
  **no algorithm at distance 1** — every one-rule mutant of a solution is
  refuted early — with the 400 spread over distances 2 to 6
  (2:27, 3:113, 4:93, 5:146, 6:21).
* All 400 are in distinct colour-permutation orbits, each of size 6, so they are
  2 400 algorithms unreduced.

So the hard cases are near-misses two or more rules off a working algorithm,
exactly where a checker should struggle — and none of them survived.

For reference, the 7 solutions are 2 shapes plus a singleton:
`S1 O0 S0 | S1 S2 O1 | * S2 H0` and `S1 S0 S0 | O1 S2 O1 | * S2 H0`, each with
cell (2,0) a free choice of `{H1, O1, S1}`, plus `S1 S2 S0 | S1 H2 H0 | O2 S2 S0`.
This repository's published `Regular3` (`H1 O2 S0 | S1 S2 O1 | O2 S2 S0`) is a
colour renaming of the first shape's member with `*` = `O1`.

---

## 9. How results from this tool may and may not be written

**May:** "Algorithm A does not solve rendezvous; here is the certificate."
"Of the 64 580 166 canonical three-colour class-L algorithms, 7 are certified and
64 580 159 are refuted with certificates, so the classification is complete."
"With safe lights, no three-colour class-L algorithm solves rendezvous."

**May not:** "`lasso_check` found nothing, so the algorithm works." "The
undecided set is the frontier where an undiscovered algorithm lives" — it is
whatever the budgets left. "UNDECIDED = 0" without naming the budgets and the
`--flight-keep` setting that produced it.

**Always quote a residue with its settings.** The same three-colour space gave
17 617 undecided at budgets `1500,20000`, 407 at `20000,400000`, and 0 once the
restricted flight mask was applied to those 407. None of those three numbers is
a property of the space alone.

---

## 10. Reproduction

```sh
cargo build --release
cargo test --release --bin lasso_check                      # 5 passed

# --- two colours, distance-aware: enumerate the space in full (no quotient)
for L in regular atomic safe; do
  ./target/release/fast_check  full 2 --light $L search --all
  ./target/release/lasso_check full 2 --light $L --budgets 20000,400000 \
        search --all --show 0 --out surv-2col-$L.txt
done
# the atomic UNKNOWN set must be byte-identical to the atomic SOLUTION set
./target/release/lasso_check full 2 --light regular --no-colocated \
        --budgets 20000,400000 search --all --show 0        # Lemma-L3 strength

# --- three colours, class L
./target/release/fast_check  -L full 3 --light regular search          > fc3.log
./target/release/lasso_check -L full 3 --light regular \
        --budgets 1500,20000    search --show 0 --out A.txt            # -> 17 617
./target/release/lasso_check -L full 3 --light regular \
        --budgets 20000,400000  list < A.txt                > B.log    # -> 407
grep '^UNKNOWN' B.log | awk '{print $NF}' > B.txt
./target/release/lasso_check -L full 3 --light regular --budgets 50000 \
        --skip-dfs --lean-bfs --flight-keep 0 list < B.txt             # -> 400 NO, 7 UNKNOWN exh
# certificates for those 400, and their independent replay
./target/release/lasso_check -L full 3 --light regular --budgets 50000 \
        --skip-dfs --lean-bfs --flight-keep 0 list --certificate \
        < results/hardest-3col-regular-L-canonical-survivors-at-budget400000.txt > cert400.json
python3 scripts/check_certificate_n.py cert400.json --light regular    # 400 / 400
python3 scripts/audit_replay_indep.py < cert400.json                   # 400 / 400

# --- three colours, safe
./target/release/fast_check  -L full 3 --light safe search                        # 0 certified
./target/release/lasso_check -L full 3 --light safe --budgets 1500,20000 \
        search --show 0 --out S.txt                                               # -> 133
./target/release/lasso_check -L full 3 --light safe --budgets 20000,400000 list < S.txt   # -> 0

# --- the audits
python3 proof/check_certificate.py proof/certificate.json                      # 1296 / 1296
python3 scripts/lasso_crosscheck.py 3 lfull --light regular \
        --codes results/yes-3col-regular-L-canonical.txt 7
python3 scripts/audit_sync_filters.py 3 L fsync < codes-refuted-at-fsync.txt
python3 scripts/audit_normalisation.py 3 L regular 200 400
```

`scripts/classify.sh <n> <full|lfull> <light> <outdir>` wraps passes 0–3 and
fails loudly on a YES ∩ NO intersection. Its pass 1 runs the whole space at
`20000,400000` directly; the staged form above (small budgets first, survivors
into larger ones) reaches the same classification for much less work, because
`decide` escalates budgets monotonically and a LIVELOCK found at a small budget
stays one.

---

## 11. What remains uncertain

Stated plainly, because none of it is settled by the runs above.

1. **UNDECIDED = 0 is a statement about these settings, not about the space.**
   It is the union of a full-mask search at budgets up to 400 000 and a
   restricted-mask search at budget 50 000. Both are sound, neither is complete,
   and neither dominates the other — the restricted mask alone leaves 162
   undecided at two colours where the full mask leaves none.

2. **The only UNKNOWNs whose graph was ever exhausted are the certified ones.**
   At three colours under the full mask at budget 400 000 the 7 certified
   algorithms report `exh` and all 400 others report `trunc`; under
   `--flight-keep 0` the 7 still report `exh` and the 400 are all refuted. So
   "the dual checker looked at everything and found nothing" is true of the 7,
   of the 42 colour renamings, of the 324 two-colour atomic and of the 24
   four-colour controls — and of nothing else. Wherever an UNKNOWN reports
   `trunc` or `cap`, it means only that the search was cut off.

3. **The NO side is individually certificate-backed only where certificates were
   extracted**: 1296 + 400 + 133 + 499 + 280 + 237 = 2 845 replayed here, out of
   the ~134 million NO verdicts in §7.1. The rest rest on the same code paths,
   the audited sync-filter argument (§6.4) and the audited quotient (§6.5–6.6),
   not on a per-algorithm replay. Anyone needing a specific NO as a theorem
   should extract and replay its certificate; it takes milliseconds.

4. **Rigid motion is assumed** — every commanded move completes — whereas real
   ASYNC lets a robot be stopped anywhere past `delta`. This is the largest
   missing adversary power, and it cannot be loosened without breaking Lemma L1,
   which is exactly what makes the quotient search sound. It costs completeness
   only: a NO found under rigid motion holds for every `delta`.

5. **`gathered` is generous to the algorithm**, and the flight segment is sampled
   at seven points. Both cost completeness only. The certificate validator checks
   observed positions against the continuum segment, so the sampling does not
   weaken a certificate.

6. **The NOs are about exact rendezvous in an idealised continuum.** Most
   certificates are *contracting* loops — the distance shrinks geometrically
   without ever reaching zero: 398 of 400 at three colours regular, 131 of 133 at
   safe, 447 of 499 and 187 of 280 at two colours. **They do not refute
   convergence or approximate gathering.** The FSYNC refutations — 52 621 986 of
   the 64 580 166 at three colours — are the robust ones.

7. **Co-located Looks.** 279 of the 400 three-colour certificates use one, so
   those refute one algorithm rather than a whole apart-rule family; Lemma L3
   does not apply to them. The committed two-colour certificates use none, which
   is why 1296 of them cover 1 679 616 algorithms.

8. **The two checkers do not implement the same safe light.** `fast_check` reads
   the whole palette whenever the other robot is in its compute window;
   `lasso_check` additionally requires a pending colour change (`ncol != col`),
   which is Definition 7 of `docs/model-checking.pdf`. `lasso_check`'s safe
   adversary is therefore strictly weaker, so its NO is sound under both
   conventions, and `fast_check`'s YES is sound under both because it proves
   against the stronger one. At two and three colours the safe YES set is empty,
   so nothing here turns on it — but it would at larger palettes, and the two
   should be reconciled before a safe-light YES is ever reported.

9. **The colour-permutation quotient** is checked on 240 algorithms, not proved
   here. At two colours it is not used at all (`--all`).

10. **Machine conditions.** Six foreign `lasso_dual verify` processes (pids
    34474, 34481, 34485, 34492, 34528, 34601), not started by this work, held
    roughly six of eight cores throughout, and the load average sat between 25
    and 38. Every wall-clock figure above is pessimistic by a large factor.
    Counts are unaffected. (All six are the *same* two-colour regular algorithm
    at six different `--graph-budget` settings, after 9h48m elapsed and ~4h16m
    CPU each. `lasso_check full 2 --light regular --no-colocated` settles that
    algorithm in **1.02 ms**, LIVELOCK from `Async`, 1634 states, exhausted —
    which is the clearest available illustration of why `lasso_dual` is not the
    binary this document describes.)
