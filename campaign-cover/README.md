# `campaign-cover` — every three-colour distance-aware algorithm neither checker decides

```
rustc -O -o campaign_cover campaign_cover.rs
./run.sh selftest
./run.sh sweep 0 8          # shard 0 of 8
```

One file, no cargo, no crates.io, no network. `run.sh` gates every mode that
produces a result on the self-test.

> **Status, December 2026.** This README documents the cover program as first
> designed and validated, with the projections made before the sweep ran. The
> sweep itself was run with its successor, the `cover` job of
> [`campaign-settle/campaign_settle.rs`](../campaign-settle/campaign_settle.rs). That
> job keeps the mechanism described here, replaces the YES side (§7 of
> [`campaign-settle/README.md`](../campaign-settle/README.md)), and adds the split of an
> apart part into units (§7.1 there) that "The wall-clock floor" below calls not
> implemented. It finished on the LIP6 cluster in December 2026: all
> 208 044 802 593 fillings of the residue classified, 1 893 169 989 YES (rigid
> motion), 23 304 672 UNDECIDED, the rest NO. See "How it ended" in §7.1 of
> `campaign-settle/README.md` and "Outcome" in [`cluster/README.md`](../cluster/README.md).

---

## 1. What this computes, and what each answer means

The space is every three-colour **distance-aware** algorithm: nine APART rules
and nine CO-LOCATED rules, each one of nine `(new colour, move)` pairs.

```
9^9 x 9^9 = 9^18 = 150 094 635 296 999 121
```

Each algorithm is sorted into exactly one of

```
NO         lasso_check exhibited a fair gather-free infinite execution.
           A theorem about the algorithm.  It does not solve rendezvous.
YES        the over-approximating checker certified it.
           **NOT a theorem as this build stands** -- see the box below and
           section 4.1.
UNDECIDED  neither.  NOT a theorem, NOT evidence that the algorithm works,
           and NOT a weaker kind of YES.  It says only that one checker did
           not certify it and the other did not refute it.
```

> **The YES column is not sound.** Validation found six distance-aware
> algorithms that BOTH `src/bin/fast_check.rs` AND the flight-aware repair in
> `mod over` certify, and for which `src/bin/lasso_check.rs` produces an
> explicit lasso that `scripts/check_certificate_n.py` validates from first
> principles.  They do not solve rendezvous.  Measured over all 537 residue
> apart parts (1 074 000 uniform draws): 3 of 3 629 YES verdicts -- 0.083% of
> YES, some 581 000 algorithms over the residue -- are refuted by the lasso
> search.  Section 4.1 has the witnesses.  **The NO column is unaffected**: it
> rests on the explicit executions, which are independently validated, and
> nothing here touches them.

Both silences are empty. The summary never adds UNDECIDED to YES, and it always
splits UNDECIDED into *the checker looked at the whole graph* and *the checker
was cut off*, which are different statements:

```
exh    the reachable quotient graph was built in full against the FULL
       adversary and every strongly connected component tested.  No larger
       budget changes this answer.  This is the only marker that means
       "the checker looked".
rexh   the same, but against a RESTRICTED adversary (--flight-keep), whose
       graph is a subgraph.  NOT budget-independence.
trunc  the state budget ran out.  A strict subgraph was searched.
cap    COORD_CAP dropped a successor.  A strict subgraph, and no budget
       closes it.
```

`campaign/RESULTS.md` §2.5 records a defect of exactly the shape this
distinction exists to prevent, in which a cap silently dropped successors while
the output still called the space exhausted.

---

## 2. Why 9^18 is reachable

### 2.1 Apart-independence collapses it to 537 apart parts

An execution in which no Look ever finds the other robot at the looker's own
position never consults a co-located rule, so it refutes **every** filling of
them (Lemma L3 of `src/bin/lasso_check.rs`). `--no-colocated` forbids exactly
those Looks: it only removes adversary choices, so a LIVELOCK under it is a
LIVELOCK of the full model.

Phase 0 runs the class-L sweep under that flag at three escalating settings:

```
--budgets 20000,400000                                 64 580 166 -> 1879
the survivors at --budgets 12800000 --skip-dfs --lean-bfs      -> 576
those again at --flight-keep 0                                 ->  537
```

So 64 579 629 canonical apart parts are refuted without a single co-located
Look, and every distance-aware algorithm carrying one of them is NO. Phase 0
derives the 537 itself and then cross-checks `residue-3col-regular.txt`; it
never reads that file as input, and a disagreement is a hard failure.

**This has been run in full, not projected.** Pass A swept all 387 420 489
indices of the class-L space and returned exactly **1879** survivors; passes B
and C reduced those to **537**, and the derived list is **identical, line for
line**, to `residue-3col-regular.txt`:

```
phase 0 derived 537 residue apart parts in 2h11m   (3 threads, ~6.5 core-hours)
cross-check against residue-3col-regular.txt: 537 apart parts, identical
```

### 2.2 Covering collapses each apart part's 9^9 fillings

For one residue apart part there are still 9^9 = 387 420 489 fillings of the
co-located rules, which at the measured cost would be years per apart part. But
a refutation **reads** only the co-located rules at which some Look of it
observed the other robot at the looker's own position. Measured over the
residue:

```
patterns reading 1 of the 9 rules   covers 9^8 = 43 046 721 fillings each
             2                            9^7 =  4 782 969
             3                            9^6 =    531 441
             4, 5, 6 (rare)
```

A refutation that reads the rules at slots `S` is equally an execution of every
filling that agrees with it on `S`. So the sweep walks the 9^9 fillings as a
nine-level tree, prunes a subtree the moment a collected pattern is fully
satisfied on it, and runs the checkers only on what is left.

Measured: **0.997% ± 0.030%** of fillings are reached by no pattern. Those are
where the whole cost is.

---

## 3. The soundness obligation this campaign adds

A covered filling is reported NO on the strength of a refutation found for a
**different** filling. That is sound only if the execution really consults no
co-located rule outside the pattern, so the extraction has to be exact. It is
not assumed anywhere; it is a control in four places.

1. **Exact extraction.** `witness` replays the lasso in exact rationals and
   sets a bit for slot `(own colour, seen colour)` whenever a Look's observed
   position equals the looker's own position (`p == rq[i].pos`). That one line
   is what the mechanism stands on.

2. **An independent re-replay.** `replay_cert` recomputes the whole execution
   from the event list alone — robot, phase, observed colour, flight sample —
   and re-derives every observation, the co-located slot set, gather-freeness,
   the affine closure of the loop and its fairness. A pattern is accepted only
   if that agrees with `witness` rational for rational. It is a second
   implementation on purpose: `witness` derives its events from the graph it
   just built, so it cannot disagree with itself.

3. **`--cover-audit M`** (default 2, per pattern). Takes fillings that agree
   with the pattern where its refutation read and differ everywhere else,
   builds the **actual** algorithm each one denotes, and replays the borrowed
   certificate against it. If extraction had under-reported a slot, the replay
   reads a rule it was not supposed to read, the trajectory moves, and the
   observations stop matching. A failure aborts the shard.

4. **An external validator.** `--cert-every K` writes certificates, including
   ones against an algorithm this program reports NO for *without ever running
   a checker on it*. `./run.sh certs 0 8 > certs.json` then

   ```
   python3 scripts/check_certificate_n.py certs.json --light regular
   ```

   which shares no code with any of this and re-derives the model from the
   paper.

And two more that catch the ways a cover could be wrong rather than incomplete:

* **`settle`.** A filling tested early can be covered by a pattern found later
  — the borrowed refutation is an execution of it, and the checker simply had
  not seen that lasso at the budget it ran at. Every UNDECIDED is therefore
  re-tested against the final cover and re-classified NO if it is reached.
  Without this, YES/NO/UNDECIDED would not be a partition.
* **The contradiction check.** A YES that any pattern covers would mean one of
  the two checkers is unsound. Every YES is tested against the final cover (free
  and complete), and one YES in `--yes-crosscheck` (default 256) is additionally
  put through the whole lasso search and required to come back UNKNOWN. Either
  failure stops the run rather than reporting a number.

The negative half of the control is in `--selftest`: changing a rule **inside**
a pattern must be able to break the replay. Without it, a build that always
reported the empty pattern — and so declared the entire space NO — would pass
the positive control vacuously.

---

## 4. A correction to `fast_check`, which this campaign forced

**`src/bin/fast_check.rs` is not an over-approximation for a distance-aware
algorithm, and a PASS from it is not a proof.**

It decides which of the two rule tables a Look consults from the abstract
distance between the robots' **actual** positions. The continuous model decides
it from the **observed** position, and Definition 2.4 lets a Look find a robot
that is between its BeginMove and its EndMove at any point of the segment it is
traversing — the looker's own point included. So the co-located table is
reachable with the robots apart, and `fast_check` has no way to represent that.

The witness, carried in `--selftest`:

```
00s_01s_02s_10s_11s_12s_20s_21s_22s_00d_01d_02d_10d_11d_12d_20d_21d_22d__O1_S0_O0_O0_O1_H1_S2_O2_O2_S1_O0_S0_S1_H2_S1_S1_O0_H0
```

* `target/release/fast_check full 3 --light regular verify <code>` → `ASYNC Regular: PASS`
* `target/release/lasso_check full 3 --light regular --budgets 20000,400000 verify <code>` → `LIVELOCK`, 405 states, exhausted
* its 60-event certificate validates under `scripts/check_certificate_n.py`,
  which shares no code with either binary

In that certificate robot 0's Look at event 54 observes robot 1 at 3/4 while
robot 1 is actually at 1/2, flying to 1. The co-located rule fires with the
robots a quarter of the line apart.

The hole is **invisible for class-L algorithms**, whose two tables are equal,
which is why none of the earlier three-, four- and five-colour work could see
it. The seven three-colour solutions are certified by the repaired checker too,
and the two checkers agree on every class-L algorithm by construction.

`mod over` therefore offers **both** tables to a Look while the other robot is
in flight. It *adds* those successors rather than replacing any, so its model
has strictly more behaviours than `fast_check`'s: a PASS of this checker is a
PASS of that one, and *that* direction is safe by construction.
`--plain-fast-check` runs the original, for comparison only, and `--selftest`
requires the original to certify the witness and the repair not to — so neither
half of the claim is taken on trust.

Measured over the residue (`census`, 107 400 draws over all 537 apart parts):
`fast_check` as it stands certifies **0.446%** of this space that the repaired
checker does not — about 1.7 million algorithms per apart part, some 900 million
over the 537. Every one of them would have been reported as a solution.

### 4.1 The repair does not close the hole

The paragraph above establishes that the repair is *no weaker* than
`fast_check`. It does not establish that it is strong enough, and it is not.
Six algorithms are now known for which `fast_check` says PASS, **the repair
also says PASS**, and `lasso_check` returns LIVELOCK with a certificate
`scripts/check_certificate_n.py` validates from first principles. They are in
`fast-check-unsound-witnesses.json` with their certificates:

```
00s_..._22d__S0_S0_S1_S1_S0_S1_S1_S2_S2_S1_S0_O0_O1_H2_O0_S2_S2_H0   apart 306
00s_..._22d__S2_O0_S1_H1_S1_S1_S2_O0_H2_S1_S0_O0_O1_H2_O0_S2_S2_H0   apart 306
00s_..._22d__S2_H0_S1_S1_H1_H0_S2_S0_S2_S1_S0_O0_O1_H2_O0_S2_S2_H0   apart 306
00s_..._22d__S0_O0_S1_H1_H1_S0_H2_H0_S2_S1_S0_O0_O1_H2_O0_S2_S2_H0   apart 306
00s_..._22d__O0_H0_S1_O1_O0_H1_S1_H2_O2_S1_S0_O0_O1_H2_O0_S2_S2_H0   apart 306
00s_..._22d__H0_H0_S1_S2_O1_S0_H2_H0_O2_S1_O0_O0_S1_H2_O0_S2_S2_H0   apart 100
```

Reproduce one of them with:

```
A=00s_01s_02s_10s_11s_12s_20s_21s_22s_00d_01d_02d_10d_11d_12d_20d_21d_22d__S0_S0_S1_S1_S0_S1_S1_S2_S2_S1_S0_O0_O1_H2_O0_S2_S2_H0
target/release/fast_check  full 3 --light regular verify $A        # ASYNC Regular: PASS
campaign-cover/campaign_cover verify $A                            # ASYNC flight-aware: PASS
target/release/lasso_check full 3 --light regular verify $A        # LIVELOCK, 2558 states, exhausted
echo $A | target/release/lasso_check full 3 --light regular list --certificate \
    | python3 scripts/check_certificate_n.py /dev/stdin --light regular   # 1 of 1 validated
```

In every one of these six certificates the co-located Look happens with the two
robots at the **same** position while the other robot is in flight to somewhere
else, so the configuration is not gathered and the co-located rule fires. That
is a different case from the one §4 describes — there the robots are apart and
the *observed* position coincides; here the *actual* positions coincide and the
pending move is what keeps them ungathered — and the in-flight repair does not
address it.

Measured rates:

**Read these as rates for a conjunction, not for the shipped checker.** A YES
here means `src/bin/fast_check.rs` **and** the flight-aware repair in `mod over`
both certify, which is a strictly stronger predicate than the checker that
`paper/regular-lights.tex` describes. The rate at which the *shipped* checker
alone issues refutable certificates is a different number and is not measured
here, so 0.083% must not be quoted as the rate of the defect in the paper's
checker.

* over all 537 residue apart parts, 1 074 000 uniform draws: 3 of 3 629 YES
  verdicts are refuted by the lasso search — 0.083% of YES, 2.8e-6 of the
  space, about 581 000 algorithms over the residue;
* the three fall in **two** apart parts, 100 and 306.  Apart part 306 alone,
  20 000 draws: 4 of its 60 YES verdicts are refuted — **6.7% of its YES**;
* two apart parts swept to completion, 62 and 536, have 262 440 and 619 407
  YES fillings and `lasso_check` refutes **none** of either.  The failure is
  concentrated, not uniform.

`--selftest`'s control for this (`over N refuted algorithms: fast_check
certifies K of them, the repair 0`) samples 1196 refuted algorithms where the
event rate is about 3 in a million. It cannot see this and did not. Until the
abstraction is repaired again, `--yes-crosscheck 1` is the only setting under
which a YES is checked at all, and the campaign's YES column should be read as
"neither checker's verdict was contradicted", not as a theorem.

---

## 5. Measured numbers

One Apple M2 laptop — **4 performance + 4 efficiency cores** — `--light regular`,
`--budgets 20000,400000`, machine otherwise idle. Every number is measured.

### 5.0 What the rate does and does not depend on

The same fixed, deterministic workload (`census --nparts 537 --bench-n 200`,
107 400 draws) at four thread counts:

| threads | 1 | 2 | 4 | 8 |
|---|---|---|---|---|
| lasso search, undecided filling | 29.75 ms | 30.68 ms | 32.67 ms | 50.76 ms |
| lasso search, refuted filling | 0.690 ms | 0.715 ms | 0.752 ms | 1.223 ms |
| `fast_check` | 0.124 ms | 0.128 ms | 0.135 ms | 0.235 ms |
| wall clock | 119.5 s | 62.4 s | 33.6 s | 27.9 s |
| speedup over one core | 1.00x | 1.91x | 3.56x | 4.29x |

Across the four **performance** cores the cost of a filling is nearly flat
(+10% from one core to four) and scaling is close to linear, so a core-hours
figure does transfer between machines of like cores. Two things break that:

* **Unlike cores.** Adding the four efficiency cores raised the cost of a
  filling by 55% and bought only 1.2x more throughput. A "core" in a core-hours
  figure means a core as fast as the one measured.
* **A machine that is not idle.** This table first came out twice as steep
  (39.7 / 52.0 / 59.9 / 80.4 ms) because one unrelated job of ours was holding
  about one core. Nothing was wrong with the program; the measurement was taken
  on a busy machine and would have doubled the quoted cost of the campaign.

So `census` and `probe` print the occupancy they measured at and divide by that
and nothing else. To price a server, run `THREADS=<N> ./run.sh census 537 200`
**on that server, idle**.

### 5.1 The two rates, and how much apart parts differ

`./run.sh bench 3 200` at 4 threads, on three residue apart parts:

| | apart 0 | apart 179 | apart 358 |
|---|---|---|---|
| lasso search, refuted filling | 1.324 ms | 0.272 ms | 0.283 ms |
| witness + replay, per pattern | 13.96 ms | 3.42 ms | 11.92 ms |
| over-approximating checker | — | 0.114 ms | 0.114 ms |
| mean coverage per pattern | 9.59M fillings | 6.77M | 34.7M |
| of 200 sampled fillings | 200 NO | 171 NO, 16 YES, 13 UND | 198 NO, 2 UND |

Three apart parts differing by **4.9x in the cost of a refutation and 5.1x in
what a pattern covers** — and on the fillings that actually reach the checker
the spread is far wider still: a 1 000-leaf sweep of apart 0 measured
**196.7 ms** per filling against apart 179's **0.313 ms**, a factor of 600.
One apart part is not a measurement of the residue. The projection is driven
from `census`, which samples all 537.

The covered-test — what the walk pays at every node it visits:

```
  16 patterns:   7.4 ns/test
  64 patterns:  11.7 ns/test
 256 patterns:  24.3 ns/test
1024 patterns:  42.1 ns/test
```

At 9^9 nodes and 40 ns, a whole apart part's walk is about 4 s. The walk is
free; the checker runs are the job.

### 5.2 The census — the number the whole projection turns on

`census --nparts 537 --bench-n 200`, 107 400 uniform draws over **all** 537
residue apart parts — the hard population, not a proxy for it:

```
NO                             106 329
YES                                395
UNDECIDED, the checker looked      587
UNDECIDED, the budget ran out       89
fillings no pattern can cover    1 071 of 107 400 = 0.997% +- 0.030%
   per apart part: min 0.00%  median 0.50%  p90 2.50%  max 19.50%
```

Those five counts are deterministic — the draw is seeded — and come out
identical at every thread count. The rates are not; see §5.0.

The spread across apart parts is more than an order of magnitude, so the mean is
carried by the few worst. That, and not the standard error, is the error bar.
It is also what makes sharding uneven: shard by `i % N`, never by blocks.

### 5.3 Nine tenths of the cost buys no information

The headline "32.4 ms on an undecided filling" is a blend of two populations
that differ by **56x**:

```
587 exhausted (`exh': the checker looked)     3.93 ms each  -> 10.5% of the time
 89 cut off   (`trunc': budget ran out)     220.25 ms each  -> 89.5% of the time
```

The cut-off fillings are 13% of the undecided ones and **89% of the time spent
on them**. A `trunc` is not a statement about the algorithm — it is the budget
running out — so by far the largest single cost in this campaign is spent
learning nothing.

That is a knob, not a defect. Lowering `--budgets` makes the campaign much
cheaper and moves fillings from `exh` to `trunc`; raising it does the reverse at
a steep price. **Neither changes a single YES or NO**, because both verdicts are
theorems that no budget can take away. What the budget buys is only how much of
the undecided population is labelled "the checker looked" rather than "the
checker was cut off". Decide what that is worth before paying for it.

### 5.4 Why the leaf pipeline runs the cheap checker first

The over-approximating checker costs 0.137 ms on a filling nothing covers; the
lasso search costs 32.4 ms on the same filling. Deciding YES first and only then
reaching for the lasso search costs nothing in strength — a PASS is a proof, so
no lasso search could have refuted it — and if one did, that is a thing to
detect, which `--yes-crosscheck` and `settle` do.

### 5.5 The projection

The work is `537 x 3.863e6 = 2.07e9` uncoverable fillings, each costing
`fast_check + 63% x lasso`:

| measured at | cost/filling | total | wall clock on *this* machine |
|---|---|---|---|
| 1 thread | 18.87 ms | 10 873 core-h = **1.24 core-yr** | — |
| 4 threads (performance cores) | 20.59 ms | 11 867 core-h = **1.35 core-yr** | 123.6 days |
| 8 threads (all cores) | 32.21 ms | 18 560 core-h = 2.12 core-yr | **96.7 days** |

The 4-thread row is the transferable one: like cores, near-linear scaling. The
8-thread row shows why wall clock and core-hours disagree — the efficiency cores
make the job *finish sooner* while making it *cost more*.

**The planning figure is 1.2 to 1.4 core-years of M2-performance-core time**,
about 12 000 core-hours. On 64 comparable cores that is a little over a week;
on 256, under two days. Measure on the target before committing: these are M2
cores on an idle laptop, and §5.0 shows how far a measurement can move.

Phase 0 is small beside it, and was **run in full here**: 2 h 11 min wall on 3
threads, about 6.5 core-hours, re-deriving all 537 apart parts from the whole
387 420 489-index class-L space. Run it first on the server too — it is the
cross-check that the 537 are the right 537.

The patterns themselves add one `decide` plus one `witness` each — 0.27 to
1.32 ms + 3.4 to 14.0 ms (§5.1) — times the number of patterns an apart part
needs, which `probe` measures directly.

### 5.6 Two apart parts swept to completion — the unit, measured

Everything above is sampled. These two are not: every one of the 9^9 fillings
of each was classified, `END complete`, `audit` re-checked, and the pattern set
counted a second time by a Python script that shares no code with the walk.

|  | **apart 62** | **apart 536** |
|---|---|---|
| census percentile (uncoverable) | ~13th | ~65th |
| wall, one thread | **162.3 s** (idle) | **1344.2 s** (3 other cores busy) |
| covered by a pattern (NO, no run) | 387 105 506 | 385 235 622 |
| handed to a checker | 314 983 (0.0813%) | 2 184 867 (0.5640%) |
| NO total | 387 105 561 | 385 235 676 |
| YES | 262 440 | 619 407 |
| UNDECIDED, all `exh` | 52 488 | 1 565 406 |
| `trunc` / `cap` | **0 / 0** | **0 / 0** |
| patterns collected | 119 | 118 |
| checker runs | 314 983 | 2 184 867 |
| tree nodes visited | 572 023 | 2 596 600 |
| `settle` re-classifications | 0 | 0 |
| `no_nopattern` | 0 | 0 |
| cover audit | 952 ok, 0 fail | 472 ok, 0 fail |
| independent Python count of the pattern set | 387 105 561 = covered+no | 385 235 676 = covered+no |

Two things the sampled numbers do not show.

* **A hundred-odd patterns decide 99.4–99.9% of an apart part.** 119 patterns
  cover 387 105 561 fillings. The walk visits 572 023 tree nodes to do it, so
  the covering mechanism is not the cost — the uncoverable fillings are, as
  §5.2 says, and nothing else is.
* **Both of these parts cost 0.52 and 0.62 ms per uncoverable filling, not
  21.9 ms**, because neither contains a single `trunc` filling. The 21.9 ms
  mean is carried entirely by the apart parts that do. Do not price a shard
  from a part that has none.

Pattern sizes, over 4718 patterns from 60 apart parts: 54.6% read one
co-located rule, 36.4% two, 7.9% three, 0.9% four, 0.1% five, and one read
six. `scripts/cover_prototype.py` saw "one, two or three and none more" on one
apart part over 200 fillings; that was the sample, not the mechanism.

---


## 6. Running it

```
./run.sh selftest                 # --full; the two long ground truths included
./run.sh phase0                   # re-derive the 537 and cross-check the file
./run.sh census 537 200           # size the job on the real population
./run.sh probe 0,268 200000       # phase 1 on named apart parts, with rates
./run.sh sweep 0 8                # the campaign, shard 0 of 8
./run.sh audit 0 8                # re-read the results and re-check them
./run.sh certs 0 8 > certs.json   # and hand them to the external validator
```

`THREADS`, `BUDGETS`, `OUT` and `EXTRA` are environment overrides.

### Sharding

`--shard I/N` splits the 537 apart parts **interleaved**, `i % N == I`, because
their costs differ by more than an order of magnitude and contiguous blocks
would be badly unbalanced. Over-shard: with 537 apart parts, `N` up to about 64
still gives every shard several, and a shard that finishes early simply exits.

Each shard owns one results file, `out/results-I-of-N.log`, and nothing else.

### Checkpoint and resume

The results file **is** the checkpoint. One apart part is one record, written
under one lock and ended by its own `END` line, so a process killed at any
moment resumes at an apart-part boundary: a record without its `END` is
discarded on the next run and that apart part is swept again. There is no second
file to fall out of step with it.

Phase 0 checkpoints the same way into `out/phase0-I-of-N.log`: pass A by chunk,
recorded with its exact index bounds so a resume can never skip one, and passes
B and C as whole `P0PASS` records, because at a budget a hundred times pass A's
they are not cheap enough to redo on every interruption.

### Progress while it runs

One apart part is of the order of a **day** at the measured rate, so the
per-apart-part progress line is not enough to tell a working run from a wedged
one. Each worker therefore also prints a line every `--heartbeat` seconds
(default 300, `0` silences it) saying how far through the 9^9 fillings its walk
has got and what it has found, with the same split the summary uses:

```
    .. apart 179 0.16% of 9^9 | tested 20001 covered 590489 | NO 1 YES 13330 \
       UND(looked) 6669 CUTOFF 0 | pats 57 | 9s
```

`UND(looked)` and `CUTOFF` are never added together, here or anywhere else.
Phase 0's passes B and C report the same way.

The file's header names the space, the shard, every checker flag, every cover
knob and the build. A file that does not match is **refused**, not guessed at —
mixing two checkers' answers into one count is the failure a campaign whose
result is a count cannot absorb, and `campaign/RESULTS.md` §2.5 records that it
has happened here before.

The build id hashes the *source*, embedded at compile time, not the executable:
`rustc -O` is not byte-reproducible, so hashing the binary would refuse to
resume after an honest rebuild. The cost is that the file has to be called
`campaign_cover.rs` when it is compiled, which is the documented build command.

### Output, and the cap on it

Per apart part the record holds the walk order, every pattern (`PAT`, nine
characters, `.` for a slot the refutation did not read), every YES filling,
every UNDECIDED filling with its marker, the sampled certificates, the audit
result and eighteen counters.

`--max-out N` (default 1 000 000) caps the number of lines of each kind per
apart part. **The counters stay exact** and the record carries a `CAPPED` line,
so a capped run still reports the right numbers and says that its listing is
partial. The cap matters: an apart part can have tens of millions of UNDECIDED
fillings, and writing them all would be tens of gigabytes.

---

## 7. What `--selftest` covers, and what it does not

The first block is `campaign_dual`'s, transcribed with the model: the exact
FSYNC and SSYNC closed forms against from-scratch simulations, the readable
colours and readable positions against their definitions, the affine quotient,
the four `exh`/`rexh`/`trunc`/`cap` controls, and the ground truths with exact
expected sets (the 162 two-colour atomic algorithms, the seven three-colour
regular ones).

The second block is this campaign's:

```
apart part + filling <-> 18-rule code string, both ways
Cover's bitsets agree with Pat::matches on 40 000 fillings
the walk skips exactly the fillings the patterns cover
FSYNC and SSYNC verdicts do not move when the co-located rules do
480 covered algorithms replay the borrowed certificate, and the checker
    refutes each of them
0 certificates disagree with their own independent replay
changing a rule INSIDE the pattern breaks the replay 648/864 times
the 7 certified algorithms come out YES (and are not refuted)
the prototype's algorithm comes out UNDECIDED (marker exh), not NO and not YES
lasso_check refutes the witness, fast_check as it stands certifies it
the flight-aware repair does NOT certify it
over 447 refuted algorithms: fast_check certifies 2 of them, the repair 0
the repaired checker certifies the 7 with regular lights and none with safe
the repair costs the 7 nothing: fast_check certifies them too
```

`the walk skips exactly the fillings the patterns cover` is a differential test
against a second coverage counter that shares neither the bitsets nor the slot
order. `FSYNC and SSYNC verdicts do not move when the co-located rules do` is
what licenses the empty pattern for a refutation from either of those stages,
over 20 000 random re-fillings.

### Defects found and fixed in validation

Every one of these was in the build that was otherwise ready to ship, and each
was found by running the thing rather than reading it.

1. **The default residue path was relative to the repository root**, but
   `run.sh` cd's into this directory before launching and a server is sent
   `campaign-cover/` alone. Every gated mode — `phase0`, `census`, `probe`,
   `sweep` — aborted on the first file read. The campaign could not have
   started on the server at all. Paths now resolve by basename against the
   working directory, this directory and the executable's own, and
   `--selftest` checks that both data files load, so `run.sh` gates on it.
2. **`--cert-every 1` produced no certificates**, because the test was
   `pats % k == 1` and `n % 1` is always 0. The setting an operator reaches for
   to get the *most* external validation produced the *least* — silently. Now
   `(pats - 1) % k == 0`; identical for every `k > 1`.
3. **The summary read the cover-audit counters from the re-read results file**,
   which keeps only apart parts that reached `END complete`, while printing
   verdict counts beside them that came from memory and did include unfinished
   ones. A shard stopped by `--max-leaves` reported `cover audit: 0 ok, 0
   failed` when the audit had in fact run 170 times and failed none — a
   soundness control that looked as though it had never run. The counters now
   travel with the other counts.
4. **`certs` discarded every certificate from an unfinished apart part.**
   Discarding an unfinished part's *counts* is right — they are a partial
   tally. A certificate is not a tally; it is a self-contained execution that
   either replays or does not. They are now emitted and counted separately.
5. **The projection divided a rate measured at one occupancy by any core
   count asked of it** (`on 8 cores / 32 / 64 / 256`). See §5.0 for how far
   that can be wrong. It now reports only the occupancy it measured at.
6. **The projection blended `exh` and `trunc` into one "undecided" rate**,
   hiding that 89% of the campaign's cost is spent on fillings whose budget
   merely ran out (§5.3). The two are now priced separately.
7. **Phase 0's passes B and C were neither checkpointed nor instrumented.**
   Pass A is chunk-checkpointed, but B and C — tens of minutes at a budget a
   hundred times A's — were redone from scratch on every resume and printed
   nothing while they ran. They are now `P0PASS` records, and report progress.
8. **`audit` reported the whole residue as the shard's size**, so auditing a
   one-apart-part shard announced `537 of 537 apart parts were not finished`.
   It now shards by the same rule `sweep` does.
9. **No progress output inside an apart part.** One apart part is of the order
   of a day, so an unattended run printed nothing for a day at a time and a
   wedged worker was indistinguishable from a working one. Added `--heartbeat`.

Three of these (1, 2, 4) would have cost the operator work or evidence; three
(3, 5, 8) would have misreported a control, a cost or a shard's state; none of
them could have produced a wrong YES or NO. The one that came closest to
mattering is 3, for the reason the rest of this file keeps repeating: a control
that is not reported is not a control.

### Defects found by a second validation pass — the two that mattered

Both were found by doing the two things the first pass had not done: sweeping
an apart part to the **end**, and sweeping **many** apart parts.

10. **No apart part could be completed.** `ApartCounts::check` asserted
    `no + yes + und == 9^9`. But `no` counts only the fillings a checker ran
    on and refuted; the 387 million a pattern covers are NO as well and are
    counted in `covered` alone. The identity therefore held only for an empty
    cover, and the first apart part ever swept to the end — part 62, after
    197 s of work — panicked on it *inside the worker*, which loses the record
    (it is written only after `sweep_apart` returns) and aborts the whole
    shard. Every apart part would have done the same, so the campaign could
    not have produced a single complete record; days of server time per shard
    would have been spent and thrown away. Nothing exercised it: `selftest`
    never calls `sweep_apart`, and `probe` runs under `--max-leaves`, which
    marks the apart part INCOMPLETE and skips the check. The identity is now
    `covered + no + yes + und == 9^9`, in `check` and in `audit`;
    `print_summary` reports NO as `covered + no` (it printed **55** for an
    apart part with 387 105 561 refuted fillings); and `--selftest` carries a
    control on the shape of a completed tally, which the original build fails.
11. **The repaired over-approximation is unsound** — section 4.1. Found by the
    `settle` contradiction check firing on apart part 306 during a 60-part
    sweep. That check is in the right place and worked; what was missing was
    ever running enough apart parts for it to fire.

A third, cosmetic: `print_summary`'s `decide X ms/filling` divides `us_decide`
by `tested`, but `decide` runs only on the fillings `fast_check` did not
certify. On apart part 62 that is 0.426 ms printed against 2.553 ms measured,
a factor of 6 on the rate this project prices itself with.

### The wall-clock floor: one apart part cannot be split

`--threads` parallelises **across apart parts**, never within one: a worker
takes an apart part and walks the whole of its 9^9 fillings alone. Measured —
a shard holding a single apart part used one core with `--threads 4`.

So the campaign's wall clock has a floor set by its single worst apart part,
and the census says those are far above the mean:

| apart part | uncoverable | single-threaded |
|---|---|---|
| median | 0.50% | 11 core-hours = 0.5 days |
| mean | 1.00% | 22 core-hours = 0.9 days |
| p90 | 2.50% | 55 core-hours = 2.3 days |
| worst seen | 19.50% | 432 core-hours = **18 days** |

**No number of cores finishes this campaign in under about 18 days as it
stands.** Three consequences:

* Start the worst apart parts first, or they become the tail. `--shard i % N`
  spreads them, but does not order them.
* 537 apart parts over N cores needs `N <= 537`, and well under it: at N = 256
  more than half the machine idles through the tail.
* To go below the floor, the walk itself has to be split — fix the first one or
  two slots of the walk order and give each of the 9 (or 81) subtrees to a
  different worker. That is sound as it stands (each subtree builds its own
  cover; a cover only ever *skips* work, so a split cover costs coverage, never
  correctness), but the `SPACE EXHAUSTED` accounting would have to be summed
  across subtrees rather than asserted per apart part. **It is not implemented**
  — it is the first thing to build if 18 days is too long.

### Residual risk

* **The model.** Everything the search explores is a legal execution of the
  exact continuous model, and `--selftest` checks the readable colours, the
  readable positions and the quotient against their definitions rather than
  against a verdict. It cannot check the definitions themselves. If
  `paper/two-colour-impossibility.tex` §2 is not the model intended, every NO
  here is about a different model.
* **The repaired over-approximation is still unsound.** This is no longer a
  risk but a measured fact: see section 4.1. The repair closes the in-flight
  hole it was built for and leaves at least one more open, and six witnesses
  are known. Until that is fixed, a YES from this campaign is not a theorem.
  Nothing in it touches the NO side.
* **UNDECIDED is not small.** At 0.997% of each apart part's 9^9 fillings the
  undecided population is in the millions per apart part. It is a statement
  about these two checkers at these budgets, and about nothing else.
* **The cap.** With `--max-out` the listings are partial by design. The counts
  are not.
* **Certificates that do not extract.** A refutation whose lasso cannot be
  rebuilt below `--witness-ceiling` is still a NO, but it contributes no
  pattern and is counted separately as `no_nopattern`. It costs coverage, never
  soundness.
