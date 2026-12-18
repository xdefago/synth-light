# `campaign-settle` — the census, the undecided enumeration, and what non-rigidity allows

One standalone campaign. One binary, one source file, plain `rustc -O`, no cargo,
no crates.io, no network, nothing from the repository needed at run time.

```sh
rustc -O -o campaign_settle campaign_settle.rs     # or just ./run.sh
./run.sh selftest        # the gate.  Every job refuses to launch without it.
./run.sh fixtures        # the second half of the gate: the Python replays.
./run.sh jobs            # what it offers and what each job re-derives
./run.sh probe <job>     # MEASURED per-candidate cost, ON THE MACHINE THAT WILL RUN IT
```

Every job runs **four transition relations over the same candidates in one
pass**, so every published figure is re-derived at the moment the new one is
computed. A published figure the shipped column does not reproduce **VOIDS the
run**, and so does a containment that holds by construction being violated.

Gate status of the binary in this directory, measured:

```
build          rustc -O, 10.18 s CPU / 4.61 s wall, no diagnostics
build id       913a6d585a212ad3      (`./campaign_settle jobs` prints it)
./run.sh selftest     50 ok, 0 FAILED, exit 0, 24.93 s CPU / 25.2 s wall, 1 thread
```

The build id is a hash of `campaign_settle.rs` itself, so the line above pins the
binary in this directory to the source beside it, and a checkpoint written by a
different source is refused rather than merged.

---

## 1. THE JOBS

Costs in this table are **measured on this laptop, this build, one thread, all
four columns** — or they are absent, and the probe command that will measure
them on the server is given instead. Nothing here is projected from anything.

| job | space | published figure re-derived | what a result settles | cost |
|---|---:|---:|---|---|
| `n2-classl` | 1 296 | **0** | Control. The atomic zero at two colours is a **silence**, not a theorem, and Option R can break a silence. A `GAINED` here is a new two-colour atomic solution. | **measured 0.01 CPU-s** (whole job, by `selftest`) |
| `n2-atomic` | 1 679 616 | **162** | Every one of the 162 has co-located rules differing from its apart rules, so **every one of those `PASS`es rests on the broken step**. This job says how many survive. | `./run.sh probe n2-atomic 10000` |
| `n2-atomic-all` | 1 679 616 | **324** | The unreduced figure, and whether the colour-permutation symmetry reduction is still sound under the corrected relation (`324 = 2 × 162` must still hold). | `./run.sh probe n2-atomic-all 10000` |
| `n3-rule` | 19 683 | **7** (pipeline 19 683 / 9 045 / 2 496) | The cheapest **informative** provenance test of the whole binary: a four-column run that must give back 7. Run it first. | **measured 6.87 CPU-s** (whole job, by `selftest`; 6.87–6.90 over three runs here) |
| `n3-rule-atomic` | 19 683 | **129** | The same, at a figure large enough that reproducing it by accident is not credible. Run it second. | **measured 6.63 CPU-s** (whole job, by `selftest`; 6.63–6.66 over three runs here) |
| `n3-exhaustive` | 387 420 489 | **7** | The *growing* direction over the whole class-L space. Clauses 1–3 are known lossless **only for the shipped relation**; Option R can add a solution anywhere in the 387 million. | `./run.sh probe n3-exhaustive 10000` |
| **`n4-opp-regular`** | 6 718 464 | **39 182** (the paper calls it a lower bound) | **The headline.** Δ1/Δ2 can remove members, Δ3 can add them, and the class-L argument covers neither direction. | `./run.sh probe n4-opp-regular 10000` |
| `n4-free-regular` | 136 048 896 | — | **Conditional** — see §3. Clause 4's losslessness was measured over the 39 182 under the **shipped** relation only, so it is re-opened exactly if `n4-opp-regular` gains members. | `./run.sh probe n4-free-regular 10000` |
| `n5-opp-regular` | 5 904 900 000 | — **BLOCKED** | Optional control that the pipeline returns positives at five colours. **Do not run it**: the figure it was to re-derive cannot be located. §5.2. | do not probe until §5.2 is settled |
| `cover --sweep` | 9¹⁸ = 150 094 635 296 999 121 | — (537 residue apart parts, re-derived) | **(C), open question 4**: every three-colour distance-aware regular-light algorithm that neither checker decides, as a classification NO / rigid-YES / UNDECIDED. | `./run.sh cover --probe`, after `./run.sh cover --selftest` |

### What a probe tells you, exactly

`./run.sh probe <job> [samples]` runs the four columns over a **strided** sample
of that job's own space and prints, per job:

```
  sample                 : K strided candidates
  reached ASYNC          : m of K (p %)          <- the only candidates that cost anything
  measured               : x.xxxx ms per candidate, ALL FOUR relations, 1 thread
  PROJECTED WHOLE JOB    : <CPU time>            <- measured rate x space, nothing else
  yes in the sample      : shipped / corrected / closed / nonrigid
                           (lost, gained, rigid-not-closed)
```

The `yes in the sample` line is the one to read before the cost line: a probe
that already exhibits a `GAINED` has settled §3's branch point before you have
spent anything.

**A probe is an order of magnitude, not a budget.** Cost is not uniform across
these spaces — `campaign-cover` measured a **600×** spread across apart parts at
three colours and `campaign-dual` a **71×** spread across contiguous five-colour
shards — and a strided sample prices the *average* candidate, not the worst
shard. This project has twice been handed a projection wrong by more than 20×
because a rate measured on an easy population was used to price a hard one.

**The one ratio that is measured here, and must not be multiplied by anything.**
`campaign-recheck` projected `n3-rule` at 0.5 CPU-s and `n3-rule-atomic` at
0.3 CPU-s for **two** relations. This binary runs **four**, and column 3 explores
the whole state space per algorithm rather than only what a Look reaches:

| job | campaign-recheck, two relations (projected, **not** re-measured) | here, four columns (**measured**, 1 thread) | ratio |
|---|---|---|---|
| `n3-rule` | 0.5 CPU-s | **6.87 CPU-s** | 14× |
| `n3-rule-atomic` | 0.3 CPU-s | **6.63 CPU-s** | 22× |

One machine, one build, two points. It is here to say that `campaign-recheck`'s
cost table is the wrong order of magnitude for this binary, **not** to supply the
right one. Probe.

### Memory, for deciding how many shards fit

Measured by `selftest` on this machine, per thread:

| | shipped | corrected |
|---|---:|---:|
| n = 3 | 2.04 MB | 1.36 MB |
| n = 4 | 6.45 MB | 4.30 MB |
| n = 5 | 15.75 MB | 10.50 MB |

Columns 3 and 4 allocate within the same order; the figure to plan against is the
shipped column times the number of threads per shard.

---

## 2. WHAT THIS CAMPAIGN CANNOT SETTLE

Read this before reading any number it produces.

### 2.1 It does not certify anything under non-rigid motion, and this technique never will

**Non-rigid certification is not included.** Column 4 (`nonrigid`) is carried,
run on every candidate of every job, and reported — and its `PASS` set is
**measured empty at every scale tested so far**: 0 of the seven at three colours,
`UNCERTIFIED` for `Reg4` and `Reg6`, 0 of 1 296 in the Lemma 3.3 family. An empty
`PASS` set is **not** an impossibility result (`sec:semidecidable`); it says this
technique certifies nothing there.

The acceptance condition proposed for (A) — keep `FAR`, allow a short landing
`FAR → FAR`, forbid that edge inside an accepting cycle — **is unsound, and is
not implemented.** Its premise is refuted by two executions in `proof/`, both
replayed by `./run.sh fixtures`; §4.1 gives them. It also buys nothing: it
certifies 0 of the seven, exactly as the honest non-rigid relation does.

Column 3 (`rigid-closed`) is a genuine non-rigid theorem, but **only for the
sub-δ tail** — executions whose convex hull ever falls to δ. Both exhibited
non-rigid livelocks keep the hull at 99.2 and at 10δ for ever. The strictly
non-rigid residue is untouched by every column of this binary.

So: **no algorithm in this repository is certified under non-rigid motion by this
campaign.** The only route to a non-rigid *theorem* about the gap between
columns 2 and 4 is the refuter of §6, which exhibits an execution — and that is
**a server job against `src/bin/lasso_check.rs`, not implemented here.**

### 2.2 An UNDECIDED set is not a set of algorithms that work

`cover`'s output has three classes and they are not two. `UNDECIDED` means
*neither checker decided it*: the over-approximation did not certify it and the
under-approximation did not refute it. That is a **silence on both sides**.
`UNDECIDED` is never added to YES anywhere in this binary, and its four-way split
`exh / rexh / trunc / cap` keeps "the checker looked and found nothing" apart
from "the budget ran out". Neither is a result about the algorithm.

For the same reason **no verdict from the four ASYNC columns is ever printed as
`fail`.** Every one of them over-approximates: a `PASS` exhibits a proof, and a
non-`PASS` exhibits nothing whatever. `list` and `verify` print `UNCERTIFIED`.
The word matters because `campaign_settle list` is designed to be joined against
`lasso_check list`, which **under**-approximates and whose negative verdict
exhibits an execution; the two must not be read with the same word.

The one place `fail` still appears is `verify`'s **FSYNC** and **SSYNC** lines,
and there it is correct: those two filters *restrict* the adversary — one
schedule, `end_move` pinned — so a negative verdict from them exhibits a concrete
non-gathering run and **is** a refutation. The polarity really is opposite, and
`verify` prints four lines saying so immediately underneath. (`mod cover` also
prints `fail` in its own single-algorithm diagnostics; see Appendix A.)

### 2.3 The whole YES side rests on a simulation obligation that is tested by sampling, not proved

Every `PASS` in every column is sound only if the abstraction **simulates** the
exact model: every transition the real model can take has a matching abstract
transition. That obligation is not proved anywhere in this repository. It is
**tested**, by `differential`, which replays sampled walks of the exact model and
checks that the abstract relation follows them. Measured in the `selftest` run
that gates this build: four differentials, **104 271 / 105 485 / 105 336 /
105 567 events, 0 unmatched and 0 false terminals** in each, every one with its
`coverage non-vacuous` guard; and a negative control that catches the shipped
relation at **450** unmatched in 87 669 events (distance-aware) and **229** in
101 487 events (class L).

A sample is not a proof. If the simulation obligation fails somewhere the sampler
never reached, **every `PASS` in every column is void** — which is precisely how
the original `fast_check` defect survived: it was true for years, in a published
artefact, under a validation battery.

The shipped column exists so that this failure mode is at least *visible*: if the
transcription of `fast_check` in this binary does not reproduce the published
figure, the run is VOID and nothing else in it is believable.

### 2.4 `src/promela/Robots.pml` still carries the original defect

**This campaign does not repair it.** The file in the tree today has **three**
defects, all verified at the line numbers given (§8):

* **line 33** — `obs.same_position = position == SAME;` — defect 1 verbatim;
* **line 39** — the in-flight destination collapse, which offers only `MISS`;
* **line 82** — `end_move(FAR, ·) = NEAR`, unconditionally: the same false
  progress argument as the dead ranking conjecture, hard-coded.

**Consequence, stated plainly:** the SPIN cross-validation the paper relies on was
run against a model carrying the same bug as the checker it was validating. Until
the patch of §8 is applied and the battery re-run, the paper's §Validation
attests only that the Rust reproduces defective Promela. §8 gives the patch and
the validation plan; **running SPIN is a server job.**

### 2.5 Five more things it cannot do

* **It cannot re-derive 299 538.** That figure occurs nowhere in this repository
  (§5.2). `n5-opp-regular` carries no published figure and refuses to be run
  against a number nobody can locate.
* **It cannot tell you whether 39 182 was computed over this space.** It
  re-derives what the shipped relation gives over `n4-opp-regular`'s space. If
  the published figure came from a different space, the job VOIDs — and the VOID
  does not say which of the two explanations is true.
* **It cannot claim column 3 is strictly stronger than column 2.** No algorithm
  is known on which rigid passes and rigid-closed fails. The campaign counts
  `rigid_not_closed` and lets the census answer; until it is non-zero, the
  separation is a conjecture.
* **It cannot refute anything.** Nothing this binary prints is a refutation.
  Refutations in this repository come from `lasso_check`, `campaign_dual` and the
  certificates, each of which exhibits an execution.
* **Two gates in this directory have not been run here.**
  `campaign_settle cover --selftest` (a separate ~5 000-line body) and
  `./run.sh selftest --full` are unmeasured on this machine. `--full` must be
  budgeted from `./run.sh probe`, **never** from the plain selftest's 25 s.

---

## 3. ORDER OF OPERATIONS

### Step 0 — the gate, every time

```sh
./run.sh selftest          # 50 ok, 0 FAILED, measured 24.93 CPU-s here
./run.sh fixtures          # the five Python replays; §10 prices them at 0.03-0.21 s each
```

`run.sh`'s `gate()` runs both before every `run`, `cover` and `disjoint`. A
fixture that cannot be run is reported `SKIPPED` and **counted as a failure** —
a gate that cannot see is not a gate. Before any cover work, also
`./run.sh cover --selftest`, which `run.sh` runs as a second gate.

### Step 1 — probe, then run, in this order

```
  n3-rule          ->  n3-rule-atomic   ->  n2-classl
  ->  n2-atomic    ->  n2-atomic-all
  ->  n4-opp-regular                    <- THE HEADLINE
  ->  n3-exhaustive
  ->  n4-free-regular                   <- only if n4-opp-regular GAINED
  cover --phase0   ->  cover --sweep    <- independent of the above; start it in parallel
```

Probe immediately before each (`./run.sh probe <job> 10000`), on the machine that
will run it, and read the `yes in the sample` line before the cost line.

**Why `n3-rule` first.** It is a whole job, four columns, **measured 6.87 CPU-s**,
and it must give back 7. It is the cheapest run that would detect a
mis-transcription of any of the four relations. If it VOIDs, every other number
in this campaign is worthless and nothing else should be launched.

**Why `n3-rule-atomic` second, and why `n2-classl` is not first** even though it
costs 0.01 s: `n2-classl`'s published figure is **0**. *Reproducing a published
zero is not provenance* — a relation that certifies nothing reproduces it
perfectly. The first informative provenance tests are 7 and 129.

### Step 2 — which results make later jobs unnecessary

| if | then |
|---|---|
| `n4-opp-regular` finishes with **`GAINED` = 0**| **`n4-free-regular` is unnecessary.** Its only reason to exist is that clause 4's losslessness was measured over the 39 182 under the shipped relation only. If the corrected relation adds no member, there is no member for clause 4 to fail on, and 136 048 896 candidates need not be swept. |
| `n3-rule` finishes with **`GAINED` = 0** | `n3-exhaustive` is **not** thereby unnecessary — it is the *growing* direction over a space 19 683× larger — but it drops from urgent to optional, and can be deferred behind `n4-opp-regular`. |
| any job produces a rigid-certified set | `./run.sh resafe <job>` re-derives that job's **safe** zero from the winners alone, by `Certified(safe) ⊆ Certified(regular)` (the light is read at exactly one site, `Checker::readable`). **A safe sweep of 387 420 489 is never needed.** |
| `n2-atomic` reproduces 162 **and** `n2-atomic-all` reproduces 324 | the symmetry reduction is still sound under the corrected relation, and no later job needs to be run unreduced. |
| **column 4 measures 0 everywhere** | **nothing becomes unnecessary.** This is a silence (§2.1). It does not close the non-rigid question and it does not license skipping the refuter of §6. |

### Step 3 — where a surprising answer stops the run

Stop, do not resume, and come back for a decision:

1. **Any VOID** — `PROVENANCE FAILURE` or `CONTAINMENT VIOLATION`. `job` exits 1,
   `audit` exits 1, `run.sh` prints the VOID banner and refuses. **Resuming
   cannot fix a provenance mismatch**: resuming re-scans a space, it does not
   change what a relation computes. Settle the provenance or the transcription
   first.
2. **`GAINED` > 0 anywhere.** Each `GAINED` member is a **new theorem about the
   rigid model of Option R** — which is not the model
   `paper/two-colour-impossibility.tex` §2 currently describes. Do not publish a
   `GAINED` set before §2 is restated. This is a paper decision, not a compute
   decision.
3. **`LOST` > 0 anywhere.** A `LOST` member is *not* refuted — the corrected
   over-approximation merely declined to certify it. Before any paper text
   changes, send the `LOST` set to the checker that exhibits an execution:
   `./run.sh disjoint`, or
   `grep LOST out/YES-<job>.txt | cut -d' ' -f2 | lasso_check -L full <n> --light <light> list`.
4. **Column 4 `PASS` > 0 anywhere.** The non-rigid `PASS` set is expected empty.
   A non-empty one is either a genuine non-rigid certificate — a new result, which
   must be replayed by `scripts/check_certificate_n.py` before it is believed — or
   a mis-transcription of `AbsFar`. Either way it is a decision, not a
   continuation.
5. **`rigid_not_closed` > 0.** The first algorithm separating columns 2 and 3.
   Nothing in this repository has produced one. Exhibit it before continuing.
6. **`./run.sh disjoint` finds a non-empty intersection.** A rigid `PASS` and a
   `lasso_check` `LIVELOCK` on the same algorithm is a contradiction *in the same
   model*. That is exactly what the original defect produced. Stop everything.
7. **`--max-record` hit.** Not a stop: the **counts are exact** and the YES
   **file is short**. But that YES file must not then be used as a population for
   `resafe` or `disjoint`. `run.sh` detects it and forces a non-zero audit.

Not a stop, but do not mistake it for one: `audit` printing `INCOMPLETE -- these
numbers are not a result` means shards are missing or truncated. That one **is**
fixed by re-running in the same directory, which resumes from the checkpoints.

---

## 4. The decision on non-rigidity, and what each column is

**The campaign does not ship the ranking condition.** It certifies three things
and prices the fourth.

| column | what a `PASS` is a theorem about |
|---|---|
| 1 `shipped` | **nothing**. `src/bin/fast_check.rs` verbatim, unsound. Provenance only: it re-derives the published figure inside the same binary, in the same pass, that computes the new one. |
| 2 `corrected` | **rigid motion**. `src/bin/fast_check_fix.rs`. The certifying column. Every positive is labelled `RIGID`. |
| 3 `rigid-closed` | **rigid motion + the sub-δ tail of non-rigid motion**. A genuine non-rigid theorem, for that tail. Labelled `RIGID+SUBDELTA`. |
| 4 `nonrigid` | **non-rigid motion**, and only on a `PASS`. The `PASS` set is expected empty and is reported **measured**. |

All four over-approximate, so a non-`PASS` in any of them is `UNCERTIFIED`, never
a refutation (§2.2).

### 4.1 Why the ranking condition is dead — and *not* for the reason proposed

The conjecture was: in the honest non-rigid abstraction, keep `FAR`, allow a short
landing `FAR → FAR`, and forbid that edge inside an **accepting** cycle, because
infinitely many such steps are impossible at a fixed δ.

The test proposed for it was: run it against the known non-rigid livelocks and
call it dead if it certifies an algorithm they refute. **That test comes back
negative, and it is reported here as negative rather than as support.** Measured,
10.3 s, against `proof/nonrigid_rank_check.py`:

```
all-ToOther  (the algorithm proof/nonrigid_ranking_counterexample.py refutes)
   n=2  honest non-rigid PASS=False (2604 states)   ranking-pruned PASS=False (2604 states)
   n=3  honest non-rigid PASS=False (5859 states)   ranking-pruned PASS=False (5859 states)
1296 two-colour algorithms carrying apart(0,0) = (keep 0, ToOther)
     [the Lemma 3.3 family of proof/nonrigid_short_far_witness.py]
   PASS under the ranking condition : 0        PASS under the honest non-rigid : 0
```

It is dead on two other grounds, both **exhibited**, both replayed by
`./run.sh fixtures`:

1. **Its premise is false.** The condition is sound iff every fair gather-free
   infinite execution takes only finitely many short-landing `FAR → FAR`
   `END_MOVE`s. Two executions in `proof/` refute that at a fixed δ.

   * `proof/nonrigid_ranking_counterexample.py` (0.05 s) is **periodic** — it
     returns to its start configuration, so its abstract image is literally a
     finite cycle — with **9** `FAR → FAR` `END_MOVE`s per period, **3** of them
     genuinely short, and a gap running **10 → 4 → 6 → 10 *inside* one period**.
     Because it is a cycle, no implementation of "forbid this edge inside an
     accepting cycle" — edge deletion or acceptance level — can reject it.
   * `proof/nonrigid_short_far_witness.py` (0.03 s) gives **240** short
     `FAR → FAR` `END_MOVE`s in 1 603 events, 6 per round and constant, with the
     hull going 100 → 99.21875 against a limit of 99.21875 ≫ δ = 1.

   The *Rigidity* argument in `src/bin/fast_check.rs` conflates the δ constraint,
   which is a **lower** bound on distance travelled, with an upper bound on the
   residual gap, and assumes a monotone gap that both witnesses exhibit as
   non-monotone.

2. **It fails this repository's own differential** — the same test, with the same
   power, that caught the original `fast_check` defect.
   `proof/nonrigid_rank_differential.py` (0.05 s): the honest non-rigid relation
   followed all **484** exact states with no unmatched transition; the pruned
   relation reported `UNMATCHED at exact event 9 of 484`.

And it buys nothing: `proof/nonrigid_rank_check.py seven` (0.21 s) gives
**rigid 7/7, honest non-rigid 0/7, ranking condition 0/7**. The obstruction is not
the cycle the `fast_check` module documentation blames.

### 4.2 What *is* new, and it is exhibited

Column 3. Once the convex hull of the live points falls to δ, the `BM` rule

```
    |land − pos| ≥ min(δ, |dest − pos|)
```

forces `land = dest`, because every destination is then within δ of the mover and
the minimum is `|dest − pos|` itself. So the **suffix** of any non-rigid execution
whose hull reaches δ is rigid and confined to `{SAME, NEAR}`, and the hull never
grows — measured, `proof/hull_invariant_check.py` (0.15 s): **0 hull growths,
1 116 shrinks, 15 658 exact non-rigid events**, so the zero is not a silence.

The hole in that reduction is that the sub-δ suffix starts **mid-cycle**, and
`AbsSpec.init_states` (`scripts/abstraction_spec.py:32`) starts both robots at a
Look with pending `STAY`. A plain rigid `PASS` therefore does not cover the
suffix. Column 3 closes the hole by starting from **every** abstract state of
class `SAME` or `NEAR` — all 2 × 180² = 64 800 at three colours, confirmed by
`selftest` (`rigid-closed initial states at n=3: 64800 of 64800`). Measured:

```
algorithm                                   rigid  rigid-closed(sane)  rigid-closed(all)
the seven 3-colour class-L solutions        7/7          7/7                 7/7
```

and the negative control: **60 random three-colour class-L algorithms, rigid 0/60
and rigid-closed 0/60** — so the widened check does reject, and the 7/7 is not a
vacuous "accept everything".

Taking *every* `SAME`/`NEAR` state rather than a hand-pruned "sane" subset is what
this binary ships: it needs no argument about which mid-cycle states a real prefix
can leave behind, and a larger initial set can only make the verdict harder.

---

## 5. (B) The re-census — nine jobs, four columns in one pass

`./run.sh jobs` prints the table; `./run.sh run <job> [NSHARDS]` runs one. §1 is
the table with spaces, published figures and costs.

### 5.1 The two one-liners, which are not jobs

`./run.sh resafe <job>` re-verifies a job's regular winners with `--light safe`
under the corrected relation. By the containment

```
    Certified(safe) ⊆ Certified(regular) ⊆ Certified(atomic)
```

— the light is read at exactly one site, `Checker::readable` — this re-derives the
three- and four-colour **safe zeros** without sweeping anything. A `PASS` there
would mean one of the two checkers is unsound. An `UNCERTIFIED` there is **not**
why the safe zeros are theorems: they are theorems because `campaign_dual` and the
two-colour certificate exhibit executions.

`./run.sh disjoint [K] [SEED]` draws a population, runs this binary's corrected
column and `lasso_check` over it, and intersects `PASS` with `LIVELOCK`. The
intersection must be empty.

### 5.2 A provenance defect to settle before the five-colour job is specified

This campaign was asked to treat **299 538** as the five-colour regular sample
figure. **That number does not occur anywhere in this repository.** `grep -rn`
over the tree returns nothing for it. What `campaign/RESULTS.md:504` records is

```
| 5 col, rule clauses 1–4 (shard 0/2000) | 5 904 900 000 | 2 952 450 | 1 436 203 | 1 097 494 | — | 133 450 | — |
```

i.e. **133 450**, in shard 0/2000. By this campaign's own rule a provenance
mismatch voids a run, so either 299 538 has a source outside the repository or it
is wrong. `n5-opp-regular` carries no `published` figure for that reason and
**must not be run against a number nobody can locate**: run it as
`--shard 0/2000` against 133 450, or find the source of 299 538 first.

---

## 6. (A′) The non-rigid refuter — a SERVER job against `lasso_check`, not this binary

This is the only job that would produce non-rigid **theorems**, because a
`LIVELOCK` exhibits an execution. It is **not implemented here**: it is three
localised changes to `src/bin/lasso_check.rs`, which is the under-approximating
refuter and is deliberately kept as a separate, independently validated artefact
— re-implementing a refuter inside this campaign would mean a second unvalidated
one, and a disagreement between the two would then be uninformative.

All three changes are sound for an under-approximation (they restrict the
adversary or add legal behaviour, and a `LIVELOCK` survives both).

1. **`src/bin/lasso_check.rs:771`** — the comment `// rigid motion: the commanded
   move completes`, implemented at line 773 as `t.v[3*i+2] = s.dest(i)`. Replace
   with a branch at `BeginMove` over a **finite set of landing fractions**, each
   satisfying `|land − pos| ≥ min(δ, |dest − pos|)`. The added transitions are
   legal non-rigid moves, and sampling finitely many of them is a restriction, so
   a `LIVELOCK` stays sound.

2. **`normalise()`, `src/bin/lasso_check.rs:626`** — verified: it translates to
   minimum 0 **and divides by the gcd**. The gcd division is a *scaling*, and
   scaling is the one symmetry a fixed δ forbids. Replace with translation **and
   reflection**, scale preserved. L2 then needs φ to be an isometry rather than an
   affine map, which is what the new key gives. **Budget for the consequence:**
   the quotient coarsens in one direction and refines in another, so `COORD_CAP`
   overflow (`capped`) becomes more likely and `UNKNOWN-cap` will rise.

3. **A `--delta` flag** plus a rational grid of mesh `1/M` inside the hull — a
   restriction of the adversary, hence sound. Arithmetic, not a projection: at
   most `(M·|Hull₀| + 1)⁶` geometric states before the phase/colour product, so at
   `|Hull₀| = 1` and `M = 6` that is `7⁶ = 117 649`.

Per algorithm the verdict is one of `LIVELOCK` (rigidity provably bought this
certificate — an exhibited execution), `UNKNOWN-exh` (a budget-independent
silence), `UNKNOWN-trunc`, `UNKNOWN-cap`.

**Gates.** It *must* find a livelock for `all-ToOther` —
`proof/nonrigid_ranking_counterexample.py` is the known-answer fixture, and
`./run.sh fixtures` replays it — and every certificate it produces must replay
through `scripts/check_certificate_n.py` with its landing check extended to the δ
constraint.

**Population**: the rigid-certified sets from §5 — the seven, the re-derived
four-colour set, `Reg3`, `Reg4`, `Reg6`.

---

## 7. (C) The undecided enumeration — `campaign-cover`, unblocked

```sh
./run.sh cover --selftest       # its own gate: the quotient, the flight model, the cover algebra
./run.sh cover --phase0         # re-derive the 537 residue apart parts and cross-check them
./run.sh cover --probe          # ITS per-part cost, measured
./run.sh cover --sweep --shard i/N
```

The mechanism is `campaign_cover`'s and is kept: apart-independence collapses
9¹⁸ = 150 094 635 296 999 121 to **537** residue apart parts (phase 0
**re-derives** them and cross-checks `residue-3col-regular.txt`, never reading it
as input), and covering collapses each part's 9⁹ fillings because a refutation
reads only **1 to 3** of the nine co-located rules and therefore covers 9⁶–9⁸
fillings at a time. **0.997 % ± 0.030 %** of fillings are reached by no pattern
and carry the whole cost.

**The single change, which is what unblocks it.** `campaign_cover`'s YES side
called the old `fast_check` — its own README's box says the YES column is not
sound, and 3 of its 3 629 YES verdicts were refuted by `lasso_check` over the
residue. Its `mod over` is deleted here and replaced by a shim of the same name
and the same signatures onto this binary's four columns, so **all 25 call sites
are unchanged** and a YES is now a `RIGID` theorem. `flight_aware`, which used to
pick between that file's two over-approximations, now picks between the
**shipped** relation (`false`, for the comparisons that want a known-wrong
baseline) and the **corrected** one (`true`, the default).

Cost discipline in the shim: a YES verdict costs **two** graph builds, not four.
Columns 3 and 4 are computed only for candidates the rigid column certifies,
because they are refinements *of* a positive.

The NO side is untouched, and needed no repair: a refutation exhibits an
execution, every refuting artefact in this repository already models rigid motion
(`proof/check_certificate.py:113`, `src/bin/lasso_check.rs:771`,
`campaign-dual/campaign_dual.rs:976`, `campaign-cover/campaign_cover.rs`), Δ3
deletes non-rigid behaviour an execution never used, and Δ1/Δ2 add adversary
behaviour, which cannot invalidate an exhibited execution.

`UNDECIDED` keeps its four-way split `exh / rexh / trunc / cap`, and the summary
**never adds UNDECIDED to YES**.

**Settles:** open question 4, as a classification of 9¹⁸ into NO / rigid-YES /
UNDECIDED, with YES finally meaning something — and see §2.2 for what the
UNDECIDED class is not.

### 7.1 Units: a sweep that can be killed (`--split`, `--only`)

```sh
./run.sh cover sweep --split 5 --only 77,278,400 --threads 32 --out DIR
./run.sh cover audit --split 5 --only 77,278,400 --out DIR      # the same two options
```

**What it repairs.** The sweep used to write one record per apart part, when
the part was finished, and one worker walked one part. The first LIP6 run (12
cores, 1000 hours) was killed at its walltime with twelve parts in flight. Part
77 had then been walked for 41.7 days and stood at 87.70 %; part 278 for 27.8
days, at 44.52 %. Both were lost, and neither fits in one 1000-hour job. Part
400 had stopped at `--max-leaves` at 91.59 %, which leaves it `INCOMPLETE` for
good.

**The unit.** `--split D` cuts every apart part into 9^D units: the fillings
whose first D slots, in the walk order of the part, spell the unit's number in
base 9. A unit holds 9^(9−D) fillings (6 561 at D = 5) and is written as its own
record. A killed run resumes at a unit and loses, per worker, at most the unit
it was in. `--max-leaves` now bounds a unit, so at D ≥ 2 it can no longer stop
anything. `--split 0` is the old sweep, one unit per apart part.

**Seeding is done once.** The walk order of a part comes from its seed patterns,
and a unit is a prefix *in that order*. So the seeding is written to the results
file before any unit of the part is walked, and a resumed run reads it back and
never computes it again.

**The pool.** A pattern of an apart part refutes every filling of the part that
agrees with it, whichever unit found it. A unit therefore starts from the
*pool* of its part: the seed patterns, then the patterns of the units of the
part that were finished **and written** when it started, in file order. Its
record says how many of them it started from, so what a record claims can be
recomputed from the records before it, however the run ended. The workers take
the units in order and so share one apart part between them.

**What does not change, measured.** With `--split 0` and one thread, this build
reproduces the first LIP6 run's record of apart part 57 counter for counter:
387 302 322 skipped, 118 167 tested, 69 refuted, 118 098 YES, 132 patterns,
645 355 nodes, 462 cross-checks, 264 audits. With `--split 5` on 8 threads it
gives the same **118 098** YES fillings, compared filling by filling, and the
same again after two `kill -9` and two resumes. Part 265 at `--split 4`, killed
once, gives the first run's 196 830.

What does change is who refutes what: units in flight at the same time each
rediscover a pattern the others have not written yet, so the split run of part
57 made 307 refutations of its own and collected 370 patterns where the unsplit
run made 69 and 132. The price is bounded by (workers × patterns) extra
refutations per part.

**What `audit` now checks.** For every unit, an independent count
(`unit_covered_count`: plain comparisons, natural slot order) of the fillings of
the unit that its patterns cover is held against the unit's counts from both
sides. It must reach the fillings the walk skipped plus the ones it refuted
with a pattern, since a pattern covers the filling it came from. It must not
reach a YES, nor an UNDECIDED the unit kept. When every refutation left a
pattern the two bounds are equal and the count is exact. The check used to be
one-sided (`covered ≤ count`), and a record whose tally was off by fewer
fillings than it had refuted passed it.

Across the units of a part, a YES filling that any pattern of the part covers is
a contradiction and fails the audit; an UNDECIDED filling that one covers is NO,
and the audit counts it NO and says how many it moved. The whole part is then
held to the same two-sided count, over all its patterns.

Four damaged copies of a real results file were tried: one YES counted as
skipped (the record still adds up), one pattern line removed, one unit removed,
one YES line rewritten to a covered filling. The audit exits 1 on the first,
second and fourth, and reports the part unfinished on the third.

**The results file** is format 2 and names `split` and `only` in its first
lines. A file written with other values, or by another build, is refused. It is
now read a line at a time and rewritten through a temporary file that replaces
it in one rename; it used to be rewritten in place.

**`--only i,j,k`** makes a sweep, and its results file, about those apart parts
alone. This is how the first LIP6 run is finished: its 503 complete parts stay
in its own results file, under the build that wrote them, and the 34 others are
swept by this build into a second file. The two files are two builds' results
and are to be reported as such.

**How it ended.** The second LIP6 job swept the 34 remaining parts at
`--split 5` on 24 hardware threads and ended normally after 408 hours, with
`SPACE EXHAUSTED`, a clean audit (31 376 replays, no failure) and 272 of 272
certificates replayed. Over the two files, all 537 × 9^9 = 208 044 802 593
fillings of the residue are classified: **206 128 327 932 NO**, of which only
517 843 needed a run of their own, **1 893 169 989 rigid YES** and
**23 304 672 UNDECIDED** (2 283 228 with the quotient graph exhausted,
20 726 199 at the state budget, 295 245 at the successor cap). Parts 77 and
278, the two that did not fit in one 1000-hour job, took 87 and 163
thread-days. They hold no YES: every filling a checker had to look at there
stopped at the state budget. The first job's results file, re-audited offline
after the run, re-checks too: 127 706 recorded replays and 794 certificates, none
failed. `cluster/README.md`, "Outcome", gives the figures per job. This settles open question 4 as a three-way classification. It is not
a complete one in the sense of the note's "completely classified" spaces,
because UNDECIDED is non-empty.

---

## 8. (D) `src/promela/Robots.pml` — a patch plus a plan; the SPIN run is a server job

In scope, and **larger than it was described**: there are **three** defects, all
verified in the file at the line numbers given.

* **line 33** — `obs.same_position = position == SAME;`
  Defect 1 verbatim. The Promela model fires the co-located rule on the position
  *class*, exactly as `fast_check` did.

* **line 39** — `:: (other_is_moving && (command.move == TO_HALF || command.move == TO_OTHER)) -> robot[me].pending = MISS;`
  The in-flight destination collapse: a `ToOther` computed against an in-flight
  robot can land on the other robot (`OTHER`), on the midpoint (`HALF`) or nowhere
  nameable (`MISS`), and only the last is offered.

* **`endEMOVE`, line 82** — `:: (position == FAR) -> ... new_position = NEAR;`,
  unconditionally.
  This is `end_move(FAR, ·) = NEAR`: **the same false progress argument as the
  ranking conjecture, hard-coded**, and a restriction of the adversary in a model
  that must over-approximate. The two witnesses of §4.1 exhibit `FAR → FAR`
  `END_MOVE`s recurring for ever, one genuinely short per period. It bites even
  under *rigid* motion — a `ToHalf` from `d > 2δ` lands at `d/2 > δ`, still `FAR`
  — though that half is an argument, not an exhibited execution.

**Plan.** Patch `Robots.pml` to match the corrected **rigid** relation (delete
`FAR`, as `src/bin/fast_check_fix.rs` does) as the primary model, with a
`FAR`-retaining **nondeterministic** `endEMOVE` as the non-rigid variant; then
re-run the §Validation battery. Running SPIN is a server job. Until it is run,
§2.4 stands.

**Naming drift, fixed here, which would break any script following the docs.**
`campaign-recheck/README.md` refers throughout to `src/bin/fast_check2.rs`. The
file in the tree is **`src/bin/fast_check_fix.rs`**. This directory uses the real
name everywhere.

---

## 9. A secondary finding, worth one line and a server job

`proof/regular_model.py:89` offers the adversary only the two **extreme**
landings:

```python
cands = [me.pos + sgn * delta, me.dest]
```

so `proof/above_delta.py` draws a **negative** conclusion from a **restricted**
adversary — which is sound for *finding* livelocks and not for *ruling them out*.
Both exhibited witnesses use midpoint landings that `regular_model.successors`
cannot generate: from `pos = 0`, `dest = 10`, `δ = 1` it offers only `{1, 10}`,
and the counterexample lands at 6. And `above_delta.norm`
(`proof/above_delta.py:16`) normalises by **translation only**, so it would also
miss a reflection-periodic cycle.

**Fix:** widen the landing candidate set, add reflection to the key, and re-run.
Server job.

---

## 10. The gate

`run.sh` refuses every job if any of this fails. `./run.sh selftest` is the
binary's own; `./run.sh fixtures` replays the exhibited executions in the
repository's own Python, which shares no code with this binary. **A fixture that
cannot be run is reported `SKIPPED` and counted as a failure of the gate — a gate
that cannot see is not a gate**, and that includes a missing `$PYTHON`.

| fixture | measured | what it catches |
|---|---|---|
| `proof/nonrigid_short_far_witness.py` | 0.03 s; 1 603 events, 240 short `FAR → FAR`, hull 100 → 99.21875, never gathered | the witness still replays |
| `proof/nonrigid_ranking_counterexample.py` | 0.05 s; periodic, 9 `FAR → FAR`/period, 3 short | a periodic non-rigid livelock at fixed δ; the known-answer fixture for the refuter |
| `proof/nonrigid_rank_differential.py` | 0.05 s; honest non-rigid 484/484, pruned `UNMATCHED at 9` | any relation that does not follow the witness |
| `proof/nonrigid_rank_check.py seven` | 0.21 s; rigid 7/7, non-rigid 0/7, ranking 0/7 | any future relation that silently certifies under non-rigid motion |
| `proof/hull_invariant_check.py` | 0.15 s; 0 growths / 1 116 shrinks | the invariant the sub-δ theorem rests on |

Those five timings are **copied from the earlier measurement**, not re-measured on
this build; `./run.sh fixtures` was not run in the session that produced this
revision.

`campaign_settle selftest` carries, in addition to everything `campaign-recheck`'s
suite already had (the `em_spec` table exhaustively, the 15 unsound witnesses, the
differential against the exact model and its negative control, the light
containment, the decoder, the small exhaustive re-derivations):

* **the four relations on the seven** — gate: rigid 7/7, rigid-closed 7/7,
  non-rigid 0/7. Re-measured in Rust, independently of the Python;
* **the ranking conjecture's consequence** — all-ToOther at two colours is not
  certified by the honest non-rigid relation, and the **1 296**-algorithm Lemma
  3.3 family gives 0 `PASS`;
* **containment** — over 247 algorithms, no rigid-closed or non-rigid `PASS`
  without a rigid `PASS`. A violation is impossible by construction, so it means a
  relation is mis-transcribed and every column of every job is worthless;
* **the negative control for column 3** — 60 random three-colour class-L
  algorithms, rigid 0/60 and rigid-closed 0/60;
* **three whole jobs end to end**, all four columns, which is where a job's real
  cost shows: `n2-classl` 0.01 s, `n3-rule` 6.87 s, `n3-rule-atomic` 6.63 s.

`./run.sh cover --selftest` is `campaign_cover`'s own suite, and `run.sh` runs it
before any cover sweep. It has **not** been run on this machine (§2.5).

---

## 11. What this campaign must not print

* **No positive from column 2 or column 3 may be written as a non-rigid
  certificate.** `39 182`, and every re-derived figure, is labelled **rigid**.
* **A non-`PASS` in any of the four ASYNC columns is `UNCERTIFIED`, never a
  refutation**, and is never printed as `fail`. The exception is marked where it
  occurs: the FSYNC/SSYNC filters have the opposite polarity and `verify` says so
  on the line below them.
* **An empty `PASS` set is not an impossibility result** (`sec:semidecidable`). It
  says this technique certifies nothing there.
* **`UNDECIDED` is never added to YES**, and an `UNDECIDED` algorithm never
  "works".
* **A budget that ran out and a space that was exhausted must look different.**
  `audit` reads the checkpoints, not the logs; `--max-record` overflow is reported
  as "counts exact, file short"; an unfolded chunk refuses to print totals at all;
  no checkpoint at all is reported, not silently passed.
* **Report measured numbers, never expected ones.** Every cost figure in this
  README is either measured on this build and labelled, or absent with the probe
  command in its place.

Only results that **exhibit** something are theorems: a `PASS` exhibits a proof, a
`LIVELOCK` exhibits an execution, and both silences are empty.

---

## 12. Not re-run here, and why

* **4- and 5-colour SAFE zeros** — refuted outright by `campaign_dual`, which
  already models rigid motion. A corrected `PASS` there would contradict an
  exhibited execution, so the zero is forced.
* **2-colour regular and safe** — forced by the two-colour impossibility
  certificate, which covers all 1 679 616.
* **3-colour safe** — `Certified(safe) ⊆ Certified(regular)`; `./run.sh resafe`
  re-verifies the regular winners instead of sweeping 387 million.
* **3-colour distance-aware SAFE** — the whole 9¹⁸ space is already refuted via
  apart-independence, on exhibited executions.

These rest on **exhibited executions**, which no defect in an abstraction can
invalidate.

---

## Appendix A — what came from where

Nothing here was authored from scratch that already existed.

| region of `campaign_settle.rs` | lifted from | what changed |
|---|---|---|
| the shipped and corrected relations, `em_spec`, the differential against the exact model, the FSYNC/SSYNC pre-filters, the `Algo` tables and code strings, the job table, sharding, checkpoint/resume, `audit`, `probe` | `campaign-recheck/campaign_recheck.rs` | two more relations added; `Partial` widened from two columns to four; `Row`/`Cols` added so the four verdicts of one algorithm are computed together |
| `mod cover`: the lasso search over the exact model, the quotient, the certificates, the 537-residue derivation (phase 0), the covering sweep, its records, resume and summary, its own selftest and probe | `campaign-cover/campaign_cover.rs`, lines 152–2477 and 3156–8441 | its `mod over` — `src/bin/fast_check.rs` transcribed, the defective YES side — **deleted** and replaced by a shim of the same name and signatures onto the four columns; `main` renamed `cover_main(argv)`; `parse_args` takes its argv |
| `run.sh`: the shard supervisor that records each shard's exit status by name, the append-only logs, `audit` as the only aggregate, the POSIX-sh-only discipline | `campaign-recheck/run.sh`, which took it from `campaign-dual/run.sh` | a fixture gate added; `cover`, `resafe`, `disjoint` and a VOID check added |

The lift is why `mod cover` is marked `#[allow(dead_code, unused_imports)]`: it is
another program's whole body, and trimming it to what this campaign calls would
make the next diff against `campaign_cover.rs` unreadable. One consequence is
noted in §2.5's spirit: `mod cover`'s own `verify` mode still prints the word
`fail` for its single-algorithm diagnostic. It is that program's text, it is not
the `list` join interface, and it was left alone on purpose.

---

## Appendix B — defects fixed in this revision

Four reporting defects. All were in how results are *reported*, not in what is
*computed*; no transition relation was touched, and the gate was re-run after
every one of them.

**D1 — `campaign_settle job` exited 0 on a VOID.** `print_job_result` printed the
VOID block to stdout and returned normally. The usage string documents direct
invocation, so anyone not going through `run.sh` got a clean exit status on a
voided run. Now: `print_job_result` returns `bool`, the VOID block goes to
**stderr as well as stdout**, and `job` exits 1. Exhibited on a mutant with
`n2-classl`'s `published` changed 0 → 1 and the relations untouched: `EXIT=1`,
marker present on both streams. A clean run is unaffected: `n2-classl` on the real
build exits 0 and prints `published figure 0 REPRODUCED`.

**D2 — a voided *sharded* run was reported as resumable.** `run.sh` grepped the
shard logs for `PROVENANCE FAILURE`, which a sharded run never writes — no shard
holds the whole space, so no shard can compare against the published figure. The
mismatch was caught only by `audit`'s exit status, which fell through to the
`INCOMPLETE` banner: *"Re-run this script in the same directory to resume."*
Resuming cannot fix a provenance mismatch. Now: `audit` emits the
`PROVENANCE FAILURE` marker itself (and a `CONTAINMENT VIOLATION` one), `run.sh`
**captures** the audit output to `$OUT/audit-$JOB.txt` rather than only printing
it, and the VOID grep covers the logs *and* that file for
`PROVENANCE FAILURE|CONTAINMENT VIOLATION|NOT REPRODUCED`. The VOID banner now
says **DO NOT RESUME**. Exhibited on the same mutant at 2 shards: both shards exit
0 and write no marker (correct), `audit --shards 2` exits 1 and writes the marker,
and the new grep fires on the captured audit file.

**D3 — `list` collapsed `UNCERTIFIED` into `fail`.** `list` printed
`fail <code>` where `verify` printed `UNCERTIFIED` for the identical verdict, and
the usage string invites joining that output with `lasso_check list`, where a
negative verdict exhibits an execution. Now: `Rel::verdict` is the single source
of the word, `list` and `verify` both use it, and **no ASYNC column is ever
printed as `fail`** — all four over-approximate, so a non-`PASS` is `UNCERTIFIED`
in every one of them. The `fail` in `verify`'s FSYNC/SSYNC lines was kept,
because those two filters restrict the adversary and their negative verdict *is*
a refutation; `verify` now prints that distinction instead of leaving the reader
to find it. `run.sh resafe`'s tally was updated to match. Exhibited:
`list --relation nonrigid` on the seven gives `UNCERTIFIED` ×3,
`--relation corrected` gives `PASS` ×3, and `verify` agrees line for line.

**D4 — `audit` printed two of the four columns, and did not check containment.**
Found while fixing D2. A sharded run is the real path and `audit` is its only
aggregate, so columns 3 and 4 were invisible on exactly the runs that matter, and
a containment violation spread across shards was never summed. Now `audit` prints
all four columns with their claims, plus `lost/gained`, `rigid_not_closed`,
the `UNCERTIFIED under non-rigid motion` difference, and a containment check that
sets a non-zero exit.

Also fixed, pre-existing:

* **`usage()` printed with its indentation stripped**, because a `\n\`
  continuation in a Rust literal eats the next line's leading whitespace, so
  every explanatory line came out flush left. It is now one raw string.
* **The word `fail` survived in the labels beside the counts** — `claim()`,
  the job footer's `LOST (shipped PASS, corrected fail)`, and the column-4
  header — after D3 had removed it from the verdicts. All now read
  `UNCERTIFIED`, with the column alignment preserved.
* **Cross-references to README section numbers.** This revision reordered the
  README, which silently broke `README.md S3` (printed by `selftest`),
  `README.md S2.2` and `README.md S1` (in `run.sh`), and two doc comments.
  They now name the section by **title**, which cannot go stale the same way.

### How this revision was validated, and what it cost

Measured, one thread throughout; the machine's load average never rose above
2.8. Four `rustc -O` builds of the shipped source (~10 CPU-s each), two of a
mutant, and **three `selftest` runs** — one more than intended: the first two
gated builds that further edits then superseded, which is the same caveat the
previous report left open, and the only way to close it is to re-gate. The
binary in this directory, build `913a6d585a212ad3`, is the one the last
`selftest` passed, and its source is the file beside it.

Each fix is exhibited, not asserted:

| fix | how it was exhibited |
|---|---|
| D1 | mutant with `n2-classl`'s `published` 0 → 1, relations untouched, `diff`ed against the shipped source to show the single-literal difference: 1-shard run gives **EXIT=1** with the marker on **both** stdout and stderr. The unmutated binary on the same job exits **0** and prints `published figure 0 REPRODUCED`. |
| D2 | the same mutant at 2 shards: both shards exit 0 and write **no** marker (correct — no shard holds the whole space), `audit --shards 2` exits **1** and writes the marker, and `run.sh`'s new grep over logs *and* the captured audit file fires on `audit-n2-classl.txt`. |
| D3 | `list --relation nonrigid` on the seven gives `UNCERTIFIED`, `--relation corrected` gives `PASS`, and `verify` agrees line for line. |
| D4 | `audit` on a completed `n2-classl` checkpoint prints all four columns with their claims, `rigid_not_closed`, and the non-rigid difference. |

Not run here, and therefore not claimed: `./run.sh fixtures`,
`cover --selftest`, `selftest --full`, and every job above `n3-rule-atomic`.
