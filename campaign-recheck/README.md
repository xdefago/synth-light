# `campaign-recheck` — re-deriving what the `fast_check` unsoundness touched

---

## 0. The defect, for the record

*This section is the one to read before deciding what the paper says. Everything
below it is machinery.*

### What was wrong

`src/bin/fast_check.rs` is the project's **over-approximating** checker. Its
whole purpose is to grant the adversary every behaviour the exact model has and
some it has not, so that

> `PASS` ⟹ the algorithm provably solves rendezvous, and `fail` ⟹ nothing.

Every certification in `paper/regular-lights.tex` and in `campaign/RESULTS.md`
rests on that implication. It did not hold. Two places where the abstraction
*restricted* the adversary instead of relaxing it:

**(1) Which rule fires, and where the move goes.** At `fast_check.rs:806` the
Look does

```rust
let sp = pos == SAME;
let (nc, mv) = a.get(sp, mycol, c);
```

so the co-located rule fires exactly when the position **class** is `SAME`. The
model fires it when the Look **observes** the other robot at the looker's own
position — and an observation is not a position, because a Look may catch a
robot anywhere along its flight path. While the robots are apart the other may
be seen at the looker's position, and while they are together it may be seen
away from it. Offering only one of the two rules is an under-approximation at
that step. The same clause also collapses the computed destination to `MISS`
whenever the other robot is in flight, which is a second restriction hiding
inside the first: a `ToOther` computed against an in-flight robot can land on
the other robot (`OTHER`), on the midpoint (`HALF`) or nowhere nameable
(`MISS`), and only the last was offered.

**(2) Where a completing move lands.** `end_move` sends `ToOther` to `SAME` and
otherwise keeps the position class, so from `SAME` the robots can never separate,
and a move computed while apart is forced to land on the other robot. In the
exact model this depends on when the destination was computed and on what has
happened since; the abstraction does not carry that information, and four cells
of the table are genuinely undecidable in its vocabulary.

**They interact, which is why neither was caught alone.** Repairing (1) in
isolation takes the six known witnesses from 6 `PASS` to 5 `fail` / 1 `PASS`.
Repairing (2) in isolation regresses to 6 `PASS`, because the abstraction then
reaches its terminal gathered state and `end_move` independently forces a
completing move to land at `SAME`.

### How it was found

Not by comparing verdicts. Verdict-level agreement between two checkers cannot
see a missing abstract transition: a restriction of the adversary only ever
turns `fail` into `PASS`, and a `PASS` is believed. The defect survived three
campaigns for exactly that reason.

It surfaced as a **contradiction**: six three-colour distance-aware algorithms
were certified `PASS` by `fast_check` and refuted by the under-approximating
`src/bin/lasso_check.rs`, which exhibits an execution rather than asserting a
silence. Those six refutations were then validated by
`scripts/check_certificate_n.py`, which shares no code with either checker — 6
of 6. Nine more witnesses were found later. All fifteen are in
`campaign-cover/fast-check-unsound-witnesses{,-extra}.json`.

The test that *should* have existed is a **differential on the simulation
relation itself**, and it is in this directory: replay random executions of the
exact model while carrying the set of abstract states compatible with the exact
configuration, step both sides together, and report the first event whose
abstract successor set empties. Run against the shipped relation it finds an
unmatched transition every few hundred events. `./run.sh selftest` runs it in
both directions on every build.

### What it touches, and what it provably cannot

The repair is three changes with three different signs:

| | effect on the adversary | can flip |
|---|---|---|
| **Δ1** which rule fires, and the Look destination fan-out | **adds** behaviour | `PASS` → `fail` |
| **Δ2** `em_spec` replacing `end_move` | **adds** behaviour | `PASS` → `fail` |
| **Δ3** Option R: rigid motion, `FAR` deleted | **removes** behaviour | `fail` → `PASS` |

From which:

> **No certification in this repository is immune.** Every `PASS` set can both
> shrink (Δ1, Δ2) and grow (Δ3). A `fast_check` `PASS` was never a proof, so
> every published count of certified algorithms has to be re-derived, not
> spot-checked.

> **Every refutation in this repository is immune**, and this is checkable in
> one line each: all four refuting artefacts already model **rigid** motion —
> `proof/check_certificate.py:113`, `src/bin/lasso_check.rs:771`,
> `campaign-dual/campaign_dual.rs:976`, and `campaign-cover/campaign_cover.rs`,
> which shares that model. Δ3 deletes non-rigid behaviour, and an execution that
> never used non-rigidity does not notice. Δ1 and Δ2 add adversary behaviour,
> which cannot invalidate an exhibited execution either. Moreover a rigid
> execution *is* a legal non-rigid execution, so these refutations hold in both
> models and transfer upward.

**The class-L immunity argument does not survive, and this directory exhibits
its failure rather than arguing about it.** The argument is that class-L
algorithms have one rule table consulted whatever the relative position —
confirmed, `Algo::idx` ignores `same_position` when `class_l` — so the rule
*selection* cannot change their verdict. True, and that is all it buys. The two
branches look up the same table entry; they do not take the same step. The Look
fan-out and `em_spec` are properties of the transition relation, not of the rule
table, and they apply to class-L algorithms unchanged. Measured, by
`./run.sh selftest`:

```
NEGATIVE CONTROL: the same differential against the SHIPPED relation
  ok  distance-aware: the shipped relation is caught (450 unmatched in 87 669 events)
  ok  class L:        the shipped relation is caught (229 unmatched in 101 487 events)
```

and one of the 229, printed by the selftest:

```
algorithm    : 00_01_02_10_11_12_20_21_22__S0_H0_O0_H1_H2_H2_O1_O0_S2   (class L)
exact before : A: x=551/1024 {0} eMove -> 4399/8192 | B: x=137/256 {1} eMove -> 551/1024
robot B steps
exact after  : A: x=551/1024 {0} eMove -> 4399/8192 | B: x=551/1024 {1} Look -> 551/1024
abstract before      : NEAR | A: eMove MISS | B: eMove MISS
the 1 successor      : NEAR | A: eMove MISS | B: Look  -
```

B lands exactly on A, so the two are now co-located and the exact class is
`SAME`; the only abstract successor says `NEAR`. B's pending reads `MISS`
because the Look had already collapsed its `ToOther`, and from `MISS` the
deterministic `end_move` can never reach `SAME`. That is defect (1) feeding
defect (2), on a class-L algorithm, and it is why the 39 182 four-colour
solutions are a job here and not a footnote.

**It is not hypothetical.** A 6 000-candidate strided probe of the four-colour
clauses-1–4 space — 0.1 % of it — already turns up an algorithm the shipped
checker refuses and the corrected one certifies:

```
GAINED 00_01_02_03_10_11_12_13_20_21_22_23_30_31_32_33__H1_H2_O0_S0_S1_S2_O0_S1_S2_H2_S3_O0_O2_O3_O3_S0
```

confirmed in both directions against the repository's own binaries
(`target/release/fast_check` says `fail`, `target/release/fast_check2` says
`PASS`). So the published 39 182 is going to move, and the first evidence says
it moves **up**.

### For the paper

Three sentences, in rough order of how load-bearing they are.

1. **Every certified count in the paper was produced by an unsound checker and
   has to be re-derived.** Not "spot-checked" — the shipped `PASS` carries no
   information at all, in either direction, so a count that happens to come out
   the same is a coincidence until it is recomputed. That is what the jobs in §4
   do, and they are cheap: everything except the five-colour control is minutes.

2. **The impossibility results are untouched**, because they are refutations,
   and all four refuting artefacts are already rigid. The two-colour
   impossibility theorem, the four-colour safe-light zero and the five-colour
   safe-light zero stand exactly as written.

3. **§2 and §Robustness have to be restated as rigid motion, and that brings the
   paper *closer* to its artefacts, not further.** §2 currently claims non-rigid
   motion, but every refuter in the repository implements `land = dest`. The
   paper already does not describe what they do. Restating §2 as rigid aligns it
   with all four of them; what it costs is that each re-derived certification
   becomes a theorem about the rigid model, which is a weaker statement than §2
   currently promises. An honest non-rigid abstraction certifies nothing at all —
   0 of the 7 three-colour solutions, and neither `Reg3` nor `Reg4`, as measured
   and recorded under *Rigidity* in `src/bin/fast_check2.rs`'s header (not
   re-measured here) — because the lethal cycle (both robots far apart, each heading for the other,
   each landing short) needs a well-founded ranking that a finite state space
   does not carry. `end_move(FAR, ·) = NEAR` in `Robots.pml` is that progress
   argument hard-coded as a single step, which is what made the old checker look
   non-rigid; it is not a simulation step.

And one thing that is **not** done: `src/promela/Robots.pml` still carries both
defects: line 33 is `obs.same_position = position == SAME`, line 39 collapses an
in-flight destination to `MISS`, and the `endEMOVE` block at lines 76–115 is the
deterministic `end_move` (all three checked). The §Validation battery compares
the Rust against SPIN, so as it stands it attests only that the Rust reproduces
defective Promela. Repairing `Robots.pml` and re-running that battery is a
separate task from this one.

---

## 1. What this directory is

A standalone, dependency-free Rust program that re-runs, with the corrected
abstraction, every cell the defect can have moved — and says, with reasons, what
it deliberately does not re-run.

```sh
rustc -O -o campaign_recheck campaign_recheck.rs    # no cargo, no crates.io, no network
./run.sh selftest                                   # ~12 s; everything gates on it
./run.sh jobs                                       # what there is to run
./run.sh probe                                      # measured cost of each, on THIS machine
./run.sh run n4-opp-regular 8                       # the headline job, 8 shards
```

The program carries **both transition relations**:

* `Rel::Shipped` — `src/bin/fast_check.rs` transcribed verbatim: three position
  classes, no normalisation, `sp = (pos == SAME)`, in-flight destinations
  collapsed to `MISS`, the deterministic `end_move`.
* `Rel::Corrected` — `src/bin/fast_check2.rs`: two classes, a normalising `enc`,
  both rules offered when the other robot is in flight with the full destination
  fan-out, and `em_spec` in place of `end_move`. Rigid motion, `FAR` deleted.

Every job runs both over the same space **in one pass**. A job is therefore
self-certifying: it re-derives the published figure as the shipped relation's
answer at the same moment it computes the new one, and prints the two sets'
difference. Nothing here is compared against a number quoted from a README.

Faithfulness of the two transcriptions, measured:

| check | result |
|---|---|
| shipped relation on the 6 unsound witnesses | **6/6 `PASS`** — the defect, reproduced here |
| shipped relation vs `target/release/fast_check`, spot checks | agrees (5 two-colour solutions, the n=4 `GAINED` above) |
| shipped relation re-derives published counts | 0 (n2 class L), 7 and 129 (n3 rule), pipeline 19 683 / 9 045 / 2 496 |
| corrected relation vs `target/release/fast_check2`, `list` on 5 831 algorithms | **byte-identical** (2 000 n=3 distance-aware, 2 000 n=3 class-L safe, 1 500 n=4 class-L, the published 324, the 7) |

`src/bin/fast_check.rs` is not modified by anything in this directory.

---

## 2. What needs re-running

Measured costs, single-threaded, from `./run.sh probe --samples 6000` on an M2.
"both relations" is the whole job: shipped and corrected together. Cost is **not
uniform** across these spaces (`campaign-cover` measured a 600× spread across
apart parts at three colours, `campaign-dual` 71× across contiguous five-colour
shards), so treat each as an order of magnitude and re-probe on the machine that
will run it.

| job | space | published | projected cost |
|---|---:|---:|---:|
| `n2-classl` | 1 296 | 0 (atomic) | < 1 CPU-s |
| `n2-atomic` | 1 679 616 | **162** | 3.9 CPU-s |
| `n2-atomic-all` | 1 679 616 | **324** | 70 CPU-s |
| `n3-rule` | 19 683 | **7** | 0.5 CPU-s |
| `n3-rule-atomic` | 19 683 | **129** | 0.3 CPU-s |
| `n3-exhaustive` | 387 420 489 | **7** | 4.1 CPU-min |
| **`n4-opp-regular`** | 6 718 464 | **39 182** | **12 CPU-min** |
| `n4-free-regular` | 136 048 896 | — | 11 CPU-min |
| `n5-opp-regular` | 5 904 900 000 | — | 4.8 CPU-days |

**Everything that matters fits in about twenty CPU-minutes.** Run the first
seven rows; they are the whole of what the defect can have moved among published
results. In order of value:

1. **`n4-opp-regular` — the 39 182.** Δ1 and Δ2 can remove members, Δ3 can add
   them, and the class-L argument covers neither. A 0.1 % probe already exhibits
   a `GAINED`. 12 CPU-min.

2. **`n3-exhaustive` — the 7, over the whole 387-million space.** The 7 are
   class L and survive (checked in the selftest), but that is the *shrinking*
   direction only. The growing direction is open across the full space, and it
   cannot be answered on the 19 683-candidate rule space instead: the cyclic
   phase rule's clauses 1–3 are known to be lossless *for the shipped relation*,
   because that is what the three-colour census measured. 4.1 CPU-min.

3. **`n2-atomic` and `n2-atomic-all` — the 162 and the 324.** Every one of them
   has co-located rules differing from its apart rules, so every one rests on the
   broken step. 75 CPU-s for both. (Reported elsewhere as byte-identical under
   the corrected relation; this re-derives it inside one binary that also
   reproduces the published figure.)

4. **`n4-free-regular` — conditional.** Run it only if `n4-opp-regular` gains
   members. Clause 4 was measured to hold of all 39 182 solutions *under the
   shipped relation*; if the corrected relation finds solutions the shipped one
   missed, the clauses-1–4 restriction is no longer known lossless and the wider
   space has to be swept. 11 CPU-min.

5. **`n5-opp-regular` — optional.** Not a published result: the 133 450 in shard
   0/2000 is the control row showing the pipeline returns positives at five
   colours. Shard it if you want it. 4.8 CPU-days for both relations, about half
   that for the corrected one alone.

6. **Disjointness at scale** — `./run.sh disjoint 1000000`. The property that
   actually broke. Needs `target/release/lasso_check`, the one thing here with a
   dependency outside this directory; see §5.

Then two one-liners that are not jobs:

```sh
# the three-colour safe zero: it is the regular winners, re-verified -- NOT a sweep
grep '^BOTH \|^GAINED ' out/YES-n3-exhaustive.txt | cut -d' ' -f2 |
    ./campaign_recheck list -n 3 -L --light safe --relation corrected

# the four-colour safe zero at clauses 1-4, same containment
grep '^BOTH \|^GAINED ' out/YES-n4-opp-regular.txt | cut -d' ' -f2 |
    ./campaign_recheck list -n 4 -L --light safe --relation corrected
```

---

## 3. What does **not** need re-running, and why

Each line is a reason, not caution. Where a reason is an argument rather than a
measurement, the selftest checks the argument's premise.

### 3.1 The impossibility results — because refutations are immune

| result | size | why it stands |
|---|---:|---|
| **Two-colour impossibility** (`paper/two-colour-impossibility.tex` Thm 1) | all 1 679 616 | Every algorithm carries an explicit fair gather-free execution, validated by `proof/check_certificate.py` (1296 of 1296 certificates, covering 1296² algorithms). Rigid: `check_certificate.py:113`. |
| **4 colours, safe, clauses 1–3** | 136 048 896 | `campaign_dual` refuted every candidate. Rigid: `campaign_dual.rs:976`. |
| **5 colours, safe, clauses 1–3** | 10 896 201 253 125 | Same campaign, `campaign-dual/RESULTS-5-safe.md`. 1024 shards, zero survivors, zero left undecided by a budget. |

Δ3 removes non-rigid behaviour; these executions never used any. Δ1 and Δ2 add
adversary behaviour, which cannot invalidate an exhibited execution. And a rigid
execution is a legal non-rigid one, so each of these refutations holds in both
models.

### 3.2 The safe-light zeros at four and five colours — because they are *forced*

`campaign/RESULTS.md` reports `fast_check` certifying **0** at 4 colours
(clauses 1–3 and 1–4) and 5 colours (clauses 1–3) with safe lights. Those zeros
were silences and worth nothing on their own. They are now worth something, and
in the opposite direction from what you might expect: the matching `campaign_dual`
campaigns refuted **every candidate in the same spaces**, so a corrected `PASS`
anywhere in them would contradict an exhibited execution. The zeros are forced,
and re-running them could only produce a contradiction or a tautology.

(Clauses 1–4 ⊂ clauses 1–3, so the 6 718 464-candidate safe cell is subsumed by
the 136 048 896-candidate one.)

A cheap consistency check is worth more than the sweep, and `n4-opp-regular`
already performs it: if its safe re-verification of the regular winners ever
returned a `PASS`, one of the two checkers would be unsound.

### 3.3 The two-colour regular and safe zeros — because a theorem forces them

`fast_check` reports 0 for two colours with regular and with safe lights. The
two-colour impossibility theorem covers all 1 679 616 algorithms with regular
lights, and a safe light may behave exactly as a regular one (Definition 7's
palette-wide choice includes Definition 6's `{old, new}`), so safe-tolerant
implies regular-tolerant. Both zeros are forced.

The two-colour **atomic** counts are a different matter — the theorem is about
regular lights, and 162/324 are certifications. They are jobs.

### 3.4 Every safe column, at every palette size — because of a containment

The light model is read at exactly one site in both relations
(`Checker::readable`), and it only ever widens the set of colours a Look may
return: `{oc} ⊆ {oc, on} ⊆ {0..n−1}`. Everything else in the transition relation
is identical, so the safe graph contains the regular one edge for edge on the
same states from the same initial configurations. Hence

> `Certified(safe) ⊆ Certified(regular) ⊆ Certified(atomic)`, at every palette
> size, in every search space, **under both relations**.

So a safe search is never needed: re-verify the regular winners with
`--light safe`. The selftest measures this over the whole three-colour rule
space under both relations — 0 violations, with 258 atomic and 14 regular passes
so the `regular ⊆ atomic` half is non-vacuous. The `safe ⊆ regular` half is
vacuous and must be, since no safe-light rendezvous algorithm is known to exist
at any palette size (open question 1 of [DHTW23]); it rests on the structural
argument, not on a measurement.

### 3.5 What is *not* on this list

The **39 182 four-colour solutions** and the **seven three-colour solutions**
are often described as immune because they are class L. They are not; see §0.
They are jobs.

---

## 4. The jobs in detail

`./run.sh run <job> [NSHARDS] [outdir]` — sharded, resumable, selftest-gated.

Each job prints:

```
pass ASYNC, SHIPPED relation (`fast_check`)   : N
pass ASYNC, CORRECTED relation (`fast_check2`) : M
  certified by both                           : ...
  LOST   (shipped PASS, corrected fail)       : ...
  GAINED (shipped fail, corrected PASS)       : ...
```

and, when the job covers its whole space, whether the shipped relation
reproduced the published figure. **A provenance failure there voids the rest of
the run**: if this transcription of `fast_check` does not give back the
published number, either the transcription is wrong or the published number came
from a different space, and nothing else the binary says means anything until
that is settled.

Reading the two difference sets:

* **`LOST`** — the shipped checker certified it, the corrected one does not.
  That is *not* a refutation. It means the proof is withdrawn. For a refutation,
  ask the checker that exhibits an execution:
  `grep '^LOST ' … | cut -d' ' -f2 | lasso_check -L full <n> --light <light> list`.
* **`GAINED`** — the corrected checker certifies it and the shipped one did not.
  Each is a **new theorem**, and a theorem about the **rigid** model of Option R,
  which is not the model §2 of the paper currently describes. Do not publish a
  `GAINED` set before §2 is restated.

### Resumability and coverage

Every shard checkpoints after each chunk. The checkpoint records the job, the
shard, the chunk size and **a hash of `campaign_recheck.rs` itself**, so any
source edit — including a comment — forces a fresh directory rather than letting
a rebuilt binary print an older build's totals as its own result. A checkpoint
that does not match is refused with exit 2, not merged.

The YES lines are append-only and survive restarts; the **counts** never come
from them, they come from the checkpoints via `audit`, which is the only
aggregate a restart cannot destroy:

```sh
./run.sh audit n4-opp-regular 8        # re-read the coverage, run nothing
```

`audit` reports `COMPLETE` only when every shard has a checkpoint, every
watermark has reached the end of its range, and the scanned counts sum to the
size of the space.

---

## 5. Disjointness against `lasso_check`

```sh
./run.sh disjoint 1000000 [seed]
```

The property that broke. `campaign_recheck` says `PASS`, `lasso_check` says
`LIVELOCK`; both now describe the **same rigid model**, so the two sets must be
disjoint and any overlap means one of them is unsound.

This is the only thing in this directory that needs something outside it:
`target/release/lasso_check`, a cargo build in the parent repository. That is
deliberate. Re-implementing a refuter here would produce a second, unvalidated
artefact, and a disagreement between two of my own implementations would be
uninformative — the point of the test is that `lasso_check`'s refutations have
been validated independently by `scripts/check_certificate_n.py`.

The population matters more than its size. `run.sh disjoint` crosses the hard
apart parts from `campaign-cover/residue-3col-regular.txt` with random
co-located parts, which is the construction that produced the fifteen known
witnesses; a uniform draw from the three-colour distance-aware space has a YES
rate near zero and cannot exhibit the contradiction either way. The script says
so when the residue file is missing, and always prints the YES count beside the
zero — **a zero with no YES is not a result.**

Measured rates for sizing: 0.0725 ms per algorithm for the corrected relation
on uniform three-colour distance-aware draws, so 10⁶ draws is about 1.2 CPU-min,
plus `lasso_check` on the YES set only (≈ 0.5 ms each at its default budgets).

---

## 6. What `selftest` covers, and what it does not

43 checks, about 12 s single-threaded. `run.sh` gates every job on it.

**Covers.** Code strings round-trip on every fixture, and malformed ones are
refused rather than padded. Every normalised `END_MOVE` cell: `end_move`'s single
outcome lies inside `em_spec`'s set — the simulation obligation at `END_MOVE`
reduced to a finite table, checked exhaustively. The ground truths: 7/7
three-colour solutions, `Reg3`, `Reg4`, `Reg6`, `Her2Cols`, the no-overshoot
variant, and the two safe-light `fail`s. All 15 witnesses refuted by the
corrected relation **and** still certified by the shipped one — without that
second half, the shipped relation here would not be `fast_check` and no
re-derived number would mean anything. The successor bound, `FAR`'s absence and
the normal form, over 11 231 real reachable states (widest successor set seen: 6,
bound 16). The light containment, over the whole three-colour rule space under
both relations. The differential, four cells, ~105 000 exact events each, zero
unmatched and zero false terminals, with every coverage counter asserted
non-zero so the zero is not a silence. The negative control, in both the
distance-aware and the class-L cell. The cyclic phase decoder is a bijection
onto the space size it claims. Three small spaces re-derived end to end. Resume
re-reports its totals instead of going quiet, and the checkpoint carries the
build id.

**Does not cover.** It does not prove the simulation relation holds in general —
no finite sample does, and the differential is a sampler. It does not check
`External`/`Internal` models: only `Full` is implemented, because every
published result this program re-runs is a `full` or `-L full` result, and the
other two are refused rather than silently mis-decoded. It does not run any job
above three colours; `probe` samples those, it does not search them. And it says
nothing about `src/promela/Robots.pml`, which is still unrepaired.

---

## 7. Still unresolved

1. **`src/promela/Robots.pml` carries both defects** — line 33 selects the rule
   by the position class, line 39 collapses an in-flight destination to `MISS`,
   and `endEMOVE` at lines 76–115 is the deterministic `end_move` — and is not
   touched here. Until it is repaired, the §Validation
   battery in `paper/regular-lights.tex` attests only that the Rust reproduces
   the Promela — not that either is right. Repairing it and re-running that
   battery against the corrected model is a separate task, and the one that
   restores the SPIN cross-check.

2. **Soundness of the corrected relation is tested, not proved.** The
   differential has found no unmatched transition in several million exact
   events across four cells, and its negative control catches the shipped
   relation within a few hundred. That is strong evidence and it is not a proof.
   The `END_MOVE` table *is* proved, exhaustively, by the selftest; the Look
   clause is not — it is an argument in the source comments plus a sampler.

3. **Option R is a choice, and it is the choice that makes certification
   possible at all.** An honest non-rigid abstraction certifies nothing (0 of
   the 7, and neither `Reg3` nor `Reg4`), because the lethal cycle needs a
   well-founded ranking rather than a state bit. Recovering non-rigidity means
   putting that ranking in the acceptance condition. Nobody has tried.

4. **The five-colour regular control** (`n5-opp-regular`, 4.8 CPU-days) has no
   dual campaign to bound it: `campaign_dual`'s five-colour sweep was safe
   lights, and the README there records that the regular version is "a separate
   and twenty times larger job". So whatever it returns will be a silence in one
   direction and a set of rigid-model theorems in the other.

5. **Cost estimates are strided-sample projections.** Cost across these spaces
   is wildly non-uniform. `./run.sh probe` re-measures on the machine that will
   run the job; do that before committing to anything longer than minutes.
