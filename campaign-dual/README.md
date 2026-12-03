# The dual campaign

A self-contained, dependency-free program that runs the repository's
**under-approximating** checker over the cyclic phase rule at four and five
colours, ready to upload to a server and run unattended for days or weeks.

```bash
rustc -O -o campaign_dual campaign_dual.rs     # and nothing else
./campaign_dual --selftest                     # before anything is launched
./run.sh 5 safe                                # the campaign
```

Zero dependencies, zero warnings on rustc 1.95 (edition 2015, which is what a
bare `rustc` selects), 2.6 s to build. Source md5
`3ab2f03db18249098493201562a422ba`, 5 407 lines. The same source is hashed,
differently, into the `who build=a07ef67b84f2ec70` line of every checkpoint,
and that line — not this one — is what actually binds a result to the program
that produced it.

## What is already settled, in one paragraph

**Four colours, safe lights, the whole cyclic phase rule at clauses 1–3 —
136 048 896 candidates — is finished, and it has no survivors.** Every one of
those algorithms carries an explicit, replayable infinite execution, so not one
of them solves rendezvous. That is an impossibility result for *the cyclic phase
rule at clauses 1–3, four colours, safe lights*, which is 7.4 × 10⁻¹⁰ of the
four-colour class-L space; it is **not** a statement about four-colour
algorithms in general. The numbers and how to reproduce them are below under
"What it has been run on". The five-colour sweep of the same rule is the open
job this program is built to run.

## Which checker, and what its silence is worth

The repository has two checkers with opposite one-sidedness.

| | says | means |
|---|---|---|
| `src/bin/fast_check.rs` | PASS | the algorithm **solves** rendezvous |
| | silence | nothing |
| `src/bin/lasso_check.rs` | LIVELOCK | the algorithm **does not** solve rendezvous, and here is the execution |
| | silence | nothing |

`campaign/` ran the first of those over the five-colour cyclic phase rule with
safe lights: 10 896 201 253 125 candidates, 47.4 h, no algorithm certified.
That settles nothing, because its silence is empty.

**This is the dual of that campaign.** It decides the same spaces with
`lasso_check`'s pipeline. Its primary output is therefore not the algorithms it
refutes — at five colours there are more than 10¹³ of them and they are of no
interest one at a time — but the file of algorithms it could **not** refute.
If that file is empty, the earlier campaign's null result becomes an
impossibility statement about the rule-restricted space. If it is not, its
members are the only places in that space where a safe-light algorithm could be,
and they are the thing worth looking at.

A survivor is an algorithm this program did not refute. **That is a statement
about this program, not about the algorithm.** It is not evidence that the
algorithm works — only `fast_check` saying PASS is that — and an empty survivor
file is a statement about the *cyclic phase rule* at that palette size, never
about all algorithms with that many colours.

## The two target spaces, and exactly what a result about them means

| space | size | feasible? |
|---|---|---|
| 4 colours, cyclic phase rule clauses 1–3 | 136 048 896 | **done** — see below |
| 5 colours, cyclic phase rule clauses 1–3 | 10 896 201 253 125 | yes — 31.6 core-days on one idle core, **51 at full occupancy** |
| 4 colours, unrestricted class L | `(3n)^(n²)` = 1.85 × 10¹⁷ | no |
| 5 colours, unrestricted class L | 2.53 × 10²⁹ | no |

The unrestricted spaces are out of reach by nine and sixteen orders of
magnitude; the program refuses palette sizes whose index space does not fit in
a `u64` rather than silently enumerating a truncated range.

**Be exact about what a completed five-colour run would license.** The rule
space is 1.09 × 10¹³ colour-permutation *classes*, so it covers 1.09 × 10¹³ ×
5! = 1.31 × 10¹⁵ of the 2.53 × 10²⁹ class-L *algorithms* at five colours:
**5.2 × 10⁻¹⁵ of it.** (Dividing the class count straight into the algorithm
count gives 4.3 × 10⁻¹⁷ and is a units error; the same slip was caught and
corrected in `paper/regular-lights.tex`.) A sweep that leaves no survivor would therefore be an
impossibility theorem for

> no algorithm of the cyclic phase rule at clauses 1–3, with five colours and
> safe lights, solves rendezvous for two robots in the ASYNC model of §2 of
> `paper/two-colour-impossibility.tex`

and for nothing wider. Each clause of that sentence is load-bearing. It would
**not** be an impossibility result for five colours as such, nor for
five-colour class-L algorithms, nor for regular or atomic lights (the same rule
at regular lights is a separate and twenty times larger job), nor evidence that
the restriction to clauses 1–3 is harmless. The restriction is principled — clauses 1–3 are
established exhaustively by the three-colour census, which is why `--level free`
is the level to run — but it is still a restriction, and 5.2 × 10⁻¹⁵ of a space
is not the space. Write the qualification into any sentence that reports the
result; the program's own closing block does.

The converse case is the more useful one: if the sweep leaves survivors, those
survivors are the complete list of places in that space where a five-colour
safe-light algorithm of this rule could be, which is a finite object that can be
attacked one element at a time.

## What it does to each candidate

Cheapest stage first. Every stage is exact: everything explored is a legal
execution of the continuous model of §2 of
`paper/two-colour-impossibility.tex`.

1. **exact FSYNC** — a fully synchronous execution is a legal asynchronous one
   in which no Look overlaps a write, so an FSYNC livelock is a real livelock
   under any light consistency. Deterministic, n² states.
2. **exact SSYNC** — same argument, n² states and three successors each.
3. **exact ASYNC**, depth-first then breadth-first, at the escalating
   `--budgets`, in the affine quotient with exact rational coordinates.
4. one more breadth-first pass with the flight sampling cut to `--final-keep`
   (default: the fraction 0 alone). A **subset** of the seven sampled fractions
   only removes adversary moves, so a NO stays sound, and the quotient graph
   collapses so the same budget reaches far deeper. This is the pass that
   emptied the three-colour residue in `scripts/classify.sh`. It runs after the
   smallest full-mask budget and before the larger ones, because its graph is
   the cheaper of the two — order changes the cost, never a verdict.

### The soundness rule

Restricting the **adversary** is safe and costs only completeness: the seven
sampled flight fractions, `--flight-keep`, the state budgets, `COORD_CAP`,
`--no-colocated`. Extending it is not, and neither is any transition no real
execution performs — the `MISS` and `SAME`/`NEAR`/`FAR` abstractions of
`fast_check` are exactly that, and they are not in this program.

**The affine quotient is not one of those restrictions, and an earlier version
of this list wrongly filed it as one.** Restricting the adversary deletes
edges, and deleting edges cannot create a cycle. Quotienting *merges states*,
and merging states can create a cycle that no execution performs: a coarser
quotient is not a weaker adversary, it is a different, wrong model that says
LIVELOCK more often. It is sound only because translate-and-positive-scale is a
genuine symmetry of the model and `normalise` picks a representative inside the
orbit — a mathematical claim, not a safe default, and the one
`selftest_quotient` exists to check.

**A restriction is harmless for a NO and fatal for `exh`, and those are not the
same thing.** A fair cycle among the edges that remain is still a fair cycle of
the full model, so a LIVELOCK survives any restriction. But *exhausting* a graph
from which edges have been deleted is exhausting a subgraph, and a subgraph
carries no claim at all about the model the campaign is about. Both restrictions
the CLI offers — `--flight-keep` and `--no-colocated` — are therefore tested
before `exh` is awarded (`Opts::full_adversary`).

That distinction was got wrong once here and is worth the warning. `exh` used to
be gated on the flight mask alone, so a run with `--no-colocated` marked its
survivors `exh`. Measured over the whole three-colour rule space: that run
leaves 51 survivors, of which 42 exhaust their (restricted) graph. The old build
called all 42 `exh` — "no larger budget changes this answer". Feeding those 42
back through the *same binary* with the full adversary returns **35 LIVELOCK and
7 UNDECIDED**: 35 of the 42 are algorithms this program refutes outright, and
the 7 are the true survivors. `--selftest` now contains two controls that fail
if that gating regresses.

**Budget exhaustion reports UNDECIDED, never NO.** `campaign/RESULTS.md` §2.5
records a defect of that shape in the earlier work, so the four ways a
candidate can end up undecided are counted and reported separately:

| marker | meaning |
|---|---|
| `exh` | the reachable quotient graph was built **in full**, against the **full adversary** — all seven flight samples, co-located Looks allowed — and every strongly connected component tested. No larger budget changes this answer. The only marker that means "the checker looked". Relative to the model of §2 of `paper/two-colour-impossibility.tex`: see the caveat below. |
| `rexh` | exhausted, but against a **restricted** adversary (`--flight-keep` or `--no-colocated`). That graph is a subgraph of the full model's, so nothing follows about the full model — and in particular this is *not* budget-independence. |
| `trunc` | the state budget ran out. The search saw a strict subgraph; nothing follows. |
| `cap` | `COORD_CAP` dropped a successor, so the graph has a hole no budget closes. Nothing follows. |

All four are printed in every progress line, in the sweep summary, in the
`--list` summary and in `--audit`, and the four always sum to the survivor
total. `--verify`, `--list` and the sweep each echo the adversary they ran
against, so a saved log says whether `exh` was even available.

**What `exh` is `full` relative to, under `--light safe`.** `Opts::full_adversary`
tests the two restrictions the CLI can impose — `--flight-keep` and
`--no-colocated` — and nothing else. It does not know about the write window,
which is Definition 5 of the paper: the window opens at EndWrite *and only when
the colour about to be published differs from the one displayed*. Under regular
lights that is the definition and there is nothing to say. Under **safe** lights
it is narrower than a textbook safe register, where a write of the value already
held is still a write and a concurrent read may return anything: the reference
`src/promela/Robots.pml` opens its window on `robot[other].is_computing` with no
such side condition. The narrowing is in the sound direction — fewer runs, so a
LIVELOCK still transfers — but it is a real restriction, and it is measurable:
on a four-colour safe candidate the shipped build reaches **60** states and a
build with the Promela window reaches **117**, and both print
`flight mask 1111111   (full)`.

So `exh` under `--light safe` means "exhausted against the full adversary *of
the Definition-5 model*", not "of a Lamport safe register". Nothing at four
colours depends on this — there are no safe-light survivors to label — but a
five-colour run is expected to produce survivors, and this is what their `exh`
will and will not mean. It is left as a documentation point rather than folded
into `full_adversary` because the model this campaign is about is the paper's,
and changing it would silently reclassify every future safe-light survivor.

## Verifying the binary before launching

```bash
./campaign_dual --selftest         # ~7 s on 8 idle cores -- run.sh gates on this
./campaign_dual --selftest full    # ~450 s: adds the four-colour decoder
                                   # bijection (136 048 896 indices) and the
                                   # two three-colour ground truths
                                   # (64 580 166 algorithms each)
```

The quick pass opens with the **three semantic controls** — the readable
colours, the readable positions and the state quotient. They are the only
controls that can exist for the safe-light path, they are checked against their
definitions rather than against a verdict, and between them they catch eleven
hand-built mutants that the suite passed before they existed. See "The
safe-light control" below for why a verdict cannot do this job, and "Residual
risk" at the end for what they still do not cover.

Run `--selftest full` once on the server before the first launch; `run.sh` runs
the quick pass on every launch and resume, and `SELFTEST=full ./run.sh ...`
makes it run the long one instead.

The selftest reproduces the ground truths of `proof/DUAL_CHECKER.md` §7.1:

| | expected | measured |
|---|---|---|
| 2 colours, distance-aware, regular | 0 survivors of 1 679 616 | 0; 1 306 368 / 347 328 / 25 920 |
| 2 colours, distance-aware, safe | 0 survivors of 1 679 616 | 0; same three |
| 2 colours, distance-aware, atomic | exactly `fast_check`'s **162**, by set equality | 162, `exh` |
| 3 colours, class L, regular (`full`) | exactly `fast_check`'s **7**, by set equality | 7, `exh` |
| 3 colours, class L, safe (`full`) | 0 survivors of 64 580 166 | 0 |

The three-colour stage totals reproduce `proof/DUAL_CHECKER.md` §7.1 to the
unit: FSYNC 52 621 986 and SSYNC 11 283 233 under both lights, and ASYNC
634 077 + 23 253 + 17 610 = 674 940 regular, 673 828 + 986 + 133 = 674 947 safe.

Plus the decoder bijection, the code-string round trip, and four named
algorithms: `Regular3` and `Reg4` must **not** be refuted with regular lights
(both are certified by `fast_check`) and must be refuted with safe lights.

### The control that matters most for a five-colour run

`fsync_livelock` is a closed form: it decides whether a fully synchronous run
gathers from the pair of moves alone, never touching a position. It is also
what decides almost everything. On three million uniform draws of the
five-colour rule space with safe lights:

```
FSYNC 2 993 932 (99.80%)   SSYNC 5 548 (0.18%)   ASYNC 520 (0.017%)   survivors 0
```

So a five-colour sweep is, to a first approximation, that one function's output,
and none of the other controls can see it — they exercise `seen_colours`,
`observed_pos12` and `normalise`, which the synchronous filters never call, and
every *ground truth* in this suite is at two, three or four colours. That gap
was demonstrated, not imagined: a build whose closed form never gathers at
`n >= 5`

* passes `--selftest`,
* reproduces the four-colour sweep to the unit (136 048 896, 0 survivors),
* and refutes every five-colour candidate it is given, by FSYNC alone.

Nothing above would have told you apart from the real thing.

So `selftest_fsync` checks the closed form against `fsync_gathers_naive`, a
from-scratch simulation with exact positions written from the model rather than
from the closed form, over every starting colour pair, on algorithms drawn at
**every palette size from two to MAXCOLORS** — half from the rule, half uniform,
since the rule reaches only a thin slice. 14 000 algorithms on the quick pass,
140 000 on the full one. Both the `n >= 5` mutant and a subtler one that drops a
single gather pair at every palette size are caught, with the unsoundness
banner.

`ssync_livelock` is the same shape — a closed form over colour pairs, settling
0.18% of a five-colour sweep but 4% at four colours and 17% at three — and has
the same control. `selftest_ssync` checks `ssync_edges` against
`ssync_round_naive`, again with exact positions and from six starting pairs
including negative and reversed ones, over every colour pair and all three
activations. It rests on three claims and checks all three: a lone mover gathers
exactly when its move is ToOther, both movers gather exactly on the three listed
pairs, and otherwise the robots stay at distinct points — the last being what
lets a colour pair stand for a configuration at all. If any verdict depended on
the positions, the six pairs would disagree with the one edge label and the
control would fail. The fair-cycle criterion on top is checked against
`fair_scc_naive`, a cubic brute force over the same graph.

### The safe-light control, and why it cannot be a verdict

Every ground truth above that involves safe lights is a zero or a refutation,
and that is not an accident: **no algorithm is known to survive safe lights at
any palette size**, so no positive example exists to test a verdict against.
That matters because of the direction in which this checker fails. An
under-approximation loses soundness by becoming *too permissive*, and there are
three ways to be too permissive here: take a read the real light cannot
produce, find the other robot somewhere it never is, or **merge two
configurations that are not the same configuration**. All three refute at least
as much as the real thing, so all three pass every safe-light case above
unchanged. The whole four-colour result rests on a path no verdict can control.

Hence three controls, each checked against its own definition. Each separates a
failure that costs soundness — which prints a banner — from one that is only a
semantics change, which does not.

So the first line of the self-test checks the readable set itself, over every
(phase, colour, pending colour) the state word can hold, at every palette size,
against a reference written from the definitions rather than from the code —
7105 sets in all. `Model::seen_colours` is the only place the light consistency
is interpreted, so this exercises the code the search actually runs. It checks
three things, and separates the first from the others because only the first is
about soundness:

1. **outside the write window the read is the displayed colour and nothing
   else** — a build offering a choice while the other robot is idle, moving or
   in flight is reading something the light never shows, and its refutations are
   worthless. A failure here prints a banner saying so.
2. inside the window the set is exactly what the definitions give;
3. atomic ⊆ regular ⊆ safe, pointwise.

Three mutants were built and all three are caught, where **all three pass the
self-test this program had before the control existed**:

| mutant | old self-test | now | sound? |
|---|---|---|---|
| window always open | passed | FAILED, banner | no |
| window open while the other robot is in flight | passed | FAILED, banner | no |
| window open whenever the other robot is computing | passed | FAILED, no banner | yes — this is the reference Promela reading, wider than ours |

The third is the useful one to understand. `seen_colours` opens the window only
when the colour about to be published *differs* from the one displayed, which is
Definition 7 of [DHTW23] read narrowly; `Robots.pml` opens it whenever the other
robot is computing. The narrow reading gives the adversary strictly less, so a
refutation found here is also a refutation against the wider one — the direction
an under-approximation needs. Widening it would be sound too, which is why that
mutant fails as a semantics change rather than as an unsoundness.

The position side has the same shape and the same hole, so it has the same
control. `Model::observed_pos12` is the only place the observed position is
chosen, and `selftest_flight` checks 1440 offers across every phase and a spread
of take-off/landing pairs: outside the flight exactly one reading is offered and
it is the other robot's own position; inside it every reading lies on the
segment actually being traversed; and sample 0 is always the take-off point,
which is what makes `--flight-keep 0` a restriction of the full adversary rather
than a different one. Two more mutants, both of which also passed the old
self-test:

| mutant | old self-test | now | sound? |
|---|---|---|---|
| drop the phase guard, so a Look samples the *stale* segment left in `land` from the previous cycle | passed | FAILED, banner | no |
| a sample fraction beyond the landing point | passed | FAILED, banner | no |

### The third control: the state quotient

The two controls above are about what a Look may *read*. The third is about
when two configurations are declared to be the same one, and it was added last
because the hole it closes was the largest.

`normalise` — translate the six coordinates so the minimum is 0, divide by
their gcd — is the only place in the program where distinct configurations are
merged, and the quotient it induces is where every cycle this program reports
is found. Nothing tested it. That is not a theoretical gap: a build whose
`normalise` **clamps every coordinate at 6**, merging configurations as far
apart as `(0,1,2,3,4,7)` and `(0,1,2,3,4,1000)`, passes the whole of
`--selftest full` with zero failures and exit 0 — including `3 colours, class
L, regular: exactly fast_check's 7`. `run.sh` would have launched it. Clamping
at 24, at 48, halving everything above 24, and zeroing the low 16 bits above
2²⁰ all do the same.

They are invisible for the same reason a too-permissive adversary is: a coarser
quotient says LIVELOCK *more* often, so it passes every zero and every
exact-set case in the suite. And unlike the adversary, it is not even in the
"restriction" family — see "The soundness rule" above.

`selftest_quotient` checks the quotient against its definition, in two halves.

1. **The representative is sound.** `normalise(v)` must be the image of `v`
   under a strictly positive affine map `x ↦ ax + b`. That single condition is
   enough on its own, which is why it carries the banner: if
   `normalise(v₁) = normalise(v₂) = w` with `w = a₁v₁ + b₁ = a₂v₂ + b₂` and
   `a₁, a₂ > 0`, then `v₂ = (a₁/a₂)v₁ + (b₁−b₂)/a₂`, so two configurations can
   be merged only when they really are the same configuration up to translation
   and positive scaling. Checked by exact cross-multiplication in `i128` — no
   division, no floats, no reliance on the arithmetic under test — over a
   corpus that includes a log-uniform spread up to 2⁴⁵, so that a quotient
   which is lossy only far from the origin is caught too. The contrapositive is
   checked pairwise as well: equal representatives only for equal orbits.
2. **The symmetry is a symmetry of the model.** Over real reachable states of
   real algorithms under the real full adversary, `succs` must commute with
   those maps: `φ(s)` and `s` must produce the same normalised successors, edge
   for edge — same target, same actor, same observed colour, same flight sample
   — and `gathered` must agree. This is what makes the exact arithmetic of the
   Look arm load-bearing rather than incidental: the midpoint is `12·pos + q`
   and the far point `2q` in a frame scaled by 24 precisely so that nothing
   rounds. Replacing the midpoint with a truncating division is caught here.

Canonical-form hygiene — minimum 0, gcd 1, idempotence, same orbit giving the
same representative — is checked too, but without the banner: a
different-but-still-affine choice of representative splits states that could
have been merged, which only makes cycles harder to close.

| mutant | old self-test | now | sound? |
|---|---|---|---|
| clamp every coordinate at 6 | passed, incl. `--selftest full` | FAILED, banner | no |
| clamp at 24 | passed, incl. `--selftest full` | FAILED, banner | no |
| clamp at 48 | passed, incl. `--selftest full` | FAILED, banner | no |
| halve everything above 24 | passed, incl. `--selftest full` | FAILED, banner | no |
| zero the low 16 bits above 2²⁰ | passed, incl. `--selftest full` | FAILED, banner | no |
| double every representative | passed | FAILED, no banner | yes — still an affine image, just not canonical |
| truncating midpoint in the Look arm | FAILED (4 other lines) | FAILED, banner | no |

**Eleven mutants in total across the three controls**, every one of which
passes the self-test this program had before they existed, and every one of
which is now caught. Two of the eleven are sound-but-different and are
correctly reported *without* the banner: the wider Promela write window, and
the doubled representative. That is the measure of what the three controls are
worth — and the next section is the measure of what they are not.

One operational note: `--out` **appends**, which is what resume needs — a
restart must not lose survivors found before it — but it means a stale file left
at that path is carried silently into the new run's output. The `--state` file
is bound to the build fingerprint; the `--out` file is not. Use a fresh
directory per campaign.

### The four controls that are not ground truths

A ground truth is a *result* the checker must reproduce. A control is an input
chosen so that a specific way of being wrong shows up. This suite needs both,
and it learned that the hard way three times.

* **Positive controls.** Two of the ground truths have an exact expected set —
  the 162 and the 7 — compared by set equality, so a checker hardwired to
  answer LIVELOCK fails them. `campaign/RESULTS.md` §2.2 shows the earlier
  campaign's selftest passing 9/9 on a binary stubbed to reject everything,
  because all of its safe-light assertions were negative. The zeros here have
  the same weakness on their own.
* **`budget 100 cannot refute`.** Every ground truth runs at a budget large
  enough that nothing truncates, so all of them report `trunc 0 cap 0` and none
  of them can see a build that answers NO when the budget runs out — the exact
  defect `campaign/RESULTS.md` §2.5 catalogues. A mutant of this program with
  `if mark == Trunc || mark == Cap { return no(...) }` at the tail of `decide`
  passed the whole suite, and then falsely refuted 53 of the first 300
  algorithms `fast_check` certifies at four colours. The control puts the 162
  through a budget of 100 with the exact filters switched off: nothing can be
  decided, so all 162 must survive and all 162 must be marked `trunc`. The
  mutant returns 0 survivors and fails.
* **Three `rexh` controls.** No ground truth restricts the adversary, so
  `rexh` never appeared in the suite at all and both defects described above
  lived in untested code. The controls now run the 7 under `--flight-keep 0`,
  the 7 under `--no-colocated`, and the whole three-colour rule space under
  `--no-colocated`, and require `exh == 0` in each. A build that gates `exh` on
  the flight mask alone fails two of the three.

Both mutants were built and both are caught by the **quick** pass, which is what
`run.sh` gates on.

### Provenance of the checker itself

The checker is not a reimplementation. Large blocks are byte-for-byte identical
to `src/bin/lasso_check.rs`, which is easy to check and worth checking:

```
  775 lines   lasso_check 510-1284   <->  campaign_dual  665-1439
  347 lines   lasso_check 1949-2295  <->  campaign_dual 2027-2373
  192 lines   lasso_check 318-509    <->  campaign_dual  468-659
   74 lines   lasso_check 1872-1945  <->  campaign_dual 1951-2024
   29 lines   lasso_check 282-310    <->  campaign_dual  439-467
```

That is **1 417 of `lasso_check`'s 2 405 lines** in runs of twenty or more, and
1 622 counting every matching line. One contiguous 775-line run covers the whole
ASYNC model and the lasso search together. By function:

| block | difference |
|---|---|
| the two exact sync filters (stages 1 and 2) | none |
| the exact ASYNC model (`St`, `normalise`, `Model::succs`, `inits`) | one added named constant, `FULL_FLIGHT_MASK` |
| the lasso search (`Search::run`, `run_bfs`, the fair-SCC tests, Tarjan) | none |
| the certificate writer (`witness`, `cert_json`) | `witness` takes the budget and mask as parameters, so a lasso is replayed at the settings that found it rather than at the largest configured budget |

What is new here is the enumeration, the pipeline's pass schedule and markers,
the sharding and checkpointing, the audit, the selftest and the CLI. Agreement
was also measured directly, on the shipped binary: **18 000 record comparisons**
— 600 scattered four-colour codes × three light models × two budget schedules ×
five flag sets (default, `--skip-dfs`, `--lean-bfs`, `--no-colocated`,
`--flight-keep 0,1`) — give identical verdict, stage and state count in both
programs, with **no differing record**. The markers agree too, checked
separately where survivors exist: the 162 at budgets 100 / 2 000 / 400 000 under
all three lights give the same `trunc` and `exh` in both. The only difference is
cosmetic — `lasso_check` prints `UNKNOWN` where this prints `UNDECIDED`, and
prints a filler marker on a LIVELOCK where this prints `-`. A larger run of
180 000 comparisons was made against the build before these fixes.

### Verifying the decoder against `campaign/campaign.rs`

The enumeration must be the same one the over-approximating campaign swept, or
the two results are not about the same set. `--dump-table` writes the raw
decoded tables so the two decoders can be compared byte for byte:

```bash
# turn campaign/campaign.rs into a dumper without touching its decoder
sed 's/^fn main() {$/fn main_campaign_unused() {/' ../campaign/campaign.rs > ref.rs
cat >> ref.rs <<'EOF'
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let n: u32 = a[0].parse().unwrap();
    let level = match a[1].as_str() { "free" => Level::Free, "opp" => Level::Opp,
        "sub" => Level::Sub, _ => Level::Strict };
    let (lo, hi): (u64, u64) = (a[2].parse().unwrap(), a[3].parse().unwrap());
    let cells = (n * n) as usize;
    let so = std::io::stdout();
    let mut w = std::io::BufWriter::with_capacity(1 << 20, so.lock());
    let mut buf = vec![0u8; 2 * cells];
    for i in lo..hi {
        let al = Algo::pattern(n, level, i);
        buf[..cells].copy_from_slice(&al.nc[..cells]);
        buf[cells..].copy_from_slice(&al.mv[..cells]);
        w.write_all(&buf).unwrap();
    }
    w.flush().unwrap();
}
EOF
rustc -O -o ref ref.rs
cmp <(./ref 4 free 0 136048896) <(./campaign_dual --colors 4 --level free --dump-table 0 136048896)
```

That has been run: **byte-identical over all 136 048 896 four-colour indices at
level `free`**, and over all 19 683 three-colour indices at all four levels.
The SHA-256 of the four-colour stream is
`5a562b77e4a16994871da2b39f413317119bf3cf3c750b651a58a80eb21be19a`; the shipped
binary reproduces it, so the two campaigns are provably enumerating the same
136 048 896 algorithms.

`--selftest` also checks the decoder from the inside, with an independent
re-encoder (`index_of`) that rejects any table whose clause-forced cells are
wrong; `index_of(pattern(i)) == i` over a whole space says the decoder is a
bijection onto the clause-1–3 set.

## Measured cost

Measured on one core of an eight-core Apple M2 (rustc 1.95, `rustc -O`), with
`--budgets 20000,400000` and the default final pass, using `--bench` on a
uniform sample, machine otherwise idle. The sample sizes differ because the
estimator is only stable once it has seen enough of the candidates that reach
the ASYNC search (see below); the regular-light rows reach it far more often, so
they converge on fewer draws.

| | draws | decode | + FSYNC + SSYNC | whole pipeline | whole space, 1 idle core |
|---|---|---|---|---|---|
| 4 colours, safe | 3 M | 0.029 µs | 0.137 µs | **4.97 µs** | 0.19 core-hours |
| 4 colours, regular | 200 k | 0.028 µs | 0.132 µs | **195.7 µs** | 7.4 core-hours |
| 5 colours, safe | 3 M | 0.037 µs | 0.115 µs | **0.250 µs** | **31.6 core-days** |
| 5 colours, regular | 1 M | 0.037 µs | 0.117 µs | **5.07 µs** | 638.9 core-days |

The five-colour safe row's 3 000 000 draws contained 2 993 932 FSYNC
refutations, 5 548 SSYNC, 514 dfs, 6 bfs and **0 survivors**.

**Use the loaded figure for planning, not this one.** The last column is a
single core of an otherwise idle machine, which is not the machine a campaign
runs on. Running the same bench in **eight concurrent processes**, one per core,
gives **0.404 µs/candidate at five colours — 51 core-days**, a 1.62× penalty,
because four of these eight cores are efficiency cores. The four-colour sweep
above shows the same thing from the other direction: 1 013 core-seconds for
136 048 896 candidates is 7.3 µs/candidate/core against the 4.97 µs one idle
core measures, a factor of 1.48.

So: **plan the five-colour safe campaign at roughly 50 core-days**, and treat
31.6 as the best case. On a homogeneous server the gap should be smaller, but
measure it there rather than assuming — running `--bench` once per core
simultaneously takes a minute and is the number that matters. Five-colour
*regular* lights is the long job at 639 core-days idle, so budget over 1 000.

**Three things will mislead you if you calibrate carelessly.**

* *A small sample measures the wrong thing.* At five colours only 0.017 % of
  candidates get past FSYNC and SSYNC, and each of those costs about 0.8 ms
  against the 0.04 µs a refuted one costs. A sample of 50 000 contains about
  ten of them, so its mean is whatever those ten happened to cost: the same
  command that reports 0.25 µs at three million draws reported 6.7 µs at fifty
  thousand. Use a million draws or more.
* *A loaded machine measures the load.* The same benchmarks run under a load
  average of 30 on these eight cores reported 82.6 µs at four colours and
  3.7 µs at five — 16× and 14× too high.
* *Never compute core-time as wall × threads.* A near-empty shard costs 0.50 s
  of wall time and **0.00 s of user time**, because the checkpoint thread sleeps
  in 500 ms ticks; multiplying that idle tail by the thread count inflated one
  five-colour estimate by 4.2×. Use user+sys.

### Where the time actually goes

| | decode | sync filters | ASYNC search |
|---|---|---|---|
| 4 colours, safe | 0.6 % | 2.2 % | **97.3 %** |
| 4 colours, regular | 0.0 % | 0.1 % | **99.9 %** |
| 5 colours, safe | 14.9 % | 31.0 % | **54.2 %** |
| 5 colours, regular | 0.7 % | 1.6 % | **97.7 %** |

The two exact sync filters settle 98.7 % of the four-colour space and 99.98 %
of the five-colour one — at five colours, 99.798 % fall to FSYNC alone and
0.185 % more to SSYNC — but *settling most of the candidates is not the same as
taking most of the time*. Each of the few that get past them costs **0.38 ms at
four colours and 0.80 ms at five**, and that is the majority of the run at both
palette sizes. Optimising the filters is therefore worth much less than it
looks:

* A rewrite of `fsync_livelock` that computes the same predicate on the
  functional graph of the round map, in one pass over the n² colour pairs
  instead of running each start to conclusion, was written and measured against
  the shipped one on the same inputs (identical answers on 500 000 draws at
  four and five colours). **It is 1.00× — no gain at all.** It looks 1.4×
  faster if the algorithms are decoded into a vector first, which is a
  memory-bound benchmark of something the program never does. It is not in this
  program.
* What does move the cost is `--budgets`. The sweep's job is to be cheap; the
  survivors are few enough to take the expensive budgets separately. See "the
  three passes" below.

The cost is not merely non-uniform across the space, it is concentrated in
narrow bands: a probe across one costly five-colour shard found 45 % of
candidates reaching the ASYNC search at two offsets and 100 % FSYNC everywhere
else. Contiguous shards were measured **71× apart** at five colours and 164×
apart at four. **Calibrate only with `--bench`**, which samples uniformly, never
with a contiguous shard.

```bash
./campaign_dual --colors 5 --light safe --bench 3000000
```

This also bears on `NSHARDS`: `run.sh`'s default of `64 × JOBS` gives
five-colour shards of about 21 billion candidates, far coarser than the costly
bands, so no shard is made entirely of expensive candidates. Raising `NSHARDS`
far enough that a shard spans only a few free-move patterns would reintroduce
stragglers.

## What it has been run on

Every figure here was measured on this machine, most of them by the shipped
binary; the few that come from the build before the marker and checkpoint fixes
say so, and none of those touch a code path those fixes changed.

### Four colours, safe lights, the whole space — finished

136 048 896 candidates, `--budgets 20000,400000`, 64 shards, 8 concurrent
single-threaded workers on an 8-core M2, driven by `./run.sh 4 safe` — selftest,
sweep and audit in **2 min 37 s** of wall time and **1 013 core-seconds**
(user + sys). The campaign-level totals below are `--audit`'s, read from the 64
checkpoints, not from the logs:

```
candidates scanned : 136048896 of 136048896 (measured)
NO from exact FSYNC: 128770560
NO from exact SSYNC:   5537116
NO from ASYNC dfs  :   1735372
NO from ASYNC bfs  :      5848
NO from final pass :         0
NO total           : 136048896
SURVIVORS          :         0
  exhausted  (exh) : 0
  restricted(rexh) : 0
  truncated (trunc): 0
  capped      (cap): 0
```

The stage counts sum to the size of the space exactly, all four undecided
markers are zero, and `--audit` reports 64 of 64 shards complete. The survivor
and marks files are empty, which is the result.

**Every algorithm of the cyclic phase rule at clauses 1–3, four colours, safe
lights, has an exhibited real livelock.** `campaign/` had certified none of them
with the over-approximating checker, which by itself said nothing; this settles
the space — the space *of that rule*, at four colours, with safe lights, which
is 7.4 × 10⁻¹⁰ of the four-colour class-L space. It is not a statement about
four-colour algorithms in general.

Passes 2 and 3 of the `classify.sh` strategy were run and were **vacuous**:
pass 1 left nothing, and the built-in restricted-mask pass contributed 0, so the
residue never needed them.

**The two checkers agree exactly on the synchronous filters.** `campaign/`
reports, for the same space, `pass FSYNC 7278336` and `pass SSYNC 1741220`.
Here 136 048 896 − 128 770 560 = **7 278 336** and 7 278 336 − 5 537 116 =
**1 741 220**. The over-approximating FSYNC/SSYNC checks and the exact
under-approximating ones settle the same algorithms, to the unit. At three
colours the same holds: `campaign/` reports 19 683 / 9 045 / 2 496, and the dual
refutes 10 638 then 6 549, which is the same partition. That is what should
happen — on a synchronous schedule no Look overlaps a write and no robot is
caught in flight, so the over-approximation is exact there and the two checkers
are testing the same thing — but it is worth having measured.

### Three colours, the whole cyclic phase rule, all three light models

The certified set and the survivor set are byte-identical, so the undecided set
is empty and the two checkers meet exactly at the boundary:

| lights | `campaign` certifies | this program leaves | undecided |
|---|---|---|---|
| regular | 7 | 7 (the same 7) | 0 |
| safe | 0 | 0 | 0 |
| atomic | 129 | 129 (the same 129) | 0 |

### Four colours, regular lights: YES and NO are disjoint

`campaign/` certifies **39 182** algorithms of that space — regenerated here by
running `campaign/campaign` again, which reproduced the number exactly. Every
one of them was put through this program on the build before these fixes:
**39 182 UNDECIDED, 0 refuted** (`exh` 17 659, `trunc` 18 613, `cap` 2 910,
summing exactly). The shipped binary re-ran
**27 931 of those 39 182** (71 %) at the full default schedule: 27 931
UNDECIDED, **0 refuted**, `exh` 13 635 / `trunc` 11 759 / `cap` 2 539. The
remainder was not run only because the four-colour regular space is expensive
— 196 µs per candidate against 5 µs for safe lights — and `--list` is
single-threaded; nothing went wrong. The
7 and the 162 were each also run through 30 combinations of `--flight-keep`,
`--no-colocated`, `--no-early-exit`, `--skip-dfs --lean-bfs`, `--skip-bfs` and
`--skip-sync`: 0 LIVELOCK in all 60 runs. An algorithm both certified and
refuted would mean one of the two checkers is unsound; none is.

This property cannot be affected by the fixes in any case: `full_adversary()`
only chooses between the `Exh` and `RExh` *markers*, every `no(...)` in `decide`
still returns `Verdict::Livelock`, and budget exhaustion still falls through to
`Verdict::Unknown`. No verdict changed.

The four-colour **regular** space has not been swept to completion and its
survivor census is therefore not a result. It was used only for the
disjointness and resume tests.

### Certificates: replayed by an independent validator

**6 000 refutations emitted from this binary and replayed, 6 000 of 6 000
validated**, 0 failures, by `scripts/check_certificate_n.py` — a validator that
shares no code with this program and replays in exact rationals in the **full**
continuous model, with the observed position allowed anywhere on the segment
rather than at the seven sampled fractions.

The 6 000 are one scattered 1 200-code sample of the four-colour space put
through five different pipelines, so that every stage is covered:

| pipeline | refutations by stage |
|---|---|
| default | Fsync / Ssync / Async |
| `--skip-dfs` | forces `AsyncBfs` |
| `--budgets 300` | forces the restricted final pass |
| `--skip-sync` | everything through ASYNC |
| `--skip-sync --skip-dfs --skip-bfs` | **pure `AsyncKeep`** |

Totals across the five: Fsync 3 408, Ssync 168, Async 1 210, AsyncBfs 8,
**AsyncKeep 1 206**. Against the 136 048 896 refutations of the four-colour
sweep that is a sampling rate of 4 × 10⁻⁵; the sample was chosen to cover every
stage, not to be large. The load-bearing cases are the 1 206 found under a
**restricted** flight mask — those are the ones where soundness could plausibly
have been lost, and every one of them replays as a legal execution of the full
model, which the validator knows nothing about.

The validator was itself checked for vacuity (on the build before these fixes,
whose certificate path is unchanged): seven targeted mutations of real
certificates were rejected 200/200 each (off-segment observation, altered rule
move, dropped loop event, robot-1 `EndMove`s removed, shifted initial
configuration, code/table mismatch), and event-swapping 180/200 — the 20 that
pass are legal reorderings of independent events. Replaying safe-light
certificates under the regular and atomic models rejects about a third of them,
so the validator really does enforce the light model.

### Resume: the counts survive being killed

A 11 337 408-candidate four-colour shard was **SIGKILLed 23 times** across 103
invocations. Its final stage counts —
`10 778 304 / 344 372 / 213 821 / 911`, scanned 11 337 408 — are byte-identical
to an uninterrupted run of the same shard. Separately, a shard killed six times
enumerated, after deduplication, exactly the same algorithms as an uninterrupted
run: resume re-does, and never skips.

## Running it

```bash
./run.sh 5 safe                       # 64*cores shards, one per core at a time
JOBS=32 THREADS=2 ./run.sh 5 safe     # 32 concurrent shards of 2 threads each
NSHARDS=4096 ./run.sh 5 safe results-5-safe
```

`run.sh` runs the selftest first and refuses to launch if it fails, keeps `JOBS`
shards in flight (topping the pool up every two seconds as they finish, rather
than running fixed batches and waiting for the slowest member of each), captures
every shard's exit status by name, and finishes by running `--audit`. It is safe
to re-run in the same directory — every shard resumes from its own checkpoint —
but not with different settings; see "Resume" below.

Environment: `JOBS` (concurrent shards, default all cores), `THREADS` (workers
per shard, default 1), `NSHARDS` (default `64 * JOBS`), `BUDGETS` (default
`20000,400000`), `LEVEL` (default `free`), `SELFTEST` (`quick` or `full`),
`EXTRA` (flags passed to every shard).

### Sharding across machines

`--shard I/N` takes a contiguous slice of the index space, and the slices
partition it exactly — checked over five space sizes × nine shard counts up to
100 000, including shard counts exceeding the space: no gaps, no overlaps, the
tail always reaches the space exactly. So the union of the outputs of shards
`0/N` … `N-1/N` is the result of the whole run.

`run.sh` sweeps a *whole* space, so it is the wrong tool for several machines.
Give each machine a contiguous band of one global shard numbering instead —
`S` shards each, `M` machines, `M*S` shards in total — and drive the binary
directly:

```bash
# machine i of M, with its own directory
for s in $(seq 0 $((S-1))); do
  ./campaign_dual --colors 5 --light safe --shard $((i*S + s))/$((M*S)) \
      --out results/survivors-$((i*S+s)).txt \
      --marks results/marks-$((i*S+s)).txt \
      --state results/state-$((i*S+s)).txt &
done; wait
```

Collect every machine's `state-*.txt` into one directory at the end and run the
audit over the global shard count:

```bash
./campaign_dual --audit results --colors 5 --light safe \
                --budgets 20000,400000 --shard 0/$((M*S))
sort -u results/survivors-*.txt > SURVIVORS.txt
```

The audit re-derives each shard's range, checks each checkpoint against it, and
exits nonzero unless the per-shard scans sum to the whole space — so a machine
that never came back is visible as a coverage shortfall rather than as a
smaller number nobody questions.

### Resume, and why the coverage numbers survive it

The program checkpoints to `--state` every half second and continues from it on
restart. The checkpoint is **not** a bare watermark. It records:

```
campaign_dual-state 3
what colors=4 level=Free light=Safe space=136048896 shard=0/12 range=0..11337408
how budgets=[20000, 400000] final=50000@0000001 mask=1111111 skip_sync=false \
   skip_async=false skip_dfs=false skip_bfs=false lean_bfs=false \
   no_colocated=false early_exit=true
who build=a07ef67b84f2ec70
done 11337408
counts 11337408 11337408 10778304 344372 213821 911 0 0 0 0 0
```

(that is a real one, wrapped here for width: the `how` line is one line on
disk. The eleven counts are scanned, considered, fsync, ssync, dfs, bfs, keep,
exh, rexh, trunc, cap.)

Three things follow.

* **A checkpoint that does not match the run is refused, not resumed from.**
  The earlier version stored a bare integer and guarded it only with
  `lo <= v <= hi`, which is not a guard: a four-colour shard 0/8 finishes at
  17 006 112, that number sits legitimately inside five-colour shard 0/8, and
  pointing a five-colour run at the leftover file made it announce `resuming at
  17006112` and skip seventeen million candidates it had never examined — with
  the internal `scanned == hi - resume` assertion still passing, because
  `resume` is exactly what was skipped. Now any mismatch of palette, level,
  light, space, shard, range or checker flags exits 2 and names the difference.
  Changing `--budgets` mid-campaign is a mismatch too, deliberately: a shard
  half-decided at one budget and half at another is not a statable result.
  So is changing `NSHARDS`, which changes every shard's range. If you need
  either, use a fresh output directory; the message names the field that
  differs, so it is obvious which.
* **The checkpoint is bound to the build that wrote it.** The `who` line is a
  hash of the source. Until it existed the checkpoint recorded the settings but
  not the *program*, so a different binary with the same flags would report the
  previous build's totals as its own result — demonstrated with a build whose
  `normalise` clamps every coordinate at 6, which printed `19683 scanned / 129
  survivors` in a finished directory without scanning a candidate, with
  `--audit` still saying COMPLETE. That is exactly the shape of "apply a fix
  mid-campaign", which is what a run measured in weeks invites. A changed
  source now exits 2 and prints both hashes. Two consequences worth knowing:
  **any** source edit, including a comment, invalidates existing checkpoints
  and needs a fresh directory; and `--audit` must be run with the same build
  that produced the checkpoints. It is the source and not the executable that
  is hashed, because `rustc -O` is not byte-reproducible here — two builds of
  this file differ — so hashing the binary would break resume on every honest
  rebuild. The cost is that the file must be named `campaign_dual.rs` when it
  is compiled: to build a variant, copy it under that name into its own
  directory.
* **The stage counts survive restarts.** `counts` covers exactly the contiguous
  prefix `[lo, done)` and nothing else, so the chunks that were in flight when
  the process died are re-scanned and counted **once**, not twice. That is what
  makes the campaign-level totals reproducible: 23 SIGKILLs left them
  byte-identical to an uninterrupted run. A finished shard re-run prints its
  whole completion block from the checkpoint instead of going quiet.

A resume re-does at most `threads × chunk` candidates, so a few survivors can be
written twice — `sort -u` the output; `run.sh` does. It never *skips*: the claim
on a chunk and its registration in the worker's slot happen inside one critical
section, and the checkpoint thread reads the counter and every slot inside the
same lock, so it can never observe a counter that has passed a chunk whose
worker has not registered. The earlier program did those as separate `Relaxed`
atomics and a checkpoint sampled between them could persist a watermark above an
unstarted chunk (`campaign/RESULTS.md` §2.5(8)). The two independent ways of
computing that watermark — the committed prefix and the minimum over the live
slots — are compared on every checkpoint, and a disagreement aborts the process
rather than being written to disk.

**Under a scheduler with a short kill timeout, watch for zero progress.** The
watermark cannot advance past the slowest chunk still in flight. A process
killed more often than its slowest chunk takes therefore makes **no forward
progress at all** — observed here: 77 consecutive kill/resume cycles at 3 s
intervals left the watermark on exactly the same index, because the region it
had reached contained a chunk of 40 000 candidates that took longer than that.
The same shard finished after 23 kills once `--chunk` was cut to 4 000. This is the
conservative direction and resume stays exact, but it is a livelock of the
operator's own. If it happens, lower `--chunk` (`EXTRA='--chunk 20000'`) or
raise the kill timeout.

### Checking coverage at any time

```bash
./campaign_dual --audit results-5-safe --colors 5 --light safe \
                --budgets 20000,400000 --shard 0/512
```

It reads the checkpoints and nothing else, and prints the campaign-level stage
totals, the marker breakdown, how many shards are complete, the coverage
percentage, and **which adversary the campaign ran against** — a campaign
launched with `EXTRA='--flight-keep 0 --no-colocated'` reports
`(RESTRICTED: exh is not available)` and `exh 0`, so the weaker claim cannot be
read as the stronger one. It exits 1 with an `INCOMPLETE` banner unless every
shard finished and the per-shard scans sum to the size of the space, and it
cross-checks `SURVIVORS.txt` against the survivor count the checkpoints claim.

**This, and not the logs, is the coverage proof.** A driver that aggregates the
per-shard logs cannot tell a complete campaign from a mutilated one, and both
ways of getting that wrong were live here:

* A shard that died was silently dropped. Shards were launched with `&` and
  reaped with a bare `wait`, which in POSIX `sh` returns 0 whatever the children
  did, so `set -eu` never fired. Forcing one shard of eight to fail produced a
  confident `survivors: 0` with stage totals summing to 17 222 of a
  19 683-candidate space — 2 461 candidates never examined, with nothing saying
  so. The same scenario now reports `shard 2 exited 101`, `7 complete of 8`,
  `coverage shortfall: 2461`, prints no survivor count at all, and exits 1.
* The coverage numbers were destroyed by resume. Logs were opened with `>`, so
  each re-run truncated the logs of the shards that were already finished, and
  a finished shard printed only `shard already complete`. A third, fully
  complete run of the same directory reported every stage as **zero** — a
  finished campaign presenting exactly like one that had scanned nothing. Now
  the logs are appended to, a finished shard re-prints its totals, and the
  campaign numbers come from the checkpoints regardless.

For a campaign whose entire value is that a survivor list is empty, an
undercount is indistinguishable from a coverage gap, and that is the one
ambiguity it cannot absorb.

### Threads, memory, guard rails

**Threads.** One worker per core by default; on Linux `available_parallelism`
honours cgroup quotas and `sched_setaffinity`, so under SLURM or a container it
takes the share it was given. There is no shared state on the hot path; the work
pool's lock is taken twice per chunk, i.e. about once per 10⁶ candidates. Prefer
several single-threaded `--shard` processes to one many-threaded process if the
scaling curve flattens: they share nothing at all. The four-colour safe run
above cost 1 013 core-seconds of CPU for 136 048 896 candidates — **7.3 µs per
candidate per core** across eight concurrent single-threaded shards, against the
4.93 µs one idle core measures. That 1.48× is the efficiency cores, not
contention: this is an 8-core M2 with four performance and four efficiency
cores, and the same ratio shows up at five colours. Nothing above eight cores
has been tested here.

**Memory.** The ASYNC stage is bounded by `--budgets`, and the peak is per
worker, not per process: size `--threads` against the RAM actually present.
Measured here on one of the repository's own hardest three-colour survivors,
which truncates at exactly 400 000 states, peak RSS is **159 MB** — so eight
workers all in their worst case need about 1.3 GB. Most candidates are nowhere
near that: one that exhausts at 3 218 states peaks at 2.8 MB. For the
large-budget passes
the depth-first pass is the problem, because it holds a 64-byte `Edge` per edge;
`--skip-dfs --lean-bfs` stores two bits instead, and `scripts/classify.sh`
measures that at about 270 bytes per state, i.e. ~3.5 GB per worker at
`--budgets 12800000`.

**Guard rails**, each one a defect `campaign/RESULTS.md` §2.5 records in the
earlier program:

* `--threads 0` is refused (§2.5(2): it printed a full completion block and
  wrote an end-of-range checkpoint having evaluated nothing). So are `--chunk 0`
  and a `--shard I/N` with `I >= N` or `N = 0`.
* The number of candidates scanned is **measured** and asserted against the
  width of the range before the shard is declared complete, rather than printed
  from the computed range size (§2.5(2)).
* Write errors abort rather than being discarded (§2.5(7)): a survivor that
  cannot be written is a lost result.
* A palette whose index space does not fit in a `u64` is refused rather than
  enumerated modulo 2⁶⁴ (§2.5(4)). Seven and eight colours exit 2 with the true
  size; six colours (9 606 056 659 007 943 744 = 18⁶ · 3²⁴) fits and is
  accepted.
* `--certificate` outside `--list`/`--verify` is an error rather than a silent
  no-op.

## Driving the survivors down: the three passes

The sweep runs the cheap schedule over the whole space. Whatever survives goes
through the expensive passes separately, because a large budget on every worker
at once is what exhausts a machine's RAM. This is `scripts/classify.sh`'s
strategy, with the same binary:

```bash
# pass 1 -- the sweep itself, already done
sort -u results-5-safe/survivors-*.txt > surv1.txt

# pass 2 -- a much larger budget, lean breadth-first
./campaign_dual --colors 5 --light safe --budgets 12800000 --skip-dfs --lean-bfs \
                --list < surv1.txt > pass2.log
awk '$1=="UNDECIDED" {print $NF}' pass2.log | sort > surv2.txt

# pass 3 -- the same budget with the flight sampling cut to the fraction 0
./campaign_dual --colors 5 --light safe --budgets 12800000 --skip-dfs --lean-bfs \
                --flight-keep 0 --list < surv2.txt > pass3.log
awk '$1=="UNDECIDED" {print $NF}' pass3.log | sort > UNDECIDED.txt
```

Two operational notes.

**`--list` is single-threaded and ignores `--threads`**, so on a large survivor
set passes 2 and 3 are serial jobs. Split the input and run the pieces in
parallel if that matters — `split -l $(( $(wc -l < surv1.txt) / 8 + 1 ))
surv1.txt part-`, then one `--list` per part (`split -n l/8` is GNU-only and
BSD `split` rejects it).

**Pass 3 runs the whole pipeline against a restricted adversary, so nothing it
leaves can be `exh`.** Its survivors are `rexh`, `trunc` or `cap`; `rexh` means
"the *restricted* graph was exhausted", which is not budget-independence and
says nothing about the full model. The `--list` summary prints all four markers
so the breakdown sums to the total, and adds a line saying the adversary was
restricted; the fourth column of the per-line output splits `UNDECIDED.txt` by
how each search ended.

Then the other side of the asymmetry, which is the only thing that can turn a
survivor into an algorithm:

```bash
../target/release/fast_check -L full 5 --light safe verify "<code>"
```

An algorithm both certified by `fast_check` and refuted here would mean one of
the two is unsound. That is a finding to report, never something to tune away.

## Certificates

A refutation is only worth as much as its replay. `--list --certificate` prints,
for every LIVELOCK, the lasso as an explicit event list with exact rational
observations, in the format `scripts/check_certificate_n.py` reads — a
validator that shares no code with this program and re-derives the model from
the paper:

```bash
./campaign_dual --colors 4 --light safe --list --certificate < sample.txt > cert.json
python3 ../scripts/check_certificate_n.py cert.json --light safe
```

The certificate a given build emits for a given code is **reproducible**: the
fair component the witness is taken from is now chosen by lowest component id
out of an `FxMap`. It used to come out of a `std::collections::HashMap`, whose
`RandomState` is seeded per process, so three runs of the same binary over the
same 300 codes produced three different certificate files — every one valid,
but none of them reproducible, which is the property an audit of a weeks-long
run needs. Verdicts never depended on it and did not change.

**The sweep emits no certificates.** `--certificate` is accepted with `--list`
and `--verify` only, and refused with a message elsewhere. A campaign therefore
keeps no replayable evidence of its own refutations; see "Residual risk".

## Options

```
modes (default: sweep the cyclic phase rule)
  --selftest [full]     known-answer tests, then exit
  --verify CODE         decide one algorithm and print the detail
  --list                decide the code strings on stdin (single-threaded)
  --audit DIR           campaign coverage from DIR/state-I.txt, I in 0..N
                        (N from --shard I/N); exits 1 unless it is complete
  --bench N             time the pipeline on N candidates drawn from the space
  --dump-table LO HI    raw decoded tables of [LO, HI), for decoder comparison
  --dump-codes LO HI    code strings of [LO, HI)

the space
  --colors K            palette size (default 5)
  --level L             free | opp | sub | strict     (default free)
  --distance-aware      --verify / --list: the codes carry s/d guards

the checker
  --light L             regular | safe | atomic       (default safe)
  --budgets L           up to four escalating ASYNC budgets (default 20000,400000)
  --flight-keep L       sampled flight fractions a Look may use (default all 7)
  --final-keep L        mask of the final restricted pass  (default 0)
  --final-budget N      budget of that pass, 0 disables it (default 50000)
  --skip-dfs  --skip-bfs  --lean-bfs  --skip-sync  --skip-async
  --no-colocated        forbid co-located Looks (Lemma L3).  A restriction of
                        the adversary: keeps a NO sound, and makes `exh`
                        unavailable for the whole run.
  --no-early-exit       only Tarjan's fair-SCC test, no O(1) back-edge test
  --certificate         --list / --verify: a replayable JSON certificate per
                        LIVELOCK

the run
  --threads N  --shard I/N  --out FILE  --marks FILE  --state FILE
  --progress SECS  --max-record N  --chunk N
```

## House rules

Only results that exhibit something are theorems, and both silences are empty.
A space with no survivors is a space in which *this program found no algorithm
it could not refute*; written out in full, "no algorithm of the cyclic phase
rule at clauses 1–3, at this palette size, with this light model, survives" —
which is not the same sentence as "there is no algorithm". A survivor is not an
algorithm that works. Report the numbers that were measured, together with the
budgets and masks that produced them, because the undecided set is not a fixed
object: it is whatever survives those settings. And report no total at all from
a campaign the audit calls incomplete.

## Residual risk

This program's output is a count, and a count is only worth what its worst
unexamined component is worth. This section is the list of those components. It
is deliberately written against the three controls above rather than in support
of them: they close two specific holes, not the general question.

### What the controls establish

`seen_colours`, `observed_pos12`, `normalise`, `fsync_livelock` and
`ssync_edges` + `has_fair_scc` are the places this checker can be too
permissive, and each is now checked against its definition or against a
from-scratch simulation rather than against a verdict — which is the only kind of check available on
the safe-light path, because no algorithm is known to survive safe lights at
any palette size and so no positive example exists.

* The readable colours are checked over every `(phase, colour, pending colour)`
  the state word can hold at every palette size from 2 to 8 — 7105 sets.
* The readable positions are checked over every phase and a spread of
  take-off/landing pairs, including reversed, degenerate and negative ones.
* The quotient is checked as a choice function on affine orbits, and `succs` is
  checked to commute with the symmetry on real reachable states.
* The two synchronous closed forms — which between them settle 99.98% of a
  five-colour sweep and 95% of the four-colour one — are checked against
  from-scratch simulations with exact positions, at every palette size from 2
  to 8, on algorithms drawn half from the rule and half uniformly.

Every hand-built mutant the suite passed before these controls existed is now
caught, and the ones that are sound-but-different are correctly reported without
the unsoundness banner. Each mutant fails exactly one control line:

| mutant | quick self-test | banner |
|---|---|---|
| colour: window always open | FAILED | yes |
| colour: open while the other robot is in flight | FAILED | yes |
| colour: no flip guard (the wider Promela reading — **sound**) | FAILED | no |
| position: samples the stale segment left in `land` | FAILED | yes |
| position: a sample fraction beyond the landing point | FAILED | yes |
| FSYNC: closed form wrong only at `n >= 5` | FAILED | yes |
| SSYNC: a lone mover never gathers | FAILED | yes |
| SSYNC: one simultaneous gather pair dropped | FAILED | yes |
| SCC: the fairness requirement dropped | FAILED | yes |

The sixth row is the one to keep in mind when reading a five-colour result: that
build passes every *ground truth* in this suite, reproduces the four-colour
sweep to the unit, and refutes every five-colour candidate by FSYNC alone. Only
the differential sees it.

### What they do not establish

**1. No banner does not mean sound.** A banner is a sufficient condition for
unsoundness, not a necessary one. The colour control's soundness check fires
only *outside* the write window, so an unsound widening *inside* it fails
without a banner — built and confirmed: a regular light that offers a third
colour in the window fails `light consistency` with no banner. (That particular
one is also caught by the `Regular3` and `Reg4` positive controls, and under
safe lights the in-window set is already the whole palette, so there is nothing
left to widen in-palette.) The rule to read the output by is: **a banner means
do not trust this build's refutations; any `FAILED` line at all means do not
launch.**

**2. The controls certify the ASYNC path, and the ASYNC path is the small
half.** `fsync_livelock` and `ssync_livelock` are closed-form and call none of
`seen_colours`, `observed_pos12`, `normalise` or `succs` — correctly, because in
a synchronous round no Look overlaps a write and none catches a robot in
flight. But that means the two exact filters settle 128 770 560 + 5 537 116 =
**134 307 676 of the 136 048 896 four-colour candidates, 98.7 %, with none of
the three controls touching them.** What those filters have instead is the
exact-set ground truths at two, three and four colours.

**3. And at five colours the small half is the whole thing.** Measured on nine
scattered blocks of the five-colour space — offsets 0, 3, 7×10⁸, 5×10⁹, 10¹⁰,
10¹², 5×10¹², 9×10¹² and the last 100 000 indices, 2 870 000 candidates in all
— the exact FSYNC filter settles **100 % of them**. The planned five-colour
campaign will therefore be, to a first approximation, one closed-form function's
result. (Contiguous blocks, not a uniform sample.)

**4. Every ground truth stops at four colours, and every control but one stops
below five.** `selftest_lights` sweeps palette sizes 2..8; nothing else does.
The two exact-set ground truths are at two and three colours; the named
algorithms `Regular3` and `Reg4` are at three and four. There is no five-colour
positive control and there cannot be one, because no five-colour algorithm is
known to be certified.

**5. The 7-sample flight abstraction is checked for soundness but not as a
choice.** `selftest_flight` checks that every offered reading lies on the real
segment and that sample 0 is the take-off point. A build that changed *which*
seven fractions `SAMPLES` holds would still pass: still on-segment, still
seven. That is sound but it is a different abstraction, and it would move every
state count and every `exh` silently. Cheap to close by asserting `SAMPLES`
against a literal.

**6. Def. 6 has no independent witness.** Four artefacts carry the readable-
position definition — `campaign_dual`, `selftest_flight`'s reference,
`scripts/check_certificate_n.py` and `proof/flight_model.py` — and they agree,
but agreement among them is evidence about the code, not about the model. For
the *colours* there is a genuinely independent witness: `src/promela/Robots.pml`
opens its write window on `robot[other].is_computing`, which is wider than
Definition 5, and the containment holds. For the *positions* there is none:
`Robots.pml` abstracts a flight as `SAME`/`NEAR`/`FAR` with `MISS` and has no
notion of a traversed segment at all, so nothing outside this tree confirms that
a Look may see the other robot at an interior point of its path. Closing this
needs a hand argument or a second model, not a control.

**7. Phase order, initial configurations and fairness are untested
semantically.** All three controls hold the discrete part of the state fixed,
so none of them sees extra *behaviour*. Two mutants confirm it, both passing the
whole quick suite: an extra initial configuration with a robot already in
flight, and a robot in `BeginWrite` discarding its committed colour and
destination to Look again — a plain violation of the five-event cycle. Their
defence is the verdict-based controls, which is to say the exact sets at two,
three and four colours.

**8. The campaign retains no certificates.** `--certificate` works with
`--list` and `--verify` only, and is refused with a message elsewhere. So a
multi-week run produces no replayable evidence for any of its refutations. The
README's claim that every four-colour candidate "carries an explicit, replayable
infinite execution" is a statement about what the binary can produce on request
— verified, repeatedly, on samples — and not about anything the sweep kept.
`scripts/check_certificate_n.py` shares no code with the Rust side and re-derives
the model from the paper, so certificate sampling is the one control that checks
the *refutation* rather than the code. Measured here at **18.8 ms of CPU per
certificate** end to end (emit plus validate, four colours, safe, ASYNC stage),
so sampling one four-colour refutation in 10 000 would cost about four CPU
minutes against a campaign measured in days. It catches a forgery only once one
occurs in the sample, so it is a monitor and not a proof — but it is the only
control here that would have caught every unsound mutant in this section.

### The strongest remaining way this program could report a refutation that is not real

**A defect in `fsync_livelock` or `ssync_livelock` that only bites at a palette
size no control reaches.** It has every property that makes a defect survive:
those two functions decide 98.7 % of the four-colour result and, as far as
sampling shows, essentially 100 % of the five-colour one; they are a closed-form
case analysis rather than a table lookup, so the argument for them lives in a
comment; none of the three semantic controls touches them; and their only real
defence — the exact-set ground truths — stops at four colours, with the
four-colour half of it resting on the single algorithm `Reg4`.

This is demonstrated, not conjectured. Narrowing the FSYNC gather combination to
fire only when `n >= 5` — one clause, gated above every control in the suite —
passes `--selftest` and `--selftest full` with zero failures and no banner, and
decides a 2 000 000-candidate four-colour sample identically to the shipped
build, because nothing in the suite ever evaluates that function at five
colours.

The runner-up is the same shape without the gate: **depth**. Every positive
control is decided inside roughly 8 000 states at two to four colours, with
`trunc 0`, while the campaign runs at budgets 20 000/400 000 under safe lights
and routinely truncates. No known-answer control has ever exercised the
truncation path.

Neither of these is closed by the three controls above, and neither is claimed
to be.
