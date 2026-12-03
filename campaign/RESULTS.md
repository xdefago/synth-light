# The five-colour safe-light campaign: results and audit

Campaign artefacts: `log-0.txt` (583 lines), `state-0.txt`, `solutions-0.txt`,
delivered from the server run of `run.sh safe`.

Everything below was re-derived on this machine (8-core Apple M2, rustc 1.95.0)
by running the code, not by reading the log. Where a figure is quoted from the
log or from a document, it says so. Where I could not establish something, it is
in **§2.0**, at the top, not in a footnote.

---

## 0. The rule that governs how any of this may be written up

The model checking here is **one-sided**. A PASS is a proof. A FAIL, and a search
that returns nothing, prove **nothing**: the algorithm may still be correct, and
the technique merely certifies nothing about it. This is the repository's own
position (`paper/regular-lights.tex` §`sec:semidecidable`, and line 973: *"An
'exhaustive' campaign with outcome none establishes that the technique certifies
nothing in that space, not that the space is empty"*).

So the campaign's result may **not** be written as "no five-colour safe-light
algorithm exists", "safe lights are impossible at five colours", or "we have
shown there is none" — not even hedged. The honest form is below in §1.

There is a second reason to be careful here, which is specific to this campaign
and is *not* in the repository: the implemented safe adversary is **stronger than
the published Definition 7**. Definition 7 (`docs/model-checking.pdf`) reads *"A
light is safe if a Look occurring during the change of its color can return any
color in the palette of the light."* The checker applies the palette-wide read
whenever the other robot is in its compute window, **even when the pending colour
equals the current one** — i.e. when no colour change is happening. `Light::Regular`
handles that case correctly (`if on != oc`); `Light::Safe` has no such guard
(`campaign/campaign.rs:530-535`, and the same in `src/promela/Robots.pml:19-29`,
so it is the reference model's convention, not a checker divergence). This only
*strengthens* the adversary, so PASS-is-a-proof survives untouched. But it means
the campaign's zero is a zero against something stricter than Definition 7.

---

## 1. What the campaign establishes

**It establishes a census, and a negative that certifies nothing.**

The strongest statement the run licenses, for the paper:

> Every one of the 10 896 201 253 125 colour-permutation classes of five-colour
> class-$\mathcal{L}$ full-light algorithms satisfying clauses 1–3 of the cyclic
> phase rule was enumerated and decided — the whole space, not a sample:
> 21 922 590 789 survived the FSYNC filter and 1 858 616 320 the SSYNC filter,
> and **not one was certified under ASYNC with safe lights**. Because the
> verification model is a conservative abstraction and the technique is therefore
> one-sided, a failure to certify is not a counter-example in the plane: the
> campaign establishes only that **the technique certifies nothing in that
> space**. It leaves entirely open whether any of those algorithms solves
> rendezvous with safe lights, and it says nothing at all about the rest of the
> five-colour class-$\mathcal{L}$ space, about distance-aware algorithms, or
> about any other palette.

Two shortenings that must never be made from it: it is not "no five-colour
safe-light algorithm exists", and it is not "the cyclic phase rule contains no
safe-light algorithm in the plane".

**Which of those three numbers I verified independently, and which I did not:**

| figure | status |
|---|---|
| space = 10 896 201 253 125 | **derived here** from the clauses, and the decoder verified to be a bijection onto them (§2.3) |
| pass FSYNC = 21 922 590 789 | **reproduced exactly**, as 59 049 × 371 261, from the model's structure with no reference to the log (§2.4) |
| pass SSYNC = 1 858 616 320 | **reproduced exactly**, as 32 × 58 081 760, likewise from the model's structure with no reference to the log (§2.4) |
| solutions = 0 | **rests on the log's counter alone.** The delivered solutions file carries no payload (§2.0(ii)), and I did not re-run the 47.4 h |
| "was enumerated and decided" — i.e. that the sweep completed | supported by the log's internal structure, by the re-run of the tail it leaves uncovered, and by the code's `thread::scope` join semantics (§2.5(2)) — but it is still a report of a run on another machine, not something reproduced here |

The census part is the durable content. The zero is the part that carries the
least independent support, and it is also the part that certifies nothing.

---

## 2. Is the run trustworthy?

### 2.0 The load-bearing checks that could NOT be completed

**(i) There is no positive control for the safe-light verdict, anywhere in this
work.** No algorithm, at any palette size, in either Rust checker, has ever been
certified under safe lights, and none is recorded for the SPIN pipeline either. `docs/model-checking.pdf` Table 8 has
"–" in the *ASYNC safe* column on all 14 algorithm rows; `paper/regular-lights.tex`
`tab:profile` has "--" for both `Reg4` and `Regular3`; and every safe-light search
I ran myself returned zero (§4). The consequence is sharp: **if the Rust safe
model were too permissive — admitting transitions a real safe-light adversary
cannot produce — every cross-check anyone has run would still agree, and the
campaign's zero would be an artefact.** I narrowed this (§2.2) by showing the safe
arm is live, shared machinery and that the enlarged seen-set is the only thing
making it stricter. I could **not** establish that the safe semantics is
*correct*, as opposed to live and internally consistent.

**(ii) The delivered `solutions-0.txt` carries no payload**, so "solutions: 0"
rests on the log's counter alone. It is 75 bytes: an AppleSingle container (magic
`0x00051600`, version `0x00020000`) with exactly two entries — Finder Info (id 9,
10 zero bytes at offset 0x32) and Real Name (id 3, 15 bytes at 0x3c =
`"solutions-0.txt"`). There is **no data-fork entry (id 1)**. That is consistent
with an empty solutions file and is most simply explained by one, but zero bytes
of content crossed, so it cannot confirm emptiness. *Re-fetch
`results-5-free-safe/solutions-0.txt` from the server and record its byte count.*

**(iii) Nothing ties the server binary to this source.** I did establish something
stronger than previously believed about the *repository* — the committed
`campaign/campaign` is bit-for-bit what `campaign.rs` compiles to (§2.1) — but the
delivered artefacts carry no hash and no server-side selftest transcript.

**(iv) I did not re-run the 47.4 hours, and I did not re-verify anything with
SPIN.** I reproduced both filter counters exactly by a structural argument, re-ran
the tail the log leaves uncovered, and reproduced the four-colour and three-colour
analogues exhaustively.

### 2.1 Build and provenance — better than expected

`rustc 1.95.0`. Building exactly as `campaign/README.md` documents — copy
`campaign.rs` into a directory, `cd` there, `rustc -O -o campaign campaign.rs` —
produces a binary **byte-identical** to the committed `campaign/campaign`:

```
sha256 9fb6179ba151c5239b5e8bd3345792eab94208fee4f1135a1f3382c4efb610aa
```

I got this from three different directories. It is worth stating explicitly
because it is easy to conclude the opposite: the match is *not* robust to changing
the command. Building with `-o` under any other name, or passing an absolute source
path, changes thousands of bytes, because rustc embeds the crate name (taken from
the output name) and the source path. Build it exactly as documented and it is
bit-reproducible, so **the committed binary provably corresponds to the committed
source**. Worth recording in the README as the provenance recipe, and worth adding
a `sha256sum` line to `run.sh`.

It ties nothing to the server. See §2.0(iii).

### 2.2 Selftest coverage — the real defect

Both selftests pass, on both the committed binary and my rebuild:

* `--selftest` — 9/9, "all checks passed", 2.3 s (1.80 s CPU).
* `--selftest full` — 11/11, "all checks passed"; the four-colour `opp` stage
  takes 353 s here.

**But the selftest cannot distinguish the real safe checker from one hardwired to
reject everything.** All four of its safe assertions are negative ("expect FAIL",
"expect 0"). I built a copy with

```rust
fn check(&mut self, a: &Algo) -> bool {
    if self.light == Light::Safe { return false; }          // campaign.rs:586
```

and `./campaign --selftest` prints all nine assertions `ok`, "all checks passed",
exit 0. `run.sh` gates the entire campaign on precisely that command
(`run.sh:20`). The full selftest's only added safe assertion is `safe == 0`
(`campaign.rs:777`), which the stub satisfies trivially — and faster. So
README's *"If these pass, the binary on the server is the one that was
cross-validated against SPIN"* is not supported for the safe path, which is the
only path this campaign's output depends on.

**A positive control built by mutation.** Since no natural one exists, I made two.
Changing *only* the `Light::Safe` seen-set (`campaign.rs:530-535`) to Regular's, or
to Atomic's, and nothing else:

| | `Reg4` safe | `Regular3` safe | 3 col, level free, `--light safe` |
|---|---|---|---|
| as shipped | fail | fail | FSYNC 9045, SSYNC 2496, **0 solutions** |
| Safe seen-set := Regular's | **PASS** | **PASS** | FSYNC 9045, SSYNC 2496, **7 solutions** |
| Safe seen-set := Atomic's | **PASS** | **PASS** | — |

The `Light::Safe` arm therefore computes its verdict with live, shared machinery
that *can* return PASS, and the enlarged seen-set is the sole reason it is
stricter. A stubbed arm could not produce this. This is the check the selftest
should contain.

**Suggested fix** (cheap, and it would catch a stubbed or mis-wired safe arm): add
either of the mutation checks above, or assert the strict ordering of reachable
state counts Atomic ⊂ Regular ⊂ Safe.

**A second, smaller selftest gap, now closed.** The assertion *"levels strict and
sub are empty from four colours on"* tests `(0..pattern_count(n,lv).min(100_000))`
with `check_fsync` only (`campaign.rs:763-767`) — a prefix, not the space:

| | space | tested | coverage |
|---|---:|---:|---:|
| 4 / Strict | 20 736 | 20 736 | 100 % |
| 4 / Sub | 1 679 616 | 100 000 | 5.95 % |
| 5 / Strict | 759 375 | 100 000 | 13.17 % |
| 5 / Sub | 184 528 125 | 100 000 | 0.054 % |

I closed it: an exhaustive FSYNC census over all four spaces gives **0 in every
case**, so what the assertion claims is true even though the assertion does not
establish it.

### 2.3 Enumeration audit — the decoder is a bijection

I wrote an independent decoder in Python *from the clauses* (not by transliterating
`campaign.rs`), plus a re-encoder that rebuilds the index from the algorithm table
alone and asserts every forced cell.

* `Algo::pattern_count(5, Free)` = `(3k)^k · 3^(k²−2k)` = `15^5 · 3^15` =
  **3^20 · 5^5 = 10 896 201 253 125** — and my own direct count of the clause-1–3
  set with cycle and meeting colour fixed gives the same number at k = 3, 4, 5, 6.
* `key(pattern(i)) == i` and every structural assertion held on **144 683
  indices**: all of 3-colour Free (19 683), both ends of 4-colour and 5-colour
  Free, two coprime-stride sweeps across the whole 5-colour space, and 5 000 of
  6-colour Free. **Zero mismatches, zero clause violations.**
* `pattern` consumes `idx` as a mixed-radix decomposition over disjoint table
  cells, so it is injective by construction; its image lies in the clause-1–3
  set; and the radix product equals the size of that set. Injective + contained +
  equal cardinality ⇒ **bijection**. No candidate is skipped and none is counted
  twice.
* Fixing the cycle to 0→1→…→k−1→0 and the meeting colour to 0 uses up the
  colour-permutation symmetry exactly (a permutation preserving a directed
  k-cycle is a rotation; preserving the marked colour forces the identity), so
  every clause-1–3 algorithm has an orbit of exactly k! and one representative
  here. Cross-check at k = 3: 7 canonical × 3! = 42 = the paper's `tab:sols`.

### 2.4 Independent cross-check — **both counters reproduced exactly**

This is the strongest evidence in the report, and it does not depend on the log.

Write the index as `i = a + 759 375·f`, with `a` over the 15^5 successor digits
and `f` over the 3^15 free-move digits (a "block"). I verified that the 15
free-move cells partition exactly into the ten cells of the five opposite pairs
{(0,2),(0,3),(1,3),(1,4),(2,4)} and the five predecessor cells. Then:

* A block is FSYNC-nonempty iff **each opposite pair carries (Stay,Other),
  (Other,Stay) or (Half,Half)** — 3 of the 9 combinations. Brute force over all
  3^15 = 14 348 907 blocks gives **59 049 live blocks**, matching the
  factorisation 3^5 (pair choices) × 3^5 (predecessor cells).
* Every live block has **exactly 371 261** FSYNC passes. Checked on blocks I chose
  from my own predicate, via the binary's own sharding (`--shard f/14348907`, and
  10 896 201 253 125 / 14 348 907 = 759 375 exactly, so one shard is exactly one
  block). With the *unmodified shipped binary*: four live blocks without a
  Half-Half pair → 371 261 each; three live blocks *with* one → 371 261 and
  **SSYNC 0**; four predicate-violating blocks → **FSYNC 0**. Then 40 further
  distinct live blocks drawn at random from the predicate: **371 261 in all 40**,
  no exceptions — and a further 287 live blocks in the SSYNC scan below, likewise
  all 371 261. *This per-block constancy is measured on 334 of the 59 049 live
  blocks, not proved* — worth proving before it goes into the note, since the
  exact reproduction below rests on it.

Hence

```
FSYNC total = 59 049 × 371 261 = 21 922 590 789      ← the log's figure, exactly
density     = (371261/759375)·(59049/3^15) = 0.20119480431506043 %
log         =  21922590789/10896201253125 = 0.20119480431506037 %
```

**The SSYNC total factorises the same way, and also comes out exactly.** Two
further facts, both measured here with the binary's own sharding:

* A live block containing a **Half-Half** opposite pair contributes **SSYNC 0**
  (15 such blocks tested, all 0, while all 15 still give FSYNC 371 261). That
  confines the SSYNC set to the 2^5 × 3^5 = 7 776 blocks whose every pair is
  (Stay,Other) or (Other,Stay) — i.e. exactly the clause-4 (`--level opp`)
  subspace.
* Within those, the SSYNC count is **independent of the pair *direction***: all 32
  direction settings of one predecessor vector give SSYNC 215 298, identically.

So the total is 32 × (the sum over the 3^5 = 243 predecessor vectors). I scanned
all 243 representative blocks exhaustively — 184 528 125 candidates — and every
one gave FSYNC 371 261:

```
sum over the 243 predecessor representatives = 58 081 760
SSYNC total = 32 × 58 081 760 = 1 858 616 320       ← the log's figure, exactly
```

Across this section, **334 distinct live blocks** were put through the shipped
binary and every single one returned FSYNC = 371 261; 4 predicate-violating blocks
returned 0. Both of the campaign's published counters are therefore recovered from
the model alone.

The constant 371 261 appears **nowhere in the repository** (`grep`), and 447 of the
log's 569 progress lines report an fsync value that is an exact multiple of it;
the final value is exactly 3^10 × 371 261. A log not produced by this model on
this space would have had to reproduce that structure by accident.

Further independent corroboration:

* **My own uniform sampler** (xorshift, written here, independent of both
  binaries' samplers), an entirely different route to the same place, 60 000 000
  draws: FSYNC 0.201132 % ± 0.000579 % against the
  log's 0.201195 % (z = −0.11); SSYNC 0.016960 % ± 0.000168 % against 0.017057 %
  (z = −0.58). Implied FSYNC total 2.1916 × 10^10 versus the log's
  2.1923 × 10^10, ratio 0.9997.
* **The log's uncovered tail, re-run here.** Its last progress line sits at
  99.9626 %, leaving 4 075 179 269 candidates — and the final summary is
  byte-identical to that line, which looks like an anomaly. It is not. I seeded a
  state file at 10 892 126 073 856 and re-ran exactly that range: **FSYNC 0,
  SSYNC 0, solutions 0**, empty output file. The tail of the index space is dead,
  so the totals *should* coincide.
* **Log arithmetic**, all reproduced from the code: 569 progress lines × 300 s =
  47.417 h = "47.4 h"; `chunk 1048576` = `clamp(N/(16·256), 4096, 2^20)`;
  `10 391 428` chunks; `649 464` per thread. Percentage and fsync strictly
  increasing across all 569 lines; ssync non-decreasing (326 ties); `solutions=0`
  on every line. The summary line reads `candidates scanned: 10896201253125`
  with **no** `(resumed at …)` annotation — which the code emits whenever
  `resume > lo` — corroborating the header's `resuming at 0` and a single
  uninterrupted invocation.
* **Cross-binary agreement**: `fast_check` and `campaign` give identical funnels
  wherever compared (3-colour rule: 19 683 / 9 045 / 2 496; 4-colour free safe:
  136 048 896 / 7 278 336 / 1 741 220 / 0 solutions).
* One caveat on sampling tools: `fast_check`'s own `--sample` is mildly
  overdispersed on this space (12 seeds × 20 M, χ² = 28.8 on 11 df, one seed 4.3 σ
  low, pooling 0.40 % below the exact value). Nothing depends on it — the exact
  derivation above and my own sampler are the load-bearing checks — but it is
  worth knowing before it is used for a calibration.

### 2.5 Defects found

Line numbers are in `campaign/campaign.rs` unless stated.

1. **The selftest cannot certify the safe verdict path** (§2.2). Demonstrated with
   a stubbed build that passes 9/9. This is the one that matters, because
   `run.sh:20` makes it the only gate.
2. **`candidates scanned` is computed, not measured** (`:1135` prints
   `hi - resume`; `:1128` writes `hi` to the state file unconditionally).
   `done_count` is incremented at `:1120` but never compared to `hi - resume`.
   *In this run the line is nevertheless sound*, because the print sits after
   `thread::scope`, which returns only once every worker has left its loop — and a
   worker leaves only when `next` has passed `hi` and each chunk's
   `for i in from..to` has run to completion (a panicking worker never decrements
   `live`, so the checkpoint thread spins and the scope never joins: the process
   hangs rather than printing a false summary). **The one real hole is
   `--threads 0`**, which I confirmed: it prints the full completion block,
   `candidates scanned: 10896201253125`, writes the end-of-range state file and
   exits 0 in 0.0 h having evaluated nothing. The log's 569 progress lines and
   47.4 h rule that out here. *Fix: print `done_count` and assert it equals
   `hi - resume` before declaring the shard complete; reject `--threads 0`.*
3. **No counter for the safe path** (`:1077-1102`). With `--light safe` the safe
   checker runs only on candidates that clear a Regular pre-filter, but only FSYNC
   and SSYNC are printed. From `log-0.txt` alone one cannot tell the safe checker
   was ever invoked. *Fix: one atomic counter after the pre-filter.* Related and
   more valuable: the pre-filter's verdict **is** the exhaustive five-colour
   *regular-light* census that `README.md` asks for as a second ~88-core-day
   campaign, and it is computed and thrown away with a `continue` (`:1097-1101`).
   Counting it costs nothing.
4. **u64 overflow in `pattern_count` at the colour counts `usage()` advertises.**
   `--colors K … max 8`, but at K = 7 the true space is 9.011 × 10^25 and the
   shipped binary prints `space 4570906345768994447`; at K = 8 the true space is
   8.780 × 10^33. `pattern` then decodes digits from a truncated index, so the
   enumeration is neither exhaustive nor a well-defined subset. K = 5 (1.09 × 10^13)
   and K = 6 (9.606 × 10^18) are safe. *Fix: reject K ≥ 7, or use u128.*
5. **`campaign/README.md:14` gives the unrestricted space as `15^25 ≈ 8.5 × 10²⁹`.**
   The true value is 252 511 682 940 423 488 616 943 359 375 ≈ **2.525 × 10²⁹**,
   so the figure is 3.37× too high; and the following "out of reach by twenty
   orders of magnitude" is really sixteen (the ratio to 1.09 × 10^13 is
   2.3 × 10^16). The conclusion is unaffected.
6. **The cost figures are stale by 2.8×.** `campaign/README.md:14,81` and
   `paper/regular-lights.tex:661,952,953,1003` say ≈ 88 core-days. The run took
   47.4 h × 16 threads = **758 core-hours = 31.6 core-days**. Separately,
   README:82's "`--level opp` … ≈ 12 core-days" is inconsistent with README's own
   0.7 µs model, which gives 1.15 core-hours for 5.9 × 10^9 candidates — the
   uniform-cost model is what fails there (see §5).
7. **Write errors are discarded** (`:1113`, `let _ = writeln!` / `let _ = f.flush()`).
   On a full disk solutions would be counted but not written, inverting README's
   advice that "the authoritative count is `wc -l` on the deduplicated output".
   The printed count is the reliable one.
8. **Checkpoint low-water mark race.** `next.fetch_add` (`:1079`) precedes
   `active[t].store` (`:1083`), both `Relaxed`; a checkpoint sampled in that window
   can persist a watermark above a chunk that has not started, and a later resume
   would skip it silently (up to `chunk` candidates per thread). **Not applicable
   to this run** — the log shows one invocation, `resuming at 0`. *Fix: publish the
   slot before advancing the counter, or use Release/Acquire with the slot first.*
9. **Promela `MAX_COLOR` convention** (`src/promela/mod.rs:131`). The generator
   emits `#define MAX_COLOR (num_colors)` — a count — while
   `src/promela/Robots.pml:22` uses it as an *inclusive* bound
   (`select(seen_color : (BLACK)..(MAX_COLOR))`), so SPIN's safe Look ranges over
   one colour more than exists. The checked-in reference models use the same or a
   wider convention (`Regular3.pml`: MAX_COLOR 4, NUM_COLORS 3), so this is a
   project-wide convention rather than a generator bug, and its direction only
   *widens* the SPIN safe adversary — it can add FAILs, never manufacture a PASS.
   I read the code; I did not re-run SPIN.
10. **Evidence-chain gap**: `solutions-0.txt` — see §2.0(ii). The three delivered
    filenames are exactly what `run.sh` produces (`DIR="results-$COLORS-$LEVEL-$LIGHT"`,
    `--out "$DIR/solutions-$i.txt"`, `--state "$DIR/state-$i.txt"`,
    `> "$DIR/log-$i.txt"`), which is provenance *corroboration*, not a discrepancy.

**Verdict on trustworthiness.** The enumeration is a verified bijection onto the
clause-1–3 set; **both** filter counters are reproduced exactly from the model
without reference to the log, and independently corroborated by uniform sampling;
the log's fine structure is built out
of a constant (371 261) that I derived from the model and that appears nowhere in
the repository; the tail the log leaves uncovered is genuinely empty; and the
committed binary provably matches the committed source. The run behaves in every
way I can test like a complete, honest sweep of the space it claims. What remains
unverified is not the sweep but the **semantics being swept for** — see §2.0(i).

---

## 3. Exactly what space was searched

### The cyclic phase rule, clauses 1–3

Verbatim from `paper/regular-lights.tex:397-407`. Arrange the k colours in a
cycle c₀ → c₁ → ⋯ → c_{k−1} → c₀.

1. **Agreement advances the phase.** Seeing your own colour makes you adopt the
   next colour in the cycle. (Equivalently, c ↦ the colour adopted on (c,c) is a
   single k-cycle.)
2. **One phase is the meeting phase.** Exactly one colour performs ToHalf on
   agreement; every other agreement is a Stay.
3. **Colours react only to themselves and their successor.** You change colour
   only when you see your own colour or your successor's; on any other
   observation you keep your colour, though you may still move.

Clause 4 (the `opp` level, **not** assumed by this campaign) adds: for each pair
of colours adjacent in neither direction, exactly one of the two rules is ToOther
and the other Stay.

`--level free` implements exactly clauses 1–3 and I verified it does (§2.3):
diagonal forced to ((c+1) mod k, ToHalf iff c = 0 else Stay); the k successor
cells (c, c+1) free over k colours × 3 moves; every other cell colour-forced to c
with a free move.

### What it excludes

**Class $\mathcal{L}$** (the `-L` flag) means the guard sees only (my colour,
other's colour). It **excludes every algorithm whose behaviour depends on whether
the robots are co-located** — which is where the literature's `Her2Cols` lives.

### The fraction

| | class-$\mathcal{L}$ space (3k)^{k²} | clauses 1–3, all namings | searched here (quotient) | fraction searched |
|---|---:|---:|---:|---:|
| k = 3 | 3.874 × 10^8 | 1.181 × 10^5 | 19 683 | 5.1 × 10^−5 |
| k = 4 | 1.849 × 10^17 | 3.265 × 10^9 | 136 048 896 | 7.4 × 10^−10 |
| **k = 5** | **2.525 × 10^29** | **1.308 × 10^15** | **10 896 201 253 125** | **4.3 × 10^−17** |

So at five colours the campaign decided about **one class-$\mathcal{L}$ algorithm
in 2.3 × 10^16**. Against the full distance-aware five-colour space,
15^50 = 6.38 × 10^58, the fraction is 1.7 × 10^−46. The unexamined region is not
a margin; it is essentially the whole space.

Note also how much *tighter* the restriction gets with k: the same clauses keep
one algorithm in 3 300 at three colours and one in 2 × 10^14 at five.

### How well-founded is the restriction?

Honestly: **it is a restriction, supported at one palette size and for the wrong
light model.**

* At three colours I ran the unrestricted class-$\mathcal{L}$ search to
  completion: 387 420 489 algorithms → 64 580 166 canonical, FSYNC 11 958 180,
  SSYNC 674 947, **7 certified with regular lights** (= 42 with all namings, the
  paper's figure). I then checked all 7 against clauses 1–3 with my own parser:
  **all 7 satisfy them** (six with meeting colour 2, one with meeting colour 1).
  So the rule loses no *certified* three-colour algorithm.
* But that is regular-light evidence. At three colours **with safe lights the
  certified set is empty**, so "every three-colour safe-light solution satisfies
  clauses 1–3" is vacuously true and carries no information. This campaign is a
  safe-light campaign.
* Three colours is also structurally special: at k = 3 there are **no opposite
  pairs at all**, so the phenomenon that drives clause 4 does not exist.
* There is no independent check at four or five colours: the 39 182 four-colour
  solutions were found *inside* the rule, so they cannot confirm it. And the paper
  itself answers open question 3 with "It is not [complete above three colours]" —
  `Reg4` violates clause 3.

**Recommended wording change.** `campaign/README.md` says `--level free` "assumes
only clauses 1–3, which are established exhaustively at three colours". Weaken
that: what is established at three colours is that every class-$\mathcal{L}$
algorithm the technique *certifies* satisfies clauses 1–3, with regular lights.
Suggested: *"which lose no certified algorithm in the one palette where an
unrestricted search is feasible (three colours, regular lights)"*.

---

## 4. The state of knowledge on safe lights

**No safe-light rendezvous algorithm appears in the published papers or in this
repository, and every search run here returns zero.** That is a statement about
what is known and what these one-sided searches certify — not about what exists.

Published:

* `docs/model-checking.pdf` (Défago/Heriban/Tixeuil/Wada, RAS 163 (2023) 104378),
  Table 8: the *ASYNC safe* column is "–" on **all 14 algorithm rows**, including
  the paper's own `Reg6` and `Reg4`.
* Its open question 1, verbatim: *"Does there exist an ASYNC rendezvous protocol
  that can tolerate safe lights?"* No conjecture is offered either way.
* `paper/regular-lights.tex:744`: *"Open question 1 of [DHTW23] is untouched."*
  `tab:profile`: "--" in the safe column for both `Reg4` and `Regular3`.
* The recent two-colour theorem is about **regular** lights only
  (`paper/two-colour-impossibility.tex:641-642`: "Nothing here is claimed about … more
  than two colours, or about *safe* lights").

Run here, on this machine (a dash means I did not run that cell; every number
shown is from my own run):

| model | space | considered | FSYNC | SSYNC | atomic | regular | safe |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2 col, class $\mathcal{L}$ | 1 296 | 666 | 146 | 10 | 0 | 0 | **0** |
| 2 col, distance-aware | 1 679 616 | 840 456 | 186 696 | 12 960 | 162 | 0 | **0** |
| 2 col, distance-aware, unreduced | 1 679 616 | 1 679 616 | — | — | 324 | — | — |
| 3 col, class $\mathcal{L}$ (exhaustive) | 387 420 489 | 64 580 166 | 11 958 180 | 674 947 | — | 7 | **0** |
| 3 col, rule clauses 1–3 (exhaustive) | 19 683 | 19 683 | 9 045 | 2 496 | 129 | 7 | **0** |
| 4 col, rule clauses 1–3 (exhaustive) | 136 048 896 | 136 048 896 | 7 278 336 | 1 741 220 | — | — | **0** |
| 4 col, rule clauses 1–4 (exhaustive) | 6 718 464 | 6 718 464 | 3 234 816 | 1 741 220 | — | 39 182 | **0** |
| 5 col, rule clauses 1–4 (shard 0/2000) | 5 904 900 000 | 2 952 450 | 1 436 203 | 1 097 494 | — | 133 450 | — |
| 5 col, rule clauses 1–3, 180 M uniform draws | 1.09 × 10^13 | 180 000 000 | — | — | — | — | **0** |
| 5 col, rule clauses 1–3 | 1.09 × 10^13 | — | — | — | — | — | **0** (the campaign's own figure, not mine) |

The 4-colour regular counts (39 182 at both levels) come from `--selftest full`,
which I ran to completion here; the paper reports the same figure for the
clauses-1–3 level. The 5-colour clauses-1–4 row is the control that matters most
for reading the zeros below it: **the pipeline does return positives at five
colours** — 133 450 of them in one 1/2000 shard — so a zero is not the tool
failing to find anything anywhere.

Two structural facts fall out of those rows, both measured here and both worth
keeping. First, the SSYNC count at four colours is **1 741 220 at both the
clauses-1–3 and the clauses-1–4 level**, i.e. every SSYNC survivor of the wider
level already satisfies clause 4; this is what makes §5.6's cost argument work.
Second, the FSYNC ratio between the two levels is 7 278 336 / 3 234 816 = 2.25 =
(3/2)², with 2 the number of opposite pairs at k = 4 — and the same law at k = 5
(five pairs, (3/2)⁵ = 7.59375) predicts an `opp` FSYNC total of
7 776 × 371 261 = 2 886 925 536, a density of 48.89 %. I measured 49.13 % on a
1/1000 `opp` shard. The block picture in §2.4 therefore governs both levels.

(The 162/324 pair is the same set: `fast_check` symmetry-reduces by default;
`--all --no-filter` reproduces the paper's unreduced 324.)

For the three-colour safe zero I did not need a second 387-million sweep. The
light model is read at **exactly one site** in the checker (`campaign.rs:512`), and
it only widens the set of colours a Look may return when the other robot is
mid-write: Atomic {oc} ⊆ Regular {oc, on} ⊆ Safe {0..n−1}. Everything else in the
transition relation is identical. So the safe transition graph contains the regular
one edge for edge on the same states from the same initial configurations, hence

> Certified(safe) ⊆ Certified(regular) ⊆ Certified(atomic), at every palette size
> and in every search space.

I then verified each of the 7 full-space three-colour regular solutions
individually: **atomic PASS, regular PASS, safe fail** for all 7. With the
containment that settles the whole 387 420 489-algorithm space. The same
containment is what makes the campaign's regular pre-filter sound, and I confirmed
the filters drop nothing where they can be tested (3-colour rule, pipeline vs
`--no-filter`: regular 7 = 7, atomic 129 = 129; the safe case 0 = 0 is
uninformative).

**The inclusion is monotonicity, not emptiness.** It gives no reason for the safe
solution set to be empty at any particular colour count, and it is not an
impossibility argument.

It does, however, yield one corollary for free — and this one *is* legitimate,
because it descends from a theorem rather than from a failed search.
`paper/two-colour-impossibility.tex` Theorem 1 states that for every one of the
1 679 616 two-colour algorithms there is a fair, gather-free infinite ASYNC
execution **with regular lights**; the certificate behind it validates here
(`proof/check_certificate.py`: *"certificates validated: 1296 of 1296 (failed: 0)
… ALL CHECKS PASSED"*, covering 1296 × 1296 = 1 679 616 algorithms). Since a safe
light may behave exactly as a regular one — Definition 7's palette-wide choice
includes Definition 6's {old, new} — any safe-tolerant algorithm is
regular-tolerant. Hence:

> **No two-colour algorithm solves ASYNC rendezvous with safe lights either.**

That is a genuine impossibility statement, it settles k = 2 for safe lights, and
it does not propagate upward. The note currently disclaims safe lights
(line 641-642); this corollary is one sentence and could be added.

---

## 5. What to do next, ranked

Costs use **measured** throughput. On this 8-core M2 I timed four scattered
1/100 000 shards of the five-colour free space, single-threaded, in CPU time:
0.399, 0.394, 0.418 and 0.497 µs per candidate per core (the last is a shard
containing live blocks). A fifth had consumed 473 s of CPU without finishing,
against 43–54 s for the four that did — at least 9× slower, so the README's
warning at lines 85-89 that cost is not uniform is correct and if anything
understated. The server's implied rate is 47.4 h × 16 / 1.0896 × 10^13 =
**0.251 µs per candidate per core**, about 2× this machine — plausible, and the
one figure in the log I could neither reproduce nor rule out. Core-days below are at the **server** rate; roughly double them for a
machine like this one. Note this machine was under heavy load throughout, so these
are upper bounds on its true per-core cost.

### 1. Get a positive control for the safe checker. Zero compute, highest value.

Nothing in this campaign is worth more than this, and it is not a compute problem.
As things stand, the safe checker's accepting branch has **never fired on real
input anywhere in this project** (§2.0(i), §4), so a campaign result of 0 cannot
be distinguished from a checker that accepts nothing. There is no cheap space left
in which a real safe-light PASS might plausibly turn up (2 colours is exhausted
both ways, 3 colours class-$\mathcal{L}$ is exhausted, and 3 colours
distance-aware is 9^18 ≈ 1.5 × 10^17), so the control has to come from the
checker's side. In increasing order of strength:

* **Add the mutation check of §2.2 to the selftest.** Narrowing the `Light::Safe`
  seen-set to Regular's must turn `Reg4` and `Regular3` into PASSes and the
  3-colour free-level safe count from 0 into 7. I ran it; it takes seconds, and it
  is the assertion that would catch a stubbed or mis-wired safe arm.
* **Differential-test the safe *witness*, not just the verdict.**
  `fast_check … --light safe verify <code> --witness` prints a counter-example
  lasso (I generated one for `Regular3`: A looks while B is mid-write `{0->2}`,
  which is exactly the safe-only widening). Replaying such a lasso in SPIN's
  `ASYNC_SAFE` scheduler, and requiring it to be a legal execution *there*, tests
  the semantics rather than the agreement of two zeros.
* **State plainly in the paper** that no safe-light certification has ever been
  observed, in any tool, at any palette size, so the reader can weigh the zero
  accordingly.

Also worth one sentence in the write-up: the implemented safe adversary is
**stronger than Definition 7** (§0), so the campaign's zero is a zero against a
stricter adversary than the published one.

### 2. Close the evidence gaps in the artefacts. Hours.

* Re-fetch `results-5-free-safe/solutions-0.txt` from the server and record
  `wc -c`. What was delivered carries no payload (§2.0(ii)).
* Add a counter for how many candidates reach the safe checker (§2.5(3)), print
  `done_count` and assert it equals `hi - resume` (§2.5(2)), and reject
  `--threads 0` and `--colors ≥ 7` (§2.5(2), §2.5(4)).
* Record the provenance recipe in the README: built as documented, the binary is
  bit-reproducible (§2.1), so a server-side `sha256sum` would close §2.0(iii)
  completely. That is a one-line addition to `run.sh`.
* Fix `README.md:14` (`15^25 ≈ 2.525 × 10²⁹`, not 8.5 × 10²⁹; sixteen orders of
  magnitude, not twenty) and the ≈ 88 core-day figures, which the run itself has
  now superseded with 31.6 core-days (§2.5(5), §2.5(6)).

### 3. Pursue a covering lemma — the only route here to an actual theorem.

The two-colour result was earned the sound way: not by trusting a search that
found nothing, but by exhibiting an explicit fair gather-free execution for each
of 1 296 apart-rule-sets, replayed event by event by a standalone validator
(`proof/check_certificate.py`, which I ran: *"certificates validated: 1296 of
1296 … ALL CHECKS PASSED"*). Per-algorithm certificates cannot transfer to
1.09 × 10^13. What can transfer is a *single decidable predicate* that exhibits
such an execution for a whole family at once.

A candidate exists: a "safe-blindness" adversary that alternates the two robots'
compute windows so that, after one truthful bootstrap Look, every subsequent Look
of both robots is adversary-chosen forever while no robot ever moves. I
implemented it here, independently, and measured it:

| | result |
|---|---|
| 3 colours, exhaustive (19 683) | fires 15 147, silent 4 536, silent ∧ FSYNC 2 108, **silent ∧ SSYNC 440** |
| 4 colours, exhaustive (136 048 896) | fires 131 072 256, silent 4 976 640, silent ∧ FSYNC 203 616, **silent ∧ SSYNC 0** |
| 5 colours, 60 M uniform draws | silent fraction 0.2622 % ± 0.0007 % |

So at four colours the covering *FSYNC-fail or SSYNC-fail or lemma* is complete
over the whole rule, exhaustively, in the discrete model — and the 440 exceptions
at three colours show that is not vacuous. At five colours the lemma is silent on
about 0.26 % of the space, some 2.85 × 10^10 candidates.

**Three warnings, all of which I checked myself, before anyone budgets on this.**

* **The five-colour residue is not covered, only conjectured to be.** The one
  quantitative slice previously offered for it is unrepresentative: my uniform
  sample puts the FSYNC rate *within* the residue at **0.0756 % ± 0.0069 %**, while
  that slice implies 0.0335 % — 6.1 σ away. (An independent check implying
  0.0874 % is consistent with mine at 1.7 σ.) The slice was also described as
  "1/40 of the 5-colour space"; it is 1/40 of the *residue*, i.e. 1/15 311 of the
  space, 0.0065 % of it. **Settle the residue exhaustively rather than
  extrapolate.** Cost, at the rates measured in §5: expanding the
  2.85 × 10^10 residue candidates through FSYNC/SSYNC is ~0.4 µs each, i.e. about
  **3 core-hours** — well under a core-day. But that is only true if the lemma
  itself is evaluated on a *collapsed* enumeration (it reads the free cells only
  through "is this move Stay?", so the 3^15 free-move patterns collapse to 2^15).
  My own naive per-candidate implementation runs at 4.9 µs, which over
  1.09 × 10^13 would cost more than the campaign did. Collapse first.
* **The 0.26125 % exact residue figure is not mine.** Two independent
  implementations report 28 466 380 800; my sample is consistent with it at 1.5 σ.
  I sampled; I did not compute it exactly.
* **The lemma is unproved, and its soundness cannot currently be tested against
  the checker at all.** If it fired on an algorithm the safe checker certifies it
  would be refuted — but the safe checker certifies nothing anywhere, so that test
  has *zero* discriminating power. This is the same blind spot as §2.0(i), which
  is why item 1 above ranks above this one. Validation has to be (a) replaying the
  schedule through the model's own transition relation and requiring a genuine bad
  cycle with both robots acting and the position never SAME, and (b) a paper proof
  that the schedule is realisable in the continuous model of DHTW23 — which should
  be far easier than the two-colour case, since no robot ever moves and there is
  no geometry to lift.

If (a) and (b) are discharged and the residue is closed, the result is a theorem
of exactly the campaign's scope, earned by exhibiting executions rather than by a
failed search — and the machine-checkable part of it recomputes in a few
core-hours what took 758 core-hours. The remaining work is human, not compute:
the realisability proof, and the FSYNC/SSYNC lifting lemmas, which unlike the
blindness schedule *do* move the robots and so need the affine machinery of
`paper/two-colour-impossibility.tex`.

### 4. Recover the regular-light census this run already computed and threw away.

With `--light safe` the worker evaluates the *regular* checker on every one of the
1 858 616 320 SSYNC survivors and discards the verdict with a `continue`
(`campaign.rs:1097-1101`). That verdict is precisely the exhaustive five-colour
*regular-light* census over clauses 1–3 that `README.md` schedules as a second
campaign. Re-running it as its own campaign costs about the same **31.6
core-days**; adding one atomic counter first makes it free next time. Do the
counter before any further campaign.

### 5. Do not widen the campaign. The numbers, at the measured rate:

| | candidates | core-days at 0.251 µs |
|---|---:|---:|
| 6 colours, level free | 9.61 × 10^18 | 2.8 × 10^7 (76 000 core-years) |
| unrestricted class-$\mathcal{L}$, 5 colours | 2.53 × 10^29 | 7.3 × 10^17 |

More cores reach neither. And note `--colors 7` and `--colors 8` are advertised as
legal but silently overflow (§2.5(4)), so a naive attempt would not even enumerate
what it claims.

### 6. Would `--level opp` have been the cheaper run? About 10×, not 1845×.

This will come up, so here is the measured answer rather than the arithmetic one.

The `opp` space is 1 845× smaller in *candidates*. That is **not** a cost ratio,
because per-candidate cost is wildly non-uniform. Two facts settle it, both
established here:

* **The SSYNC survivor set is identical at the two levels.** At four colours I
  measured it exhaustively both ways: 1 741 220 either way. At five colours it
  follows from §2.4 — the SSYNC set is confined to the 7 776 blocks with no
  Half-Half pair, and those blocks *are* the `opp` subspace. So both campaigns put
  **exactly the same 1 858 616 320 algorithms** through the expensive ASYNC stage,
  and switching to `opp` removes only cheap FSYNC rejections.
* **The ASYNC stage is where the `opp` run's time goes, and the cheap scan is
  where the `free` run's time goes.** On two `opp` shards (each 1/1000 of the
  space, 5 904 900 candidates, full safe pipeline, single thread) I measured
  **512.8** and **562.0 core-seconds**; the identical shard with the ASYNC stage
  disabled took **49.4 core-seconds**, so **90 % of an `opp` run is ASYNC work**.

Extrapolating (mean 537 core-s per 1/1000): the whole `opp` campaign is
≈ 5.4 × 10^5 core-seconds = **149 core-hours on this machine**, of which
≈ 129 core-hours is ASYNC work the `free` campaign also had to do. The `free`
campaign on this machine would be 1.09 × 10^13 × 0.43–0.50 µs ≈ **1 290–1 520
core-hours**. So

> `free` / `opp` ≈ **9–10×**, i.e. the 31.6 core-days actually spent would have
> been roughly **3.3 core-days** at `--level opp`, for the same solution set.

Caveats: two shards are two shards, they differ by 10 % between themselves, and
the machine was loaded throughout. Note the two shards do *not* order by SSYNC
density (34.9 % and 29.1 %), so cost is not simply proportional to the number of
ASYNC checks.

The important part is not the factor, it is *why*: the saving comes entirely from
skipping cheap work, so it shrinks as the ASYNC fraction grows. **At four colours
I ran both levels to completion here and measured exactly that**, on the same
machine, same binary, same thread count:

| 4 colours, safe | candidates | FSYNC | SSYNC | CPU |
|---|---:|---:|---:|---:|
| `--level free` | 136 048 896 | 7 278 336 | 1 741 220 | **521.1 core-s** |
| `--level opp` | 6 718 464 | 3 234 816 | 1 741 220 | **420.7 core-s** |

A space **20.25× smaller in candidates** costs only **1.24× less**, because
1.28 % of candidates reach the ASYNC stage at four colours instead of 0.017 % at
five. So the honest summary across the two palettes is:

| | candidate ratio | measured cost ratio |
|---|---:|---:|
| 4 colours, free vs opp | 20.25× | **1.24×** |
| 5 colours, free vs opp | 1 845× | **≈ 10×** (extrapolated from one shard) |

Never quote the candidate ratio as a cost ratio.

## Summary for the decision

* The run looks complete and honest. **Both of its filter counters are now
  reproduced exactly from the model**, with no reference to the log
  (21 922 590 789 = 59 049 × 371 261 and 1 858 616 320 = 32 × 58 081 760).
  Publish the census — it is the durable content.
* Publish the negative only in the §1 wording. It is not an impossibility result
  and cannot be shortened into one.
* Before spending another core-day: get a positive control for the safe checker,
  or state in the paper that none exists. That gap, not compute, is what limits
  what this campaign is worth.
